use std::collections::BTreeMap;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use spec_tests::Oracle;

const MAX_FRAME: usize = 128 * 1024;

fn invalid(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message.into())
}

fn encode(words: &[&str]) -> Vec<u8> {
    let mut frame = vec![0; 4];
    for (index, word) in words.iter().enumerate() {
        // Short decimal tokens can also be hex byte strings. The server
        // accepts text for either, so packing needs no per-operation schema.
        let decimal = word.len() <= 128 && word.bytes().all(|b| b.is_ascii_digit());
        let packed = index != 0
            && !decimal
            && (*word == "-"
                || (word.len().is_multiple_of(2)
                    && word.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))));
        if packed {
            let bytes = if *word == "-" {
                Vec::new()
            } else {
                spec_tests::unhex(word)
            };
            frame.push(1);
            frame.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
            frame.extend_from_slice(&bytes);
        } else {
            frame.push(0);
            frame.extend_from_slice(&(word.len() as u32).to_le_bytes());
            frame.extend_from_slice(word.as_bytes());
        }
    }
    let len = frame.len() - 4;
    assert!(
        (1..=MAX_FRAME).contains(&len),
        "invalid request length {len}"
    );
    frame[..4].copy_from_slice(&(len as u32).to_le_bytes());
    frame
}

fn decode(input: &mut impl Read) -> io::Result<String> {
    let mut len = [0; 4];
    input.read_exact(&mut len)?;
    let len = u32::from_le_bytes(len) as usize;
    if !(1..=MAX_FRAME).contains(&len) {
        return Err(invalid(format!("invalid reply length {len}")));
    }
    let mut frame = vec![0; len];
    input.read_exact(&mut frame)?;
    let kind = frame[0];
    let line = std::str::from_utf8(&frame[1..]).map_err(|e| invalid(e.to_string()))?;
    let refused = matches!(line, "none" | "offcurve" | "badkey" | "infinity" | "panic");
    match kind {
        0 if !refused => Ok(line.to_owned()),
        1 if refused => Ok(line.to_owned()),
        2 => Err(invalid(format!("Lean server rejected the request: {line}"))),
        _ => Err(invalid(format!("invalid reply kind {kind} for {line:?}"))),
    }
}

/// One persistent binary oracle for a fuzz worker.
pub struct Server {
    child: Child,
    input: ChildStdin,
    output: ChildStdout,
}

impl Server {
    /// Launches the compiled Lean server with piped input and output.
    pub fn start(path: &Path) -> io::Result<Self> {
        let mut child = Command::new(path)
            .arg("--binary")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let input = child.stdin.take().unwrap();
        let output = child.stdout.take().unwrap();
        Ok(Self {
            child,
            input,
            output,
        })
    }

    /// Sends a request and returns its validated comparison value.
    pub fn ask(&mut self, words: &[&str]) -> String {
        let line = self
            .exchange(words)
            .unwrap_or_else(|e| panic!("spec-fuzz: {}: {e}", words.join(" ")));
        spec_tests::check_reply(words[0], &line);
        line
    }

    fn exchange(&mut self, words: &[&str]) -> io::Result<String> {
        self.input.write_all(&encode(words))?;
        decode(&mut self.output)
    }

    /// Closes the request stream and checks that the server exits cleanly.
    pub fn finish(self) -> io::Result<()> {
        let Self {
            mut child,
            input,
            mut output,
        } = self;
        drop(input);
        let mut extra = [0];
        let end = output.read(&mut extra);
        if !matches!(end, Ok(0)) {
            let _ = child.kill();
        }
        let status = child.wait()?;
        if end? != 0 {
            return Err(invalid("unexpected output after request stream ended"));
        }
        if !status.success() {
            return Err(invalid(format!("Lean server exited with {status}")));
        }
        Ok(())
    }
}

/// The persistent oracles used by the same fuzz corpus.
pub struct Oracles(BTreeMap<Oracle, Server>);

impl Oracles {
    /// Start every executable before processing any inputs.
    pub fn start() -> Self {
        let path =
            |var: &str| PathBuf::from(std::env::var_os(var).unwrap_or_else(|| panic!("set {var}")));
        let start = |(oracle, path): (Oracle, PathBuf)| {
            let server = Server::start(&path);
            (
                oracle,
                server.unwrap_or_else(|e| panic!("{}: {e}", path.display())),
            )
        };
        let specs = [(Oracle::Specs, path("SPEC_FUZZ_SERVER"))];
        let models = spec_tests::model_paths(&path("SPEC_FUZZ_MODELS"));
        Self(specs.into_iter().chain(models).map(start).collect())
    }

    /// Route requests by the same registry as the vector driver.
    pub fn ask(&mut self, words: &[&str]) -> String {
        let server = self.0.get_mut(&spec_tests::oracle(words[0]));
        server.expect("every oracle started").ask(words)
    }

    /// Closes every request stream and checks that each server exits cleanly.
    pub fn finish(self) -> io::Result<()> {
        self.0.into_values().try_for_each(Server::finish)
    }
}

#[cfg(test)]
mod test;
