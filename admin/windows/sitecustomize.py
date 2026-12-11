"""Python writes text with `\n` line ends in `admin/windows-shell`, which puts
this module on PYTHONPATH, as on Unix, where Windows' Python writes `\r\n`: rind's
scripts write Lean, print lines for bash to read, and write files Git and
`diff` compare, which a `\r` changes."""

import builtins
import io
import sys

for stream in (sys.stdout, sys.stderr):
    if stream is not None:
        stream.reconfigure(newline="\n")

_open = io.open


def _open_unix(file, mode="r", buffering=-1, encoding=None, errors=None, newline=None, closefd=True, opener=None):
    # Reading keeps universal newlines, which take `\r\n` as `\n`.
    if newline is None and "b" not in mode and any(c in mode for c in "wax"):
        newline = "\n"
    return _open(file, mode, buffering, encoding, errors, newline, closefd, opener)


builtins.open = io.open = _open_unix
