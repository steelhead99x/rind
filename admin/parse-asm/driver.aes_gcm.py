from driver import (
    Architecture_aarch64,
    RustDriver,
    generated,
)
from parse import assemble_and_disassemble, parse_file

if __name__ == "__main__":
    # The `_alt` kernels interleave eight blocks and need SHA3's EOR3, so they
    # take H to H^8, and return from several places.
    for bits, rounds, alt in (
        (128, 10, False),
        (128, 10, True),
        (256, 14, False),
        (256, 14, True),
    ):
        for op in ("enc", "dec"):
            name = "aes%d_gcm_%s%s" % (bits, op, "_alt" if alt else "")
            with (
                open("../../thirdparty/s2n-bignum/arm/aes_gcm/%s.S" % name) as input,
                generated("../../rind/src/low/aarch64/%s.rs" % name) as output,
            ):
                d = RustDriver(output, Architecture_aarch64)
                d.emit_rust_function(
                    name,
                    parameter_map=[
                        ("inout", "blocks.as_mut_ptr() => _"),
                        ("inout", "blocks.len() * 128 => _"),
                        ("inout", "blocks.as_mut_ptr() => _"),
                        ("inout", "tag.as_mut_ptr() => _"),
                        ("inout", "ivec.as_mut_ptr() => _"),
                        ("inout", "key.as_ptr() => _"),
                        ("inout", "htable.as_ptr() => _"),
                    ],
                    func_attrs='#[expect(clippy::arithmetic_side_effects, reason = "callers cap the message at 2^36 - 32 bytes, so blocks.len() * 128 bits fits in usize")]\n'
                    '#[target_feature(enable = "%s")]\n'
                    % ("aes,sha3" if alt else "aes"),
                    # In place, which the proofs allow: `in_p = out_p`. The
                    # four-way kernels read the first six entries of `htable`.
                    rust_decl="unsafe fn %s(blocks: &mut [[u8; 16]], tag: &mut [u8; 16], ivec: &mut [u8; 16], key: &[[u8; 16]; %d], htable: &[[u64; 2]; 12])"
                    % (name, rounds + 1),
                    several_exits=alt,
                )
                # A BTI landing pad means nothing inside inline assembly.
                input = assemble_and_disassemble(
                    input, tool_prefix="aarch64-linux-gnu-", defines=["NO_IBT=1"]
                )
                parse_file(input, d)
