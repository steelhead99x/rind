from driver import (
    Architecture_aarch64,
    Architecture_amd64,
    RustDriver,
    generated,
)
from parse import parse_file

if __name__ == "__main__":
    with (
        open("../../thirdparty/s2n-bignum/x86/p384/bignum_montsqr_p384.S") as input,
        generated("../../rind/src/low/x86_64/bignum_montsqr_p384.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "bignum_montsqr_p384",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
            ],
            rust_decl="fn bignum_montsqr_p384(z: &mut [u64; 6], x: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/bignum_montsqr_p384_alt.S") as input,
        generated("../../rind/src/low/x86_64/bignum_montsqr_p384_alt.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "bignum_montsqr_p384_alt",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
            ],
            rust_decl="fn bignum_montsqr_p384_alt(z: &mut [u64; 6], x: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/bignum_montmul_p384.S") as input,
        generated("../../rind/src/low/x86_64/bignum_montmul_p384.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "bignum_montmul_p384",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
                ("inout", "y.as_ptr() => _"),
            ],
            rust_decl="fn bignum_montmul_p384(z: &mut [u64; 6], x: &[u64; 6], y: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/bignum_montmul_p384_alt.S") as input,
        generated("../../rind/src/low/x86_64/bignum_montmul_p384_alt.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "bignum_montmul_p384_alt",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
                ("inout", "y.as_ptr() => _"),
            ],
            rust_decl="fn bignum_montmul_p384_alt(z: &mut [u64; 6], x: &[u64; 6], y: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/bignum_add_p384.S") as input,
        generated("../../rind/src/low/x86_64/bignum_add_p384.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "bignum_add_p384",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
                ("inout", "y.as_ptr() => _"),
            ],
            rust_decl="fn bignum_add_p384(z: &mut [u64; 6], x: &[u64; 6], y: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/bignum_demont_p384.S") as input,
        generated("../../rind/src/low/x86_64/bignum_demont_p384.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "bignum_demont_p384",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
            ],
            rust_decl="fn bignum_demont_p384(z: &mut [u64; 6], x: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/bignum_demont_p384_alt.S") as input,
        generated("../../rind/src/low/x86_64/bignum_demont_p384_alt.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "bignum_demont_p384_alt",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
            ],
            rust_decl="fn bignum_demont_p384_alt(z: &mut [u64; 6], x: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/bignum_tomont_p384.S") as input,
        generated("../../rind/src/low/x86_64/bignum_tomont_p384.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "bignum_tomont_p384",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
            ],
            rust_decl="fn bignum_tomont_p384(z: &mut [u64; 6], x: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/bignum_tomont_p384_alt.S") as input,
        generated("../../rind/src/low/x86_64/bignum_tomont_p384_alt.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "bignum_tomont_p384_alt",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
            ],
            rust_decl="fn bignum_tomont_p384_alt(z: &mut [u64; 6], x: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/bignum_neg_p384.S") as input,
        generated("../../rind/src/low/x86_64/bignum_neg_p384.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "bignum_neg_p384",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
            ],
            rust_decl="fn bignum_neg_p384(z: &mut [u64; 6], x: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/bignum_inv_p384.S") as input,
        generated("../../rind/src/low/x86_64/bignum_inv_p384.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "bignum_inv_p384",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
            ],
            rust_decl="fn bignum_inv_p384(z: &mut [u64; 6], x: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/bignum_mod_n384_6.S") as input,
        generated("../../rind/src/low/x86_64/bignum_mod_n384.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "bignum_mod_n384_6",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
            ],
            rust_decl="fn bignum_mod_n384(z: &mut [u64; 6], x: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/p384_montjadd.S") as input,
        generated("../../rind/src/low/x86_64/p384_montjadd.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "p384_montjadd",
            parameter_map=[
                ("inout", "p3.as_mut_ptr() => _"),
                ("inout", "p1.as_ptr() => _"),
                ("inout", "p2.as_ptr() => _"),
            ],
            rust_decl="fn p384_montjadd(p3: &mut [u64; 18], p1: &[u64; 18], p2: &[u64; 18])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/p384_montjadd_alt.S") as input,
        generated("../../rind/src/low/x86_64/p384_montjadd_alt.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "p384_montjadd_alt",
            parameter_map=[
                ("inout", "p3.as_mut_ptr() => _"),
                ("inout", "p1.as_ptr() => _"),
                ("inout", "p2.as_ptr() => _"),
            ],
            rust_decl="fn p384_montjadd_alt(p3: &mut [u64; 18], p1: &[u64; 18], p2: &[u64; 18])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/p384_montjmixadd.S") as input,
        generated("../../rind/src/low/x86_64/p384_montjmixadd.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "p384_montjmixadd",
            parameter_map=[
                ("inout", "p3.as_mut_ptr() => _"),
                ("inout", "p1.as_ptr() => _"),
                ("inout", "p2.as_ptr() => _"),
            ],
            rust_decl="fn p384_montjmixadd(p3: &mut [u64; 18], p1: &[u64; 18], p2: &[u64; 12])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/p384_montjmixadd_alt.S") as input,
        generated("../../rind/src/low/x86_64/p384_montjmixadd_alt.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "p384_montjmixadd_alt",
            parameter_map=[
                ("inout", "p3.as_mut_ptr() => _"),
                ("inout", "p1.as_ptr() => _"),
                ("inout", "p2.as_ptr() => _"),
            ],
            rust_decl="fn p384_montjmixadd_alt(p3: &mut [u64; 18], p1: &[u64; 18], p2: &[u64; 12])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/p384_montjdouble.S") as input,
        generated("../../rind/src/low/x86_64/p384_montjdouble.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "p384_montjdouble",
            parameter_map=[
                ("inout", "p3.as_mut_ptr() => _"),
                ("inout", "p1.as_ptr() => _"),
            ],
            rust_decl="fn p384_montjdouble(p3: &mut [u64; 18], p1: &[u64; 18])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/p384_montjdouble_alt.S") as input,
        generated("../../rind/src/low/x86_64/p384_montjdouble_alt.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "p384_montjdouble_alt",
            parameter_map=[
                ("inout", "p3.as_mut_ptr() => _"),
                ("inout", "p1.as_ptr() => _"),
            ],
            rust_decl="fn p384_montjdouble_alt(p3: &mut [u64; 18], p1: &[u64; 18])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/p384_montjscalarmul.S") as input,
        generated("../../rind/src/low/x86_64/p384_montjscalarmul.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "p384_montjscalarmul",
            parameter_map=[
                ("inout", "res.as_mut_ptr() => _"),
                ("inout", "scalar.as_ptr() => _"),
                ("inout", "point.as_ptr() => _"),
            ],
            hoist=["proc", "Lp384_montjscalarmul_p384_montjdouble", "ret"],
            rust_decl="fn p384_montjscalarmul(res: &mut [u64; 18], scalar: &[u64; 6], point: &[u64; 18])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/p384/p384_montjscalarmul_alt.S") as input,
        generated("../../rind/src/low/x86_64/p384_montjscalarmul_alt.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "p384_montjscalarmul_alt",
            parameter_map=[
                ("inout", "res.as_mut_ptr() => _"),
                ("inout", "scalar.as_ptr() => _"),
                ("inout", "point.as_ptr() => _"),
            ],
            hoist=["proc", "Lp384_montjscalarmul_alt_p384_montjdouble", "ret"],
            rust_decl="fn p384_montjscalarmul_alt(res: &mut [u64; 18], scalar: &[u64; 6], point: &[u64; 18])",
        )
        parse_file(input, d)

    # aarch64
    with (
        open("../../thirdparty/s2n-bignum/arm/p384/bignum_montsqr_p384_alt.S") as input,
        generated("../../rind/src/low/aarch64/bignum_montsqr_p384.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "bignum_montsqr_p384_alt",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
            ],
            rust_decl="fn bignum_montsqr_p384(z: &mut [u64; 6], x: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/p384/bignum_montmul_p384_alt.S") as input,
        generated("../../rind/src/low/aarch64/bignum_montmul_p384.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "bignum_montmul_p384_alt",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
                ("inout", "y.as_ptr() => _"),
            ],
            rust_decl="fn bignum_montmul_p384(z: &mut [u64; 6], x: &[u64; 6], y: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/p384/bignum_add_p384.S") as input,
        generated("../../rind/src/low/aarch64/bignum_add_p384.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "bignum_add_p384",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
                ("inout", "y.as_ptr() => _"),
            ],
            rust_decl="fn bignum_add_p384(z: &mut [u64; 6], x: &[u64; 6], y: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/p384/bignum_demont_p384.S") as input,
        generated("../../rind/src/low/aarch64/bignum_demont_p384.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "bignum_demont_p384",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
            ],
            rust_decl="fn bignum_demont_p384(z: &mut [u64; 6], x: &[u64; 6])",
            # The AArch64 core theorem's frame permits both registers.
            extra_clobbers=("x11", "x12"),
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/p384/bignum_tomont_p384.S") as input,
        generated("../../rind/src/low/aarch64/bignum_tomont_p384.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "bignum_tomont_p384",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
            ],
            rust_decl="fn bignum_tomont_p384(z: &mut [u64; 6], x: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/p384/bignum_neg_p384.S") as input,
        generated("../../rind/src/low/aarch64/bignum_neg_p384.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "bignum_neg_p384",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
            ],
            rust_decl="fn bignum_neg_p384(z: &mut [u64; 6], x: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/p384/bignum_inv_p384.S") as input,
        generated("../../rind/src/low/aarch64/bignum_inv_p384.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "bignum_inv_p384",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
            ],
            rust_decl="fn bignum_inv_p384(z: &mut [u64; 6], x: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/p384/bignum_mod_n384_6.S") as input,
        generated("../../rind/src/low/aarch64/bignum_mod_n384.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "bignum_mod_n384_6",
            parameter_map=[
                ("inout", "z.as_mut_ptr() => _"),
                ("inout", "x.as_ptr() => _"),
            ],
            rust_decl="fn bignum_mod_n384(z: &mut [u64; 6], x: &[u64; 6])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/p384/p384_montjadd_alt.S") as input,
        generated("../../rind/src/low/aarch64/p384_montjadd.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "p384_montjadd_alt",
            parameter_map=[
                ("inout", "p3.as_mut_ptr() => _"),
                ("inout", "p1.as_ptr() => _"),
                ("inout", "p2.as_ptr() => _"),
            ],
            rust_decl="fn p384_montjadd(p3: &mut [u64; 18], p1: &[u64; 18], p2: &[u64; 18])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/p384/p384_montjmixadd_alt.S") as input,
        generated("../../rind/src/low/aarch64/p384_montjmixadd.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "p384_montjmixadd_alt",
            parameter_map=[
                ("inout", "p3.as_mut_ptr() => _"),
                ("inout", "p1.as_ptr() => _"),
                ("inout", "p2.as_ptr() => _"),
            ],
            rust_decl="fn p384_montjmixadd(p3: &mut [u64; 18], p1: &[u64; 18], p2: &[u64; 12])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/p384/p384_montjdouble_alt.S") as input,
        generated("../../rind/src/low/aarch64/p384_montjdouble.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "p384_montjdouble_alt",
            parameter_map=[
                ("inout", "p3.as_mut_ptr() => _"),
                ("inout", "p1.as_ptr() => _"),
            ],
            rust_decl="fn p384_montjdouble(p3: &mut [u64; 18], p1: &[u64; 18])",
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/p384/p384_montjscalarmul_alt.S") as input,
        generated("../../rind/src/low/aarch64/p384_montjscalarmul.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "p384_montjscalarmul_alt",
            parameter_map=[
                ("inout", "res.as_mut_ptr() => _"),
                ("inout", "scalar.as_ptr() => _"),
                ("inout", "point.as_ptr() => _"),
            ],
            hoist=["proc", "Lp384_montjscalarmul_alt_p384_montjdouble", "ret"],
            rust_decl="fn p384_montjscalarmul(res: &mut [u64; 18], scalar: &[u64; 6], point: &[u64; 18])",
            # The AArch64 core theorem's frame permits every vector register the ABI does.
            extra_clobbers=tuple(f"v{n}" for n in range(32)),
        )
        parse_file(input, d)
