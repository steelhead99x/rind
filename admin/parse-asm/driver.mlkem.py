from driver import (
    Architecture_aarch64,
    Architecture_amd64,
    RustDriver,
    generated,
)
from parse import parse_file

# Each routine takes its polynomials as `MlkemPoly` and their mulcaches as
# `MlkemMulCache`, and x86_64's its constants as `QData`, whose types make
# them 32-byte aligned for the AVX2 routines' aligned loads and stores, so no
# safe caller can pass a misaligned one.
POLY = "crate::low::generic::mlkem::MlkemPoly"
CACHE = "crate::low::generic::mlkem::MlkemMulCache"
QDATA = "super::mlkem::QData"


# The harness's arguments: zero polynomials and mulcaches, made afresh where
# `&mut`, since a `&mut` of a constant warns, and x86_64's constants.
POLY_MUT = "&mut %s([0; 256])" % POLY
POLY_REF = "&%s::ZERO" % POLY
CACHE_MUT = "&mut %s([0; 128])" % CACHE
Q_DATA = "&super::mlkem::Q_DATA"
REJ_ARGS = [POLY_MUT, "&[0x55; 168]", "&super::mlkem::MLKEM_REJ_UNIFORM_TABLE"]


# The base multiplications read `K` polynomials of each factor, and their
# mulcaches, back to back.
basemul_parameters = [
    ("inout", "r.0.as_mut_ptr() => _"),
    ("inout", "a.as_ptr() => _"),
    ("inout", "b.as_ptr() => _"),
    ("inout", "bt.as_ptr() => _"),
]


def basemul_decl(k):
    return "fn mlkem_basemul_k%d(r: &mut %s, a: &[%s; %d], b: &[%s; %d], bt: &[%s; %d])" % (
        k, POLY, POLY, k, POLY, k, CACHE, k,
    )


def basemul_harness(k):
    polys = "&[%s::ZERO; %d]" % (POLY, k)
    return [POLY_MUT, polys, polys, "&[%s::ZERO; %d]" % (CACHE, k)]


if __name__ == "__main__":
    with (
        open("../../thirdparty/s2n-bignum/x86/mlkem/mlkem_ntt.S") as input,
        generated("../../rind/src/low/x86_64/mlkem_ntt.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "mlkem_ntt_x86",
            parameter_map=[
                ("inout", "a.0.as_mut_ptr() => _"),
                ("inout", "qdata.0.as_ptr() => _"),
            ],
            rust_decl="fn mlkem_ntt(a: &mut %s, qdata: &%s)" % (POLY, QDATA),
            abi_args=[POLY_MUT, Q_DATA],
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/mlkem/mlkem_intt.S") as input,
        generated("../../rind/src/low/x86_64/mlkem_intt.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "mlkem_intt_x86",
            parameter_map=[
                ("inout", "a.0.as_mut_ptr() => _"),
                ("inout", "qdata.0.as_ptr() => _"),
            ],
            rust_decl="fn mlkem_intt(a: &mut %s, qdata: &%s)" % (POLY, QDATA),
            abi_args=[POLY_MUT, Q_DATA],
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/mlkem/mlkem_tobytes.S") as input,
        generated("../../rind/src/low/x86_64/mlkem_tobytes.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "mlkem_tobytes",
            parameter_map=[
                ("inout", "r.as_mut_ptr() => _"),
                ("inout", "a.0.as_ptr() => _"),
            ],
            rust_decl="fn mlkem_tobytes(r: &mut [u8; 384], a: &%s)" % POLY,
            abi_args=[None, POLY_REF],
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/mlkem/mlkem_frombytes.S") as input,
        generated("../../rind/src/low/x86_64/mlkem_frombytes.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "mlkem_frombytes",
            parameter_map=[
                ("inout", "r.0.as_mut_ptr() => _"),
                ("inout", "a.as_ptr() => _"),
            ],
            rust_decl="fn mlkem_frombytes(r: &mut %s, a: &[u8; 384])" % POLY,
            abi_args=[POLY_MUT, None],
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/mlkem/mlkem_tomont.S") as input,
        generated("../../rind/src/low/x86_64/mlkem_tomont.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "mlkem_tomont",
            parameter_map=[
                ("inout", "a.0.as_mut_ptr() => _"),
            ],
            rust_decl="fn mlkem_tomont(a: &mut %s)" % POLY,
            abi_args=[POLY_MUT],
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/mlkem/mlkem_unpack.S") as input,
        generated("../../rind/src/low/x86_64/mlkem_unpack.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "mlkem_unpack",
            parameter_map=[
                ("inout", "a.0.as_mut_ptr() => _"),
            ],
            rust_decl="fn mlkem_unpack(a: &mut %s)" % POLY,
            # s2n-bignum's frame lets the routine change RAX, which its
            # instructions never name, so the clobber scan can't find it.
            return_map=("out", "_"),
            abi_args=[POLY_MUT],
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/mlkem/mlkem_mulcache_compute.S") as input,
        generated("../../rind/src/low/x86_64/mlkem_mulcache_compute.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "mlkem_mulcache_compute_x86",
            parameter_map=[
                ("inout", "x.0.as_mut_ptr() => _"),
                ("inout", "a.0.as_ptr() => _"),
                ("inout", "qdata.0.as_ptr() => _"),
            ],
            rust_decl="fn mlkem_mulcache_compute(x: &mut %s, a: &%s, qdata: &%s)"
            % (CACHE, POLY, QDATA),
            abi_args=[CACHE_MUT, POLY_REF, Q_DATA],
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/mlkem/mlkem_basemul_k2.S") as input,
        generated("../../rind/src/low/x86_64/mlkem_basemul_k2.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "mlkem_basemul_k2",
            parameter_map=basemul_parameters,
            rust_decl=basemul_decl(2),
            abi_args=basemul_harness(2),
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/mlkem/mlkem_basemul_k3.S") as input,
        generated("../../rind/src/low/x86_64/mlkem_basemul_k3.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "mlkem_basemul_k3",
            parameter_map=basemul_parameters,
            rust_decl=basemul_decl(3),
            abi_args=basemul_harness(3),
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/mlkem/mlkem_basemul_k4.S") as input,
        generated("../../rind/src/low/x86_64/mlkem_basemul_k4.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "mlkem_basemul_k4",
            parameter_map=basemul_parameters,
            rust_decl=basemul_decl(4),
            abi_args=basemul_harness(4),
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/x86/mlkem/mlkem_reduce.S") as input,
        generated("../../rind/src/low/x86_64/mlkem_reduce.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "mlkem_reduce",
            parameter_map=[
                ("inout", "a.0.as_mut_ptr() => _"),
            ],
            rust_decl="fn mlkem_reduce(a: &mut %s)" % POLY,
            abi_args=[POLY_MUT],
        )
        parse_file(input, d)

    with (
        open(
            "../../thirdparty/s2n-bignum/x86/mlkem/mlkem_rej_uniform_VARIABLE_TIME.S"
        ) as input,
        generated("../../rind/src/low/x86_64/mlkem_rej_uniform_vartime.rs") as output,
    ):
        d = RustDriver(output, Architecture_amd64)
        d.emit_rust_function(
            "mlkem_rej_uniform_VARIABLE_TIME",
            return_value=("u64", "ret", "ret"),
            parameter_map=[
                ("inout", "r.0.as_mut_ptr() => _"),
                ("inout", "input.as_ptr() => _"),
                ("inout", "input.len() => _"),
                ("inout", "table.as_ptr() => _"),
            ],
            return_map=("out", "ret"),
            assertions=["input.len().is_multiple_of(12)"],
            rust_decl="fn mlkem_rej_uniform_vartime(r: &mut %s, input: &[u8], table: &[i8; 4096]) -> u64"
            % POLY,
            abi_args=REJ_ARGS,
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/mlkem/mlkem_ntt.S") as input,
        generated("../../rind/src/low/aarch64/mlkem_ntt.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "mlkem_ntt",
            parameter_map=[
                ("inout", "a.0.as_mut_ptr() => _"),
                ("inout", "z_01234.as_ptr() => _"),
                ("inout", "z_56.as_ptr() => _"),
            ],
            rust_decl="fn mlkem_ntt(a: &mut %s, z_01234: &[i16; 80], z_56: &[i16; 384])" % POLY,
            abi_args=[POLY_MUT, None, None],
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/mlkem/mlkem_intt.S") as input,
        generated("../../rind/src/low/aarch64/mlkem_intt.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "mlkem_intt",
            parameter_map=[
                ("inout", "a.0.as_mut_ptr() => _"),
                ("inout", "z_01234.as_ptr() => _"),
                ("inout", "z_56.as_ptr() => _"),
            ],
            rust_decl="fn mlkem_intt(a: &mut %s, z_01234: &[i16; 80], z_56: &[i16; 384])" % POLY,
            abi_args=[POLY_MUT, None, None],
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/mlkem/mlkem_tobytes.S") as input,
        generated("../../rind/src/low/aarch64/mlkem_tobytes.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "mlkem_tobytes",
            parameter_map=[
                ("inout", "r.as_mut_ptr() => _"),
                ("inout", "a.0.as_ptr() => _"),
            ],
            rust_decl="fn mlkem_tobytes(r: &mut [u8; 384], a: &%s)" % POLY,
            abi_args=[None, POLY_REF],
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/mlkem/mlkem_tomont.S") as input,
        generated("../../rind/src/low/aarch64/mlkem_tomont.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "mlkem_tomont",
            parameter_map=[
                ("inout", "a.0.as_mut_ptr() => _"),
            ],
            rust_decl="fn mlkem_tomont(a: &mut %s)" % POLY,
            abi_args=[POLY_MUT],
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/mlkem/mlkem_mulcache_compute.S") as input,
        generated("../../rind/src/low/aarch64/mlkem_mulcache_compute.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "mlkem_mulcache_compute",
            parameter_map=[
                ("inout", "x.0.as_mut_ptr() => _"),
                ("inout", "a.0.as_ptr() => _"),
                ("inout", "z.as_ptr() => _"),
                ("inout", "t.as_ptr() => _"),
            ],
            rust_decl="fn mlkem_mulcache_compute(x: &mut %s, a: &%s, z: &[i16; 128], t: &[i16; 128])"
            % (CACHE, POLY),
            abi_args=[CACHE_MUT, POLY_REF, None, None],
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/mlkem/mlkem_basemul_k2.S") as input,
        generated("../../rind/src/low/aarch64/mlkem_basemul_k2.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "mlkem_basemul_k2",
            parameter_map=basemul_parameters,
            rust_decl=basemul_decl(2),
            abi_args=basemul_harness(2),
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/mlkem/mlkem_basemul_k3.S") as input,
        generated("../../rind/src/low/aarch64/mlkem_basemul_k3.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "mlkem_basemul_k3",
            parameter_map=basemul_parameters,
            rust_decl=basemul_decl(3),
            abi_args=basemul_harness(3),
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/mlkem/mlkem_basemul_k4.S") as input,
        generated("../../rind/src/low/aarch64/mlkem_basemul_k4.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "mlkem_basemul_k4",
            parameter_map=basemul_parameters,
            rust_decl=basemul_decl(4),
            abi_args=basemul_harness(4),
        )
        parse_file(input, d)

    with (
        open("../../thirdparty/s2n-bignum/arm/mlkem/mlkem_reduce.S") as input,
        generated("../../rind/src/low/aarch64/mlkem_reduce.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "mlkem_reduce",
            parameter_map=[
                ("inout", "a.0.as_mut_ptr() => _"),
            ],
            rust_decl="fn mlkem_reduce(a: &mut %s)" % POLY,
            abi_args=[POLY_MUT],
        )
        parse_file(input, d)

    with (
        open(
            "../../thirdparty/s2n-bignum/arm/mlkem/mlkem_rej_uniform_VARIABLE_TIME.S"
        ) as input,
        generated("../../rind/src/low/aarch64/mlkem_rej_uniform_vartime.rs") as output,
    ):
        d = RustDriver(output, Architecture_aarch64)
        d.emit_rust_function(
            "mlkem_rej_uniform_VARIABLE_TIME",
            return_value=("u64", "ret", "ret"),
            parameter_map=[
                ("inout", "r.0.as_mut_ptr() => ret"),
                ("inout", "input.as_ptr() => _"),
                ("inout", "input.len() => _"),
                ("inout", "table.as_ptr() => _"),
            ],
            rust_decl="fn mlkem_rej_uniform_vartime(r: &mut %s, input: &[u8], table: &[i8; 4096]) -> u64"
            % POLY,
            abi_args=REJ_ARGS,
        )
        parse_file(input, d)
