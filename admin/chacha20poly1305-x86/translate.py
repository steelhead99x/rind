"""Translate one AT&T instruction of aws-lc's x86_64 ChaCha20-Poly1305 text,
or of BoringSSL's AVX2 or AVX-512 AES-GCM text, into a term of rind's x86_64
model (`RindIsa/X86_64.lean`)."""
import re

GPR = {'rax', 'rcx', 'rdx', 'rbx', 'rsp', 'rbp', 'rsi', 'rdi',
       'r8', 'r9', 'r10', 'r11', 'r12', 'r13', 'r14', 'r15'}
GPR32 = {'eax': 'rax', 'ecx': 'rcx', 'edx': 'rdx', 'ebx': 'rbx', 'r10d': 'r10'}


def split_ops(s):
    out, d, cur = [], 0, ''
    for ch in s:
        if ch == '(':
            d += 1
        if ch == ')':
            d -= 1
        if ch == ',' and d == 0:
            out.append(cur.strip())
            cur = ''
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


def num(s):
    s = s.replace(' ', '')
    if not re.fullmatch(r'[-+0-9x*a-fA-F()]+', s):
        raise ValueError(s)
    return int(eval(s))


def lean_int(v):
    return f'({v})' if v < 0 else str(v)


def ident(name):
    """`name` in lower camel case: `inc_2blocks` is `inc2blocks`."""
    s = re.sub(r'[^A-Za-z0-9]+', '_', name).strip('_')
    parts = s.split('_')
    return parts[0] + ''.join(p[:1].upper() + p[1:] for p in parts[1:])


def static(name):
    """A BoringSSL static's name and words, as the Lean file defines them."""
    return f'{ident(name)}Name {ident(name)}'


class Op:
    """An operand: kind is 'r' (gpr), 'r32', 'x' (xmm), 'y' (ymm), 'z' (zmm),
    'k' (an opmask register), 'imm', 'mem' (base, index, scale, disp), 'sym'
    (aws-lc's static, disp), 'rip' (the start of one of BoringSSL's statics,
    by name). A write mask, `{%k1}` and `{z}` as BoringSSL's Rust-escaped text
    doubles their braces, is `mask` (its number) and `zero`."""

    def __init__(s, text):
        s.text = text
        t = text
        s.mask, s.zero = None, False
        mk = re.fullmatch(r'(.+?)\{\{%k([1-7])\}\}(\{\{z\}\})?', t)
        if mk:
            t, s.mask, s.zero = mk.group(1), int(mk.group(2)), bool(mk.group(3))
        if t.startswith('$'):
            s.kind, s.v = 'imm', num(t[1:])
        elif t.startswith('%xmm'):
            s.kind, s.v = 'x', int(t[4:])
        elif t.startswith('%ymm'):
            s.kind, s.v = 'y', int(t[4:])
        elif t.startswith('%zmm'):
            s.kind, s.v = 'z', int(t[4:])
        elif re.fullmatch(r'%k[1-7]', t):
            s.kind, s.v = 'k', int(t[2:])
        elif t.startswith('%') and t[1:] in GPR:
            s.kind, s.v = 'r', t[1:]
        elif t.startswith('%') and t[1:] in GPR32:
            s.kind, s.v = 'r32', GPR32[t[1:]]
        elif re.fullmatch(r'\{(bswap_mask|gfpoly|ctr_pattern|inc_2blocks|inc_4blocks)\}\(%rip\)', t):
            s.kind, s.v = 'rip', t[1:t.index('}')]
        elif t.endswith('(%rip)'):
            m = re.fullmatch(r'\{(chacha20_consts|and_masks)\}([-+0-9 ]*)\(%rip\)', t)
            if not m:
                raise ValueError(t)
            d = num(m.group(2)) if m.group(2).strip() else 0
            if m.group(1) == 'and_masks':
                d += 192
            s.kind, s.v = 'sym', d
        else:
            m = re.fullmatch(r'([-+0-9 *x]*)\((%\w+)(?:,(%\w+),(\d))?\)', t)
            if not m:
                raise ValueError(t)
            d = num(m.group(1)) if m.group(1).strip() else 0
            base = m.group(2)[1:]
            idx = m.group(3)[1:] if m.group(3) else None
            sc = int(m.group(4)) if m.group(4) else 1
            assert base in GPR and (idx is None or idx in GPR) and sc in (1, 2, 4, 8), t
            s.kind, s.v = 'mem', (base, idx, sc, d)

    def reg(s):
        assert s.kind in ('r', 'r32'), s.text
        return '.' + s.v

    def xr(s):
        assert s.kind in ('x', 'y', 'z') and s.v < 16, s.text
        return f'.xmm{s.v}'

    def vr(s):
        """A `VReg`, of all thirty-two vector registers."""
        assert s.kind in ('x', 'y', 'z'), s.text
        return f'(.lo .xmm{s.v})' if s.v < 16 else f'(.hi .xmm{s.v})'

    def kr(s):
        assert s.kind == 'k', s.text
        return f'.k{s.v}'

    def unmasked(s):
        return s.mask is None

    def memop(s):
        assert s.kind == 'mem', s.text
        b, i, sc, d = s.v
        if i is None:
            return f'(m .{b} {lean_int(d)})'
        if sc != 1:
            return f'(ms .{b} .{i} {sc} {lean_int(d)})'
        return f'(mi .{b} .{i} {lean_int(d)})'

    def mem(s):
        """A rind `Mem`: a MemOp or the constants."""
        if s.kind == 'sym':
            return f'(.sym (k {lean_int(s.v)}))'
        return f'(.op {s.memop()})'

    def src(s):
        if s.kind == 'r':
            return f'(.reg .{s.v})'
        if s.kind == 'imm':
            return f'(.imm {lean_int(s.v)})'
        if s.kind == 'mem':
            return f'(.mem {s.memop()})'
        raise ValueError(s.text)


ALU = {'addq': 'add', 'adcq': 'adc', 'subq': 'sub', 'sbbq': 'sbb', 'andq': 'and',
       'xorq': 'xor', 'cmpq': 'cmp', 'testq': 'test', 'orq': 'or'}
XBIN = {'paddd': 'paddd', 'pxor': 'pxor', 'pand': 'pand', 'pshufb': 'pshufb', 'por': 'por',
        'movdqa': 'movdqa'}
XSHIFT = {'pslld', 'psrld', 'pslldq', 'psrldq'}
VBIN = {'vpaddd': 'vpaddd', 'vpxor': 'vpxor', 'vpshufb': 'vpshufb', 'vpand': 'vpand',
        'vaesenc': 'vaesenc', 'vaesenclast': 'vaesenclast', 'vpunpckhqdq': 'vpunpckhqdq'}
VSHIFT = {'vpslld': 'pslld', 'vpsrld': 'psrld'}


def vlen(o):
    return '.l256' if o.kind == 'y' else '.l128'


# EVEX.512 instructions between registers that act on each 128-bit lane as
# VG's `ZBinOp`s, of any of the thirty-two registers (`ZVOp.bin`).
ZBIN = {'vpaddd', 'vpxord', 'vpshufb', 'vaesenc', 'vaesenclast'}


def tr_avx512(mn, ops):
    """The Lean term of an AVX-512 instruction, or of the scalar ones only
    BoringSSL's AVX-512 kernels use, or None if it is not one."""
    n = len(ops)
    if not all(o.unmasked() for o in ops) and mn != 'vmovdqu8':
        raise ValueError(f'a write mask on {mn}')
    if mn == 'kmovq' and n == 2 and ops[1].kind == 'k':
        return f'.kmovq {ops[1].kr()} {ops[0].reg()}'
    if mn == 'bzhiq' and n == 3:
        i, a, d = ops
        return f'.bzhi {d.reg()} {a.reg()} {i.reg()}'
    if mn == 'negq' and n == 1:
        return f'.neg {ops[0].reg()}'
    if not any(o.kind == 'z' for o in ops):
        if mn == 'vpxord' and n == 3 and all(o.kind == 'x' for o in ops):
            a, b, d = ops
            return f'.vpxordX {d.xr()} {b.xr()} {a.xr()}'
        if mn == 'vpternlogd' and n == 4 and all(o.kind == 'x' for o in ops[1:]):
            i, a, b, d = ops
            return f'v (.vpternlogd .l128 {d.xr()} {b.xr()} {a.xr()} {i.v})'
        return None
    if mn == 'vbroadcasti32x4' and n == 2:
        a, d = ops
        h = 'H' if d.v >= 16 else ''
        if a.kind == 'rip':
            return f'.rip (.vbroadcasti32x4{h} .xmm{d.v}) {static(a.v)}'
        return f'.vg (.vbroadcasti32x4{h} .xmm{d.v} {a.memop()})'
    if mn in ZBIN and n == 3:
        a, b, d = ops
        if a.kind == 'z':
            return f'.zv (.bin .{mn} {d.vr()} {b.vr()} {a.vr()})'
        if a.kind == 'mem':
            return f'.zbinLoad .{mn} {d.xr()} {b.xr()} {a.memop()}'
        if a.kind == 'rip':
            return f'.rip (.zbin .{mn} {d.xr()} {b.xr()}) {static(a.v)}'
    if mn == 'vpclmulqdq' and n == 4:
        i, a, b, d = ops
        return f'.zv (.vpclmulqdq {d.vr()} {b.vr()} {a.vr()} {i.v})'
    if mn == 'vpternlogd' and n == 4:
        i, a, b, d = ops
        return f'.zv (.vpternlogd {d.vr()} {b.vr()} {a.vr()} {i.v})'
    if mn == 'vpshufd' and n == 3:
        i, a, d = ops
        return f'.zv (.vpshufd {d.vr()} {a.vr()} {i.v})'
    if mn == 'vextracti32x4' and n == 3:
        i, a, d = ops
        return f'.vg (.zop (.vextracti32x4 {d.xr()} {a.xr()} {i.v}))'
    if mn == 'vmovdqu8' and n == 2:
        a, b = ops
        if a.kind == 'mem' and b.kind == 'z':
            if b.unmasked():
                return f'.vmovdqu8Load {b.vr()} {a.memop()}'
            assert b.zero, b.text
            return f'.vmovdqu8LoadZ {b.vr()} .k{b.mask} {a.memop()}'
        if a.kind == 'z' and b.kind == 'mem':
            if b.unmasked():
                return f'.vmovdqu8Store {b.memop()} {a.xr()}'
            assert not b.zero, b.text
            return f'.vmovdqu8StoreK {b.memop()} .k{b.mask} {a.vr()}'
        if a.kind == 'z' and b.kind == 'z' and b.mask is not None and b.zero:
            return f'.vmovdqu8MovZ {b.vr()} {a.vr()} .k{b.mask}'
    raise ValueError(f'no translation: {mn} {[o.text for o in ops]}')


def decode_bytes(bs):
    """The `.byte` instructions aws-lc's perlasm writes: PALIGNR, PSHUFB, and
    MOVQ r64, xmm."""
    assert bs[0] == 0x66
    i = 1
    rex = 0
    if 0x40 <= bs[i] <= 0x4F:
        rex = bs[i]
        i += 1
    r_ext, b_ext = (rex >> 2) & 1, rex & 1
    w = (rex >> 3) & 1
    if bs[i:i + 3] == [0x0F, 0x3A, 0x0F]:
        modrm, imm = bs[i + 3], bs[i + 4]
        assert modrm >> 6 == 3 and len(bs) == i + 5
        d = r_ext * 8 + ((modrm >> 3) & 7)
        s = b_ext * 8 + (modrm & 7)
        return f'palignr\t${imm},%xmm{s},%xmm{d}'
    if bs[i:i + 3] == [0x0F, 0x38, 0x00]:
        modrm = bs[i + 3]
        assert modrm >> 6 == 3 and len(bs) == i + 4
        d = r_ext * 8 + ((modrm >> 3) & 7)
        s = b_ext * 8 + (modrm & 7)
        return f'pshufb\t%xmm{s},%xmm{d}'
    if bs[i:i + 2] == [0x0F, 0x7E] and w:
        modrm = bs[i + 2]
        assert modrm >> 6 == 3 and len(bs) == i + 3
        x = r_ext * 8 + ((modrm >> 3) & 7)
        g = ['rax', 'rcx', 'rdx', 'rbx', 'rsp', 'rbp', 'rsi', 'rdi'][modrm & 7] if not b_ext else f'r{8 + (modrm & 7)}'
        return f'movq\t%xmm{x},%{g}'
    raise ValueError(bs)


def normalize(s):
    """aws-lc's text of an instruction, `.byte` lines decoded to mnemonics."""
    s = s.strip()
    if s.startswith('.byte'):
        bs = [int(b, 0) for b in s.split(None, 1)[1].split(',')]
        return decode_bytes(bs)
    return s


def tr(s):
    """The Lean term of the instruction `s`."""
    parts = s.split(None, 1)
    mn = parts[0]
    ops = [Op(o) for o in split_ops(parts[1])] if len(parts) > 1 else []
    n = len(ops)
    t = tr_avx512(mn, ops)
    if t is not None:
        return t
    # Scalar.
    if mn == 'movq' and n == 2:
        a, b = ops
        if a.kind == 'x' and b.kind == 'r':
            return f'.vg (.movqR {b.reg()} {a.xr()})'
        if b.kind == 'r':
            return f'.vg (.mov {b.reg()} {a.src()})'
        if b.kind == 'mem' and a.kind == 'r':
            return f'.vg (.store {b.memop()} {a.reg()})'
    if mn == 'xorl' and n == 2 and ops[0].kind == 'r32' and ops[1].kind == 'r32':
        return f'.vg (.alu32 .xor {ops[1].reg()} (.reg {ops[0].reg()}))'
    if mn == 'cmpl' and n == 2 and ops[0].kind == 'imm' and ops[1].kind == 'r32':
        return f'.vg (.alu32 .cmp {ops[1].reg()} {ops[0].src()})'
    if mn == 'prefetcht0' and n == 1:
        return f'.prefetcht0 {ops[0].memop()}'
    if mn in ALU and n == 2:
        a, b = ops
        if b.kind == 'r' and b.v == 'rsp' and a.kind == 'imm' and mn in ('addq', 'subq'):
            return f'.aluRsp .{ALU[mn]} {lean_int(a.v)}'
        return f'.vg (.alu .{ALU[mn]} {b.reg()} {a.src()})'
    if mn == 'mulq' and n == 1:
        return f'.vg (.mul {ops[0].reg()})'
    if mn == 'imulq' and n == 2:
        return f'.vg (.imul {ops[1].reg()} {ops[0].reg()})'
    if mn in ('shrq', 'shlq') and n == 2:
        return f'.vg (.shift .{mn[:3]} {ops[1].reg()} {ops[0].v})'
    if mn == 'shrdq' and n == 3:
        return f'.shrd {ops[2].reg()} {ops[1].reg()} {ops[0].v}'
    if mn == 'decq' and n == 1:
        return f'.dec {ops[0].reg()}'
    if mn == 'incq' and n == 1:
        return f'.inc {ops[0].reg()}'
    if mn == 'leaq' and n == 2:
        a, b = ops
        if a.kind == 'sym':
            return f'.leaSym {b.reg()} (k {lean_int(a.v)})'
        assert b.v != 'rsp'
        return f'.lea {b.reg()} {a.memop()}'
    if mn == 'mulxq' and n == 3:
        return f'.vg (.mulx {ops[2].reg()} {ops[1].reg()} {ops[0].src()})'
    if mn == 'cmovcq' and n == 2:
        return f'.vg (.cmov .b {ops[1].reg()} {ops[0].src()})'
    if mn == 'cmovgq' and n == 2:
        return f'.cmov .g {ops[1].reg()} {ops[0].reg()}'
    if mn == 'pushq' and n == 1:
        return f'.push {ops[0].reg()}'
    if mn == 'popq' and n == 1:
        return f'.pop {ops[0].reg()}'
    # AVX2.
    if mn == 'vzeroupper':
        return 'v .vzeroupper'
    if mn in ('vmovdqa', 'vmovdqu') and n == 2:
        a, b = ops
        if a.kind in 'xy' and b.kind in 'xy' and mn == 'vmovdqa':
            return f'v (.vmovdqa {vlen(a)} {b.xr()} {a.xr()})'
        if mn == 'vmovdqa' and b.kind in 'xy':
            return f'.vmovdqaLoad {vlen(b)} {b.xr()} {a.mem()}'
        if mn == 'vmovdqa' and a.kind in 'xy':
            return f'.vmovdqaStore {vlen(a)} {b.memop()} {a.xr()}'
        if mn == 'vmovdqu' and b.kind in 'xy' and a.kind == 'rip':
            return f'.rip (.vmovdqu {vlen(b)} {b.xr()}) {static(a.v)}'
        if mn == 'vmovdqu' and b.kind in 'xy' and a.kind == 'mem':
            return f'.vg (.vmovdquLoad {vlen(b)} {b.xr()} {a.memop()})'
        if mn == 'vmovdqu' and a.kind in 'xy' and b.kind == 'mem':
            return f'.vg (.vmovdquStore {vlen(a)} {b.memop()} {a.xr()})'
    if mn == 'vbroadcasti128' and n == 2:
        if ops[0].kind == 'rip':
            return f'.rip (.vbroadcasti128 {ops[1].xr()}) {static(ops[0].v)}'
        return f'.vg (.vbroadcasti128 {ops[1].xr()} {ops[0].memop()})'
    if mn in VBIN and n == 3:
        a, b, d = ops
        op = VBIN[mn]
        if a.kind in 'xy':
            return f'v (.vbin .{op} {vlen(d)} {d.xr()} {b.xr()} {a.xr()})'
        if a.kind == 'mem':
            return f'.vg (.vbinLoad .{op} {vlen(d)} {d.xr()} {b.xr()} {a.memop()})'
        if a.kind == 'sym':
            return f'.vbinSym .{op} {vlen(d)} {d.xr()} {b.xr()} (k {lean_int(a.v)})'
        if a.kind == 'rip':
            return f'.rip (.vbin .{op} {vlen(d)} {d.xr()} {b.xr()}) {static(a.v)}'
    if mn in VSHIFT and n == 3:
        a, b, d = ops
        return f'v (.vshift .{VSHIFT[mn]} {vlen(d)} {d.xr()} {b.xr()} {a.v})'
    if mn == 'vpalignr' and n == 4:
        i, a, b, d = ops
        return f'v (.vpalignr {vlen(d)} {d.xr()} {b.xr()} {a.xr()} {i.v})'
    if mn == 'vperm2i128' and n == 4:
        i, a, b, d = ops
        return f'v (.vperm2i128 {d.xr()} {b.xr()} {a.xr()} {i.v})'
    if mn == 'vpclmulqdq' and n == 4:
        i, a, b, d = ops
        return f'v (.vpclmulqdq {vlen(d)} {d.xr()} {b.xr()} {a.xr()} {i.v})'
    if mn == 'vpshufd' and n == 3:
        i, a, d = ops
        return f'v (.vpshufd {vlen(d)} {d.xr()} {a.xr()} {i.v})'
    if mn == 'vextracti128' and n == 3:
        i, a, d = ops
        return f'v (.vextracti128 {d.xr()} {a.xr()} {i.v})'
    # SSE.
    if mn == 'movdqa' and n == 2:
        a, b = ops
        if a.kind == 'x' and b.kind == 'x':
            return f'x (.bin .movdqa {b.xr()} {a.xr()})'
        if a.kind == 'mem' and b.kind == 'x':
            return f'.movdqaLoad {b.xr()} {a.memop()}'
        if a.kind == 'sym' and b.kind == 'x':
            return f'.xload .movdqa {b.xr()} {a.mem()}'
        if a.kind == 'x' and b.kind == 'mem':
            return f'.movdqaStore {b.memop()} {a.xr()}'
    if mn == 'movdqu' and n == 2:
        a, b = ops
        if a.kind == 'mem' and b.kind == 'x':
            return f'.vg (.movdquLoad {b.xr()} {a.memop()})'
        if a.kind == 'x' and b.kind == 'mem':
            return f'.vg (.movdquStore {b.memop()} {a.xr()})'
    if mn in XBIN and n == 2:
        a, b = ops
        if a.kind == 'x':
            return f'x (.bin .{XBIN[mn]} {b.xr()} {a.xr()})'
        return f'.xload .{XBIN[mn]} {b.xr()} {a.mem()}'
    if mn in XSHIFT and n == 2:
        return f'x (.shift .{mn} {ops[1].xr()} {ops[0].v})'
    if mn == 'palignr' and n == 3:
        return f'x (.palignr {ops[2].xr()} {ops[1].xr()} {ops[0].v})'
    if mn == 'pinsrb' and n == 3:
        return f'.pinsrb {ops[2].xr()} {ops[1].memop()} {ops[0].v}'
    if mn == 'pextrb' and n == 3:
        return f'.pextrb {ops[2].memop()} {ops[1].xr()} {ops[0].v}'
    if mn == 'pextrq' and n == 3:
        return f'.pextrq {ops[2].reg()} {ops[1].xr()} {ops[0].v}'
    raise ValueError(f'no translation: {s}')


COND = {'je': '.vg .e', 'jz': '.vg .e', 'jne': '.vg .ne', 'jnz': '.vg .ne', 'jb': '.vg .b',
        'jae': '.vg .ae', 'ja': '.a', 'jbe': '.be', 'jg': '.g', 'jge': '.ge', 'jl': '.l', 'jle': '.le'}
