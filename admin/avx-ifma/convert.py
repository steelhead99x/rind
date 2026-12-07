"""Re-encodes pyca/verified-garbage's AVX-512VL/IFMA x86_64 routines as VEX AVX-IFMA.

usage: convert.py REPO NAME CONVERTED_SIBLINGS(comma separated)

Writes rind/src/low/x86_64/avx_ifma/NAME.rs. Needs x86_64 binutils, as the regenerate
dev shell's x86_64-linux-gnu-{as,objdump,nm}, so the output is the same on any host.
Every EVEX instruction becomes its `{vex}` form once its registers are ymm0 to ymm15,
which the assembler refuses for one with no VEX form, as `vpmadd52luq` and
`vpmadd52huq` have only with AVX-IFMA: a register above ymm15 is renamed onto a ymm
register free across its whole live range, or else a register the range does not use
is saved to a stack slot around it and restored after. The slots are a frame the
routine allocates around the one loop that spills (no red zone, so Windows is safe),
zeroed after the loop and freed. VG's closing wipe of zmm16 to zmm31 is dropped, as
the output never writes them. Any other zmm or mask register fails the run.

The routine that spills also gets the plan of its loop written to
proofs/verified-garbage/AvxIfma/Plan.lean, which `AvxIfma.Progs` applies to VG's
`Prog` to give the code proven there, and `admin/vg-bytes` checks the output is.
"""
import os
import pathlib
import re
import subprocess
import sys


REPO = sys.argv[1]
V = REPO + "/rind/src/low/x86_64/vg/"
name = sys.argv[2]
CONV = set(sys.argv[3].split(","))
WORK = os.environ.get("WORK", ".")
os.chdir(WORK)
src = pathlib.Path(V + name + ".rs").read_text()
m = re.search(r'naked_asm!\(\s*r#"(.*?)"#,(.*?)\n    \)\n\}', src, re.DOTALL)
body, tail = m.group(1), m.group(2)
syms = dict(re.findall(r"(\w+) = sym super::(\w+)::\w+", tail))
sig = (
    re.search(r'(pub\(crate\) unsafe extern "sysv64" fn \w+\([^)]*\)[^{]*)\{', src)
    .group(1)
    .strip()
)
docs = [l for l in src.splitlines() if l.startswith("///")]
FEATURES = "`avx`, `avx2`, `bmi1`, `bmi2`, `adx`, and `avxifma`"
docs = [
    re.sub(
        r"The CPU must support the .*",
        f"The CPU must support the {FEATURES} target features.",
        l,
    )
    if "CPU must support" in l
    else l
    for l in docs
]
b2 = body
for k in syms:
    b2 = b2.replace("{" + k + "}", "stub_" + k)
stubs = "".join(f"stub_{k}: ret\n" for k in syms)
pathlib.Path(f"w_{name}.s").write_text(
    ".text\n.intel_syntax noprefix\n" + b2 + "\n" + stubs
)
subprocess.check_call(["x86_64-linux-gnu-as", f"w_{name}.s", "-o", f"w_{name}.o"])
dis = subprocess.check_output(["x86_64-linux-gnu-objdump", "-d", "-M", "att", f"w_{name}.o"]).decode()
ins = []
for l in dis.splitlines():
    mm = re.match(r"\s*([0-9a-f]+):\t([0-9a-f ]+?)\s*\t(.*)$", l)
    if mm:
        ins.append([int(mm.group(1), 16), mm.group(2).split(), mm.group(3).strip()])
    else:
        mm = re.match(r"\s*([0-9a-f]+):\t([0-9a-f ]+)$", l)
        if mm and ins:
            ins[-1][1].extend(mm.group(2).split())
# cut the stubs
nm = {
    l.split()[2]: int(l.split()[0], 16)
    for l in subprocess.check_output(["x86_64-linux-gnu-nm", f"w_{name}.o"]).decode().splitlines()
    if l.split()[2].startswith("stub_")
}
lim = min(nm.values()) if nm else 1 << 60
# trim padding between body end and first stub: body ends at last ret before lim
ins = [x for x in ins if x[0] < lim]
while ins and ins[-1][2].split()[0] not in ("ret", "jmp"):
    ins.pop()
stubaddr = {v: k[5:] for k, v in nm.items()}
addr2i = {a: i for i, (a, _, _) in enumerate(ins)}
N = len(ins)


def regs(t):
    return [int(x) for x in re.findall(r"%[xy]mm(\d+)", t)]


def rw(t):
    op = t.split()[0]
    if not op.startswith("v") or not re.search(r"[xyz]mm", t):
        return set(), set()
    if op == "vzeroupper" or op == "vzeroall":
        return set(), set()
    args = t.split(None, 1)[1].split("#")[0]
    ops = [o.strip() for o in re.split(r",(?![^()]*\))", args)]
    dst = ops[-1]
    rd = set()
    wr = set()
    for s in ops[:-1]:
        rd |= set(regs(s))
    mm = re.match(r"%[xy]mm(\d+)$", dst)
    if mm:
        d = int(mm.group(1))
        wr.add(d)
        if op.startswith("vpmadd52"):
            rd.add(d)
        if op in ("vpxor", "vpxorq") and len(set(ops)) == 1:
            rd.discard(d)
        if op in ("vpblendd", "vpblendvb"):
            pass
    else:
        rd |= set(regs(dst))
    return rd, wr


RW = [rw(t) for _, _, t in ins]
succ = []
for i, (a, b, t) in enumerate(ins):
    op = t.split()[0]
    s = []
    if op.startswith("j"):
        s.append(addr2i[int(t.split()[1], 16)])
        if op != "jmp":
            s.append(i + 1)
    elif op == "ret":
        pass
    else:
        if i + 1 < N:
            s.append(i + 1)
    succ.append(s)
live_in = [set() for _ in range(N)]
ch = True
while ch:
    ch = False
    for i in range(N - 1, -1, -1):
        lo = set()
        for s in succ[i]:
            lo |= live_in[s]
        rd, wr = RW[i]
        li = (lo - wr) | rd
        if li != live_in[i]:
            live_in[i] = li
            ch = True
live_out = [
    set().union(*[live_in[s] for s in succ[i]]) if succ[i] else set() for i in range(N)
]
HIGH = sorted({r for rd, wr in RW for r in rd | wr if r >= 16})
mapping = [{} for _ in range(N)]
spills = {}
spills_after = {}
slot = {}
jt = {addr2i[int(t.split()[1], 16)] for a, b, t in ins if t.split()[0].startswith("j")}
# Each renamed or spilled web's register and range: the original program's liveness
# does not see what a renaming put there, so a later web must not take a register an
# earlier one holds anywhere in its range.
taken = []
for hi in HIGH:
    idx = [i for i in range(N) if hi in RW[i][0] | RW[i][1]]
    webs = []
    cur = None
    for i in idx:
        rd, wr = RW[i]
        if hi in wr and hi not in rd:
            cur = [i]
            webs.append(cur)
        else:
            assert cur is not None, (name, hi, i, ins[i][2])
            cur.append(i)
    slot[hi] = len(slot) + 1
    for w in webs:
        s, e = w[0], w[-1]
        for i in range(s, e + 1):
            op = ins[i][2].split()[0]
            assert not op.startswith("j") and op != "call", (name, ins[i])
            if i > s:
                assert i not in jt, (name, "jump target inside web")
        used = {p for p, ts, te in taken if ts <= e and s <= te}
        for i in range(s, e + 1):
            used |= RW[i][0] | RW[i][1]
        cand = None
        for p in range(16):
            if p in used:
                continue
            if any(p in live_in[i] for i in range(s, e + 1)) or p in live_out[e]:
                continue
            cand = p
            break
        if cand is None:
            for p in range(16):
                if p in used:
                    continue
                cand = p
                spills.setdefault(s, []).append((p, hi))
                spills_after.setdefault(e, []).append((p, hi))
                break
        assert cand is not None, (name, hi, s, e)
        taken.append((cand, s, e))
        for i in w:
            mapping[i][hi] = cand
nslots = len(slot)
# The loops, each its head and the index of its closing branch.
loops = [(addr2i[int(t.split()[1], 16)], i) for i, (a, b, t) in enumerate(ins)
         if t.split()[0].startswith("j") and t.split()[0] != "jmp" and addr2i[int(t.split()[1], 16)] <= i]
spill_at = sorted(set(spills) | set(spills_after))
loop = None
if spill_at:
    inside = [(h, j) for h, j in loops if h <= spill_at[0] and spill_at[-1] < j]
    assert len(inside) == 1, (name, "spills outside one loop", loops, spill_at)
    loop = inside[0]
    # Every web of the loop's lies within it, so the frame need not span more.
    for p, s0, e0 in taken:
        assert not (s0 < loop[0] <= e0 or s0 <= loop[1] < e0), (name, "web across the loop's ends")
    # The frame is allocated before the head's label and freed after the closing
    # branch, so the loop must be entered only by falling into its head and left
    # only past that branch: no branch from outside into it, none from inside out,
    # and no `ret` within it.
    h, j = loop
    for k, (a, b, t) in enumerate(ins):
        op = t.split()[0]
        if op.startswith("j"):
            tgt = addr2i[int(t.split()[1], 16)]
            assert (h <= tgt <= j) == (h <= k <= j), (name, "branch across the loop's bounds", t)
        assert not (h <= k <= j and op.startswith("ret")), (name, "ret inside the loop")
# The register the wipe of the frame zeroes after the loop: the lowest one not live there.
wipe_reg = None
if loop:
    wipe_reg = min(p for p in range(16) if p not in live_in[loop[1] + 1])
print(
    name,
    "high regs",
    HIGH,
    "spills",
    sum(len(v) for v in spills.values()),
    file=sys.stderr,
)
rets = [i for i, x in enumerate(ins) if x[2].startswith("ret")]
out = []
z = False
nv = 0
LP = name[3:] + "_"
FRAME = 32 * nslots if spills else 0
# VG proves `Target.noResidue` for its routine: nothing it leaves below the caller's
# stack pointer depends on secrets. A converted routine that spills, or calls one
# that does, zeroes that frame after the loop and then frees it, because rind's
# simulation proof (proofs/verified-garbage/AvxIfma) needs both machines' stacks
# equal once the frame is gone. AGENTS.md's clause keeping a proven routine's wipes
# covers this one, until quest/m4/verified/x25519-ifma-spill-wipe.md extends the
# proof to drop it. rind does not prove
# `Target.noResidue` of the re-encoding, so the contract says so instead of
# inheriting VG's guarantee. `frames_<name>` is the routine's own frame plus every
# converted callee's, transitively; admin/avx-ifma/generate's first pass writes them all.
def frames(k):
    f = pathlib.Path(f"frames_{k}")
    return int(f.read_text()) if f.exists() else 0
residue = FRAME + sum(frames(k) for k in syms if k in CONV)
pathlib.Path(f"frames_{name}").write_text(str(residue))
# A frame is allocated below the stack pointer on top of whatever the routine's VG
# code uses, so each contract's figure is VG's plus the frames of the routine and
# of the converted routines it calls, transitively: more than it needs where they
# are not live at once. admin/avx-ifma/generate runs the converter twice, so the
# second pass has every routine's.
docs = [
    re.sub(
        r"the (\d+) bytes of stack below it",
        lambda m: f"the {int(m.group(1)) + residue} bytes of stack below it",
        l,
    )
    for l in docs
]
if residue:
    docs = [
        "/// Unlike VG's routine, it does not promise `Target.noResidue`, which rind does not "
        "prove of the re-encoding."
        if "Target.noResidue" in l
        else l
        for l in docs
    ]
for i, (a, b, t) in enumerate(ins):
    if loop and i == loop[0]:
        out.append(f"lea -{FRAME}(%rsp), %rsp")
    out.append(f".L{LP}{a:x}:")
    for p, hi in spills.get(i, []):
        out.append(f"vmovdqu %ymm{p}, {(slot[hi] - 1) * 32}(%rsp)")
    op = t.split()[0]
    if op.startswith("j"):
        out.append(f"{op} .L{LP}{int(t.split()[1], 16):x}")
    elif op == "lea" and "<stub_" in t:
        sm = re.search(r"<stub_(\w+)>", t)
        reg = t.split("#")[0].strip().split(",")[-1]
        out.append("lea {" + sm.group(1) + "}(%rip), " + reg)
    elif op == "call":
        tgt = int(t.split()[1].split()[0], 16)
        out.append("call {" + stubaddr[tgt] + "}")
    elif op == "ret":
        out.append(".byte 0xc3")
    elif b[0] == "62":
        tt = t.split("#")[0].strip()
        if op == "vpxorq" and "zmm" in tt:
            assert re.fullmatch(r"vpxorq %zmm(1[6-9]|[23]\d),%zmm\1,%zmm\1", tt), (name, tt)
            z = True
            continue
        for hi, lo in mapping[i].items():
            tt = re.sub(rf"%ymm{hi}\b", f"%ymm{lo}", tt)
        assert not re.search(r"ymm(1[6-9]|[23]\d)|zmm|\{k", tt), (name, tt)
        if tt.startswith("vpxorq"):
            tt = tt.replace("vpxorq", "vpxor", 1)
        out.append("{{vex}} " + tt)
        nv += 1
    else:
        assert not mapping[i], t
        out.append(".byte " + ",".join("0x" + x for x in b))
    for p, hi in spills_after.get(i, []):
        out.append(f"vmovdqu {(slot[hi] - 1) * 32}(%rsp), %ymm{p}")
    if loop and i == loop[1]:
        out.append(f"vpxor %xmm{wipe_reg}, %xmm{wipe_reg}, %xmm{wipe_reg}")
        for k in range(nslots):
            out.append(f"vmovdqu %ymm{wipe_reg}, {32 * k}(%rsp)")
        out.append(f"lea {FRAME}(%rsp), %rsp")
FRAME_NOTE = (
    f", and its ymm16 to ymm31 accumulators renamed onto free ymm0 to\n// ymm15, or held there while a {FRAME}-byte frame around its ladder's loop saves\n// what they displace"
    if FRAME
    else ""
)
WIPE_NOTE = (
    ", without its closing wipe of zmm16 to zmm31, which it never\n// writes"
    if z
    else ""
)
symlines = ""
for k, v in syms.items():
    path = f"super::{k}::{k}" if k in CONV else f"super::super::vg::{v}::{k}"
    symlines += f"        {k} = sym {path},\n"
rs = f'''// SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause
// @generated by admin/avx-ifma/convert.py from rind/src/low/x86_64/vg/{name}.rs.
//
// pyca/verified-garbage's `{name}` with its EVEX instructions on ymm registers
// re-encoded as VEX, one for one{FRAME_NOTE}{WIPE_NOTE}.
// Not VG's proven bytes: see the module docs.
//
// Its `# Safety` contract is `vg::{name}`'s, with
// {FEATURES} as the CPU features in place of AVX-512's.

{chr(10).join(docs)}
#[unsafe(naked)]
{sig} {{
    core::arch::naked_asm!(
        r#"{chr(10).join(out)}
.p2align 6"#,
{symlines}        options(att_syntax),
    )
}}
'''
pathlib.Path(f"{REPO}/rind/src/low/x86_64/avx_ifma/{name}.rs").write_text(rs)
if loop:
    h, j = loop
    steps = []
    for i in range(h, j):
        ren = sorted((hi - 16, lo) for hi, lo in mapping[i].items())
        sv = sorted((p, (slot[hi] - 1) * 32) for p, hi in spills.get(i, []))
        rs_ = sorted((p, (slot[hi] - 1) * 32) for p, hi in spills_after.get(i, []))
        if ren or sv or rs_:
            steps.append(f"  ⟨{i - h}, {ren}, {sv}, {rs_}⟩")
    plan = f'''/- @generated by admin/avx-ifma/convert.py: the loop of `{name}` that spills. -/
import AvxIfma.PlanDefs

/-!
# The re-encoding's plan of `{name}`'s loop

Each step names an instruction of the loop's body by its index, the registers
ymm16 to ymm31 it renames (by their index from 16) onto ymm0 to ymm15, and the
registers it saves to the frame before the instruction, and restores after,
each with its slot's offset from the stack pointer. `AvxIfma.Progs` applies it.
-/

namespace AvxIfma

/-- The frame's size. -/
def planFrame : Nat := {FRAME}

/-- The register the frame is zeroed from after the loop. -/
def planWipe : Nat := {wipe_reg}

def plan : List Step := [
{("," + chr(10)).join(steps)}]

end AvxIfma
'''
    pathlib.Path(f"{REPO}/proofs/verified-garbage/AvxIfma/Plan.lean").write_text(plan)
print(name, "ok vex", nv, file=sys.stderr)
