#!/usr/bin/env python3
"""check_paths.py OUT: counts, by gdb breakpoints, how often one iteration of each row calls VG's VAES CTR,
aws-lc's AES-NI CTR, and VG's prehashed encapsulation in each build, and fails if a build runs the wrong one."""
import os,re,subprocess,sys,tempfile
from rows import ROWS,SIDES,WIDTHS,env_of
out=sys.argv[1]; VG,NI,KEM="vg_aes_ctr_vaes","aes_hw_ctr32_encrypt_blocks","vg_mlkem768_encaps"
MIN=dict(base=4,always=2,never=10**9,never2=10**9)
def symbols(exe):
    d=[]
    for l in subprocess.run(["nm","-C",exe],capture_output=True,text=True,check=True).stdout.splitlines():
        p=l.split(" ",2)
        if len(p)==3 and p[1] in "tT" and p[2].startswith("rind::"):
            n=[x for x in p[2].split("::") if not re.fullmatch(r"h[0-9a-f]{16}",x)][-1]
            if n in(VG,NI) or re.fullmatch(KEM+r"(_h)?(_avx|_avx2|_avx512)?",n): d.append((n,int(p[0],16)))
    return d
def hits(exe,row,n,syms):
    with tempfile.NamedTemporaryFile("w",suffix=".gdb") as g,tempfile.NamedTemporaryFile("w") as i:
        i.write(f"{n}\n"); i.flush()
        g.write(f"set pagination off\nset confirm off\nset debuginfod enabled off\nstarti < {i.name} > /dev/null\n")
        for k,(_,a) in enumerate(syms,1): g.write(f"break *{0x555555554000+a:#x}\nignore {k} 100000000\n")
        g.write("continue\ninfo breakpoints\n"); g.flush()
        env=env_of(row)
        p=subprocess.run(["gdb","-nx","-batch","-x",g.name,exe],env=env,capture_output=True,text=True,timeout=300)
    assert "exited normally" in p.stdout,(row,p.stdout[-800:],p.stderr[-800:])
    c={k:0 for k in (VG,NI,*(KEM+a+b for a in ("","_h") for b in ("","_avx","_avx2","_avx512")))}; cur=0
    for l in p.stdout.splitlines():
        if m:=re.match(r"(\d+)\s+breakpoint",l): cur=int(m[1])
        if m:=re.search(r"already hit (\d+) time",l): c[syms[cur-1][0]]+=int(m[1])
    return c
wrong=0
with open(f"{out}/paths.txt","w") as f:
    for side in SIDES:
        exe=f"{out}/build/tmp/{side}-nodebug"; subprocess.run(["objcopy","--strip-debug",f"{out}/bin/{side}",exe],check=True); syms=symbols(exe)
        for row,(m,n,sides) in ROWS.items():
            if side not in sides: continue
            x,y=hits(exe,row,4,syms),hits(exe,row,24,syms); h={k:(y[k]-x[k])/20 for k in y}
            if n is None: ok={k:v for k,v in h.items() if v}==({} if side in("sym","own") else {KEM+("" if side=="nohash" else "_h")+WIDTHS[row.partition("#")[2]][0]:1})
            else:
                calls=64 if "sealer" in m else 1; tag=int(calls==64)      # the sealer's tag takes one more single block
                ok=(h[VG],h[NI])==((calls,tag) if n>=MIN[side] else (0,calls+tag))
            wrong+=not ok; print(side,row.split("::",1)[1],{k:v for k,v in h.items() if v},"ok" if ok else "WRONG",file=f)
print(f"paths: {wrong} rows ran the wrong routine (paths.txt)"); sys.exit(wrong>0)
