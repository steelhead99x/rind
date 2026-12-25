#!/usr/bin/env python3
"""analyze.py OUT [DROP...]: pools OUT/raw/run*.json into results.md and results.json. DROP is
"YYYY-MM-DD HH:MM:SS/YYYY-MM-DD HH:MM:SS", a window whose blocks are left out."""
import glob,json,os,statistics as st,sys
from math import comb
from rows import ROWS,PART
out=sys.argv[1]; drop=[w.split("/") for w in sys.argv[2:]]; D={}; busy=dropped=0
files=sorted(glob.glob(f"{out}/raw/run*.json"))
for f in files:
    for row,blocks in json.load(open(f))["rows"].items():
        for b in blocks:
            if not b["kept"]: busy+=1
            elif any(b["end"]>=x and b["start"]<=y for x,y in drop): dropped+=1
            else: D.setdefault(row,[]).extend(b["q"])
def ci(R):
    R=sorted(R); n=len(R); c=k=0
    while k<n//2 and c+comb(n,k)/2**n<=0.025: c+=comb(n,k)/2**n; k+=1
    k=max(k-1,0); return R[k],R[n-1-k]
def rel(q,a,b):
    R=[x[a]/x[b] for x in q]; lo,hi=ci(R); return [100*(v-1) for v in (st.median(R),lo,hi)]
def p(v): return f"{v[0]:+.2f}% ({v[1]:+.2f} to {v[2]:+.2f})"
js={}; HEAD=["`AES-NI vs VG` is the time with aws-lc's AES-NI CTR relative to VG's VAES CTR: positive means VG is faster.",
"Medians of paired ratios with 95% order-statistic intervals. `other layout` repeats the comparison with other",
"builds of the same routines (for 2 and 3 blocks, only the AES-NI side has a second build). `ns/call` is AES-NI",
"less VG for one call of that many blocks. `cost of 4` is what `VG_MIN_BLOCKS = 4` loses to the other routine.",""]
L=open(f"{out}/machine.txt").read().split("\nflags")[0].strip().split("\n"); L=["```",*L,"```",""]
P=open(f"{out}/paths.txt").read().split("\n") if os.path.exists(f"{out}/paths.txt") else ["NOT CHECKED"]; good=sum(l.endswith(" ok") for l in P)
L+=[f"Routines run: {good} of {len([l for l in P if l])} build and row pairs ran the routine they should (paths.txt)." if good else f"**Routines run: {P[0]}**",""]
if PART=="mlkem": L+=["**The AES half was not run, so this says nothing about `VG_MIN_BLOCKS`** (see `part` above).",""]
else: L+=HEAD
for m in dict.fromkeys(v[0] for v in ROWS.values() if v[1]):
    L+=[f"## {m}","","| Blocks | base | AES-NI vs VG | other layout | ns/call | cost of 4 | base copy vs base | pairs |","|--:|--:|--:|--:|--:|--:|--:|--:|"]
    for row,(mm,n,_) in ROWS.items():
        if mm!=m or row not in D: continue
        q=D[row]; med={s:st.median(x[s] for x in q) for s in q[0]}; calls=64 if "sealer" in m else 1
        # base runs VG from 4 blocks and AES-NI below; always runs VG from 2; never and never2 run AES-NI.
        one,two=(("never","base"),("never2","always")) if n>=4 else (("base","always"),("never","always"))
        a,b=rel(q,*one),rel(q,*two); ns=(med[one[0]]-med[one[1]])/calls
        cost=rel(q,"base","never" if n>=4 else "always"); c=rel(q,"base-copy","base")
        js[row]=dict(median_ns=med,ni_vs_vg=a,other_layout=b,ns_per_call=ns,cost_of_4=cost,base_copy=c,pairs=len(q))
        L.append(f"| {n} | {med['base']:.1f} ns | {p(a)} | {p(b)} | {ns:+.2f} | {f'{cost[0]:+.2f}%' if cost[1]>0 else 'none'} | {p(c)} | {len(q)} |")
    L.append("")
for row,(m,n,_) in ROWS.items():
    if n is None and row in D:
        q=D[row]; med={s:st.median(x[s] for x in q) for s in q[0]}; a,o,c,l,h=(rel(q,s,"base") for s in ("sym","own","base-copy","always","nohash"))
        js[row]=dict(median_ns=med,sym_vs_base=a,base_copy=c,relinked=l,own_vs_base=o,nohash_vs_base=h,pairs=len(q))
        L+=[f"## {m}","","| base | `sym` (no VG encapsulation) vs base | `own` (no VG at all) vs base | `nohash` (VG hashes the key again) vs base | base copy vs base | relinked (`always`) vs base | pairs |","|--:|--:|--:|--:|--:|--:|--:|",
            f"| {med['base']:.0f} ns | {p(a)} | {p(o)} | {p(h)} | {p(c)} | {p(l)} | {len(q)} |",""]
L.append(f"{len(files)} runs; {busy} busy blocks discarded; {dropped} dropped by time window.")
with open(f"{out}/results.md","w") as f: f.write("\n".join(L)+"\n")
with open(f"{out}/results.json","w") as f: json.dump(js,f,indent=1)
print("\n".join(L))
