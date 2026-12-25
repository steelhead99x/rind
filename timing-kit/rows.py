"""The rows and the builds each is timed in. PART (all, aes or mlkem) picks the half."""
import os
F="rind-bench/benches/ctr_threshold.rs::"
B=[*range(2,33),39,47,63]
CTR=["base","base-copy","always","never","never2"]
PART=os.environ["PART"]
ROWS={}
if PART!="mlkem":
    for m,ns in (("aes128_ctr",B),("aes192_ctr",[2,4,6,8,12,16]),("aes256_ctr",B),("aes128_gcm_sealer",B),("aes256_gcm_sealer",B)):
        for n in ns: ROWS[f"{F}{m}::rind[{n:02}]"]=(m,n,CTR)
# The ML-KEM row at each width VG has: the suffix of the routine it runs, and the CPU features denied to reach it.
OFF512=["avx512f","avx512bw","avx512vl"]
WIDTHS={"avx2":("_avx2",OFF512),"avx":("_avx",[*OFF512,"avx2"]),
        "base":("",[*OFF512,"avx2","avx"])}
if {"avx512f","avx512bw","avx512vl"}<=set(next(l for l in open("/proc/cpuinfo") if l.startswith("flags")).split()): WIDTHS["avx512"]=("_avx512",[])
if PART!="aes":
    for w in WIDTHS: ROWS[f"{F}mlkem768_encaps_prehashed::rind#{w}"]=(f"mlkem768_encaps_prehashed {w}",None,["base","base-copy","always","nohash","sym","own"])
def env_of(row):
    """The bench name and the environment a row's process runs with."""
    name,_,w=row.partition("#")
    return dict(os.environ,SWOLE_PROTOCOL="2",SWOLE_TIME="1",SWOLE_BENCH=name,**{f"RIND_CPU_DISABLE_{f}":"1" for f in (WIDTHS[w][1] if w else [])})
SIDES=[s for s in ("base","always","never","never2","nohash","sym","own") if any(s in r[2] for r in ROWS.values())]
