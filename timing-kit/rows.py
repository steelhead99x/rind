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
if PART!="aes": ROWS[F+"mlkem768_encaps_prehashed::rind"]=("mlkem768_encaps_prehashed",None,["base","base-copy","always","sym"])
SIDES=[s for s in ("base","always","never","never2","sym") if any(s in r[2] for r in ROWS.values())]
