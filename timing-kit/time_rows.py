#!/usr/bin/env python3
"""time_rows.py OUT RUN.json CPU: one pinned run. Each row's builds are timed in shuffled order, REPS times; a
block (one row's reps) during which the SMT sibling or the rest of the machine was busy is repeated.

Each rep runs fresh in-memory copies of the builds: which physical pages hold a binary can move a row by several
percent for as long as they hold it, and one copy per build would pass that off as a difference between builds."""
import os,sys,subprocess,statistics as st,time,json,random
from rows import ROWS
out,dst,cpu=sys.argv[1],sys.argv[2],int(sys.argv[3])
REPS,N,TARGET,TRIES=(10 if len(ROWS)>1 else 40),12,4e6,8        # 12 samples of ~4 ms a process, the first 2 dropped
SIB_MAX,ALL_MAX=float(os.environ.get("MAX_SIBLING",25)),float(os.environ.get("MAX_BUSY",30))
sib=set()
for p in open(f"/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list").read().split(","):
    a,_,b=p.strip().partition("-"); sib|=set(range(int(a),int(b or a)+1))
sib-={cpu}
def stat():
    d={}
    for l in open("/proc/stat"):
        if l.startswith("cpu") and l[3].isdigit():
            f=l.split(); v=list(map(int,f[1:9])); d[int(f[0][3:])]=(sum(v),v[3]+v[4])
    return d
def busy(a,z,cs):
    cs=[c for c in cs if c in a and c in z]; t=sum(z[c][0]-a[c][0] for c in cs)
    return 100*(1-sum(z[c][1]-a[c][1] for c in cs)/t) if t else 0.0
DATA={}
def fresh(side):
    if side not in DATA:
        with open(f"{out}/bin/{side}","rb") as f: DATA[side]=f.read()
    fd=os.memfd_create(side,0); v=memoryview(DATA[side])
    while v: v=v[os.write(fd,v):]
    ro=os.open(f"/proc/self/fd/{fd}",os.O_RDONLY); os.close(fd); return ro   # a file open for writing can't be run
def run(fd,row,it,n=N):
    env=dict(os.environ,SWOLE_PROTOCOL="2",SWOLE_TIME="1",SWOLE_BENCH=row)
    p=subprocess.run([f"/proc/self/fd/{fd}"],pass_fds=[fd],input=f"{it}\n"*n,env=env,text=True,capture_output=True,timeout=120)
    s=[float(l.split()[2])/it for l in p.stdout.splitlines() if l.startswith("swole sample ")]
    assert p.returncode==0 and len(s)==n,(row,p.returncode,p.stdout[:300],p.stderr[:300])
    return st.median(s[2:])
os.sched_setaffinity(0,{cpu}); assert os.sched_getaffinity(0)=={cpu}; res=dict(cpu=cpu,rows={}); t0=time.time(); bad=0
rows=list(ROWS); first=fresh("base"); old={}; random.shuffle(rows)
for row in rows:
    sides=ROWS[row][2]; it=max(20,int(TARGET/run(first,row,200,4))); blocks=[]
    for _ in range(TRIES):
        a,start,q=stat(),time.strftime("%F %T"),[]
        for _ in range(REPS):
            new={s:fresh(s) for s in sides}       # before the old copies' pages are freed for reuse
            for fd in old.values(): os.close(fd)
            old=new; o=sides[:]; random.shuffle(o); q.append({s:run(new[s],row,it) for s in o})
        z=stat(); b=dict(start=start,end=time.strftime("%F %T"),sib=busy(a,z,sib),others=busy(a,z,set(z)-sib-{cpu}),q=q)
        b["kept"]=b["sib"]<=SIB_MAX and b["others"]<=ALL_MAX; blocks.append(b)
        if b["kept"]: break
        bad+=1
    res["rows"][row]=blocks
    with open(dst,"w") as f: json.dump(res,f)
nk=[r.split("::",1)[1] for r,v in res["rows"].items() if not v[-1]["kept"]]
print(f"{os.path.basename(dst)}: {time.time()-t0:.0f} s, {bad} busy blocks repeated, rows never quiet: {nk}",flush=True)
