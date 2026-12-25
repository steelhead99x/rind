import sys
p=2**255-19; L=2**252+27742317777372353535851937790883648493
d=-121665*pow(121666,-1,p)%p; i_=pow(2,(p-1)//4,p)
def add(P,Q):
    x1,y1=P;x2,y2=Q;t=d*x1*x2*y1*y2%p
    return ((x1*y2+x2*y1)*pow(1+t,-1,p)%p,(y1*y2+x1*x2)*pow(1-t,-1,p)%p)
By=4*pow(5,-1,p)%p; u=(By*By-1)%p; v=(d*By*By+1)%p; x2=u*pow(v,-1,p)%p
Bx=pow(x2,(p+3)//8,p)
if Bx*Bx%p!=x2: Bx=Bx*i_%p
if Bx&1: Bx=p-Bx
B=(Bx,By)
def dbl(P,n):
    for _ in range(n): P=add(P,P)
    return P
for w in (64,32):
    bits=[51]*5 if w==64 else [26,25]*5
    def limbs(x):
        o=[]
        for b in bits: o.append(x&((1<<b)-1)); x>>=b
        return o
    def f(l): return ', '.join(hex(a) for a in l)
    def aff(P): x,y=P; return limbs((y+x)%p)+limbs((y-x)%p)+limbs(2*d*x*y%p)
    ty=f'u{w}'; n=3*len(bits)
    out=['// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0','','//! PROTOTYPE tables.','','use super::Tight;','']
    for name,val in (('D',d),('D2',2*d%p),('SQRT_M1',i_)): out.append(f'pub(super) const {name}: Tight = Tight([{f(limbs(val))}]);')
    R=2**256
    for name,val in (('R2',R*R%L),('R_2_252',R*2**252%L)): out.append(f'pub(super) const {name}: [u64; 4] = [{f([(val>>(64*k))&(2**64-1) for k in range(4)])}];')
    def table(name,pts):
        out.append('#[rustfmt::skip]'); out.append(f'pub(super) static {name}: [{ty}; {len(pts)} * {n}] = [')
        for P in pts: out.append('    '+f(aff(P))+',')
        out.append('];')
    comb=[];P=B
    for _ in range(32):
        Q=P
        for j in range(8): comb.append(Q); Q=add(Q,P)
        P=dbl(P,8)
    table('COMB',comb)
    for name,P in (('BASE',B),('BASE128',dbl(B,128))):
        t=[];Q=P;T=add(P,P)
        for _ in range(64): t.append(Q);Q=add(Q,T)
        table(name,t)
    open(sys.argv[1]+f'/curve25519_fiat_tables_{w}.rs','w').write('\n'.join(out)+'\n')
