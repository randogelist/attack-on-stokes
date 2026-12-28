"""Replay the two-variable positive definite certificate with python-flint.
Usage: python -I replay192.py [certificate.json] [first-block] [last-block]
No optimizers or floating-point math are used by this proof checker.
"""
import json, sys, hashlib
from fractions import Fraction as Q
from bisect import bisect_right
from pathlib import Path
from functools import lru_cache
from flint import arb as A, fmpq, ctx
ctx.prec=192

def require(test, message):
    if not test: raise ArithmeticError(message)
def ball(t):
    x=Q(t)
    return A(fmpq(x.numerator,x.denominator))

def grid():
    g=[]
    for a,b,n in [(1,2,1200),(2,4,400),(4,9,200),(9,27,100),
                  (27,55,50),(55,108,25),(108,180,5),(180,5000,1)]:
        g.extend(Q(i,n) for i in range(a*n,b*n))
    return g+[Q(5000)]

def verify(path,first=0,last=None):
    raw=path.read_bytes()
    cert=json.loads(raw)
    K=Q(cert['bound'])
    require(2<K<Q('2.001423'),'factor')
    L2=ball((K/2)**2)
    rows=[tuple(map(ball,t)) for t in cert['rows']]
    require(len(rows)>0 and all(w>0 for w,a,b in rows),'weights')
    mass=sum(w for w,a,b in rows)
    Emax=ball('1.125').exp()
    X=grid()
    T=X[-1]
    nums=cert['H']
    require(len(nums)==len(X) and all(type(t) is int and 0<t<2*10**12 for t in nums),'bad h')
    require(nums[-1]==10**12,'tail value')
    H=[ball(Q(t,10**12)) for t in nums]
    def Nsq(r):
        q=1/r
        return (1+q+q*q)**2/(L2*(1+q))
    require(Nsq(ball(T))+4*mass*Emax/ball(T)<1,'infinite tail')
    def h(q):
        if q>=T:return A(1)
        j=bisect_right(X,q)-1
        return H[j]+(H[j+1]-H[j])*ball((q-X[j])/(X[j+1]-X[j]))
    @lru_cache(maxsize=256)
    def params(t):
        r=ball(t)
        return r,h(t),2-h(t+1),2-h(1+1/t),r*Nsq(r)
    # On a=b, after dividing the doubled budget by 2, the residual
    # coefficient of y_a^3 is 1-F(0,0)-N(1)^2/(8u).
    require(1-mass-Nsq(A(1))/(8*(2-h(Q(2))))>ball('0.406'), 'diagonal')
    print("verified diagonal reserve 0.406 and infinite ratio tail")
    Cx=sum(w*(abs(a)+a*a) for w,a,b in rows)
    Cy=sum(w*abs(b) for w,a,b in rows)
    Cyy=sum(w*b*b for w,a,b in rows)
    def chord(l,r):
        x,hx,ux,vx,Rx=params(l)
        y,hy,uy,vy,Ry=params(r)
        I=x.union(y)
        U=ux.union(uy)
        V=vx.union(vy)
        d=ball(r-l)
        require(U>0 and V>0,'nonpositive denominator')
        hp=(hy-hx)/d
        vp=(vy-vx)/ball(1/r-1/l)
        tau=2/I**2+4*abs(vp)/(I**3*V)
        R=I*Nsq(I)
        Rp=(1-2/I**2-(3*I+2)/(I**3*(I+1)**2))/L2
        bound=2*abs(hp)+4*Emax*Cx/I**2+(Rp**2/(2*R)+R*tau)/U
        return (d*d*bound/6).upper(),(d*d*2/(3*I**3)).upper()

    @lru_cache(maxsize=None)
    def ytable(t):
        y=ball(t)
        return (2*y).exp(),(y-2*y*y/9).exp(),[(b*y).sin_cos() for w,a,b in rows]
    @lru_cache(maxsize=None)
    def yerror(l,r):
        x=ball(l).union(ball(r))
        E=(x-2*x*x/9).exp()
        p=abs(1-4*x/9)
        return (E*((p*p+ball(Q(4,9)))*mass+2*p*Cy+Cyy)).upper(),(ball(r-l)**2*2/3).upper()
    @lru_cache(maxsize=32)
    def xtable(t):
        x=ball(t).log()
        out=[]
        for w,a,b in rows:
            sn,cs=(a*x).sin_cos()
            out.append((w*cs,w*sn))
        return out
    def endpoint(t,alpha,beta):
        r,H0,u,v,R=params(t)
        a=r*H0-R/u-alpha
        b=2/r-beta
        c=R*v/(r*u*u)
        d=v/(r*u)
        require(b>0 and c>0 and d>0,'nonpositive parameter')
        left,right=Q(-4),Q(6)
        el,fl,_=ytable(left)
        er,fr,_=ytable(right)
        if not (a+c/(el+d)-4*mass*fl>0 and a+b*er-4*mass*fr>0):
            return False
        tr=xtable(t)
        def value(y):
            e,f,tw=ytable(y)
            return a+b*e+c/(e+d)-4*f*sum(cc*cs-ss*sn for (cc,ss),(sn,cs) in zip(tr,tw))
        def rec(l,r,lval,rval,depth):
            nonlocal count
            el,fl,_=ytable(l)
            er,fr,_=ytable(r)
            emp,scale=yerror(l,r)
            err=scale*(b*er+c/(el+d)+emp)
            if lval>err and rval>err:
                count+=1
                return True
            if depth>20:return False
            mid=(l+r)/2
            val=value(mid)
            if not val>0:return False
            return rec(l,mid,lval,val,depth+1) and rec(mid,r,val,rval,depth+1)
        return rec(left,right,value(left),value(right),0)
    cuts=set(X)
    cuts.update(q-1 for q in X if q>=2)
    cuts.update(1/(q-1) for q in X if 1<q<=2 and 1/(q-1)<=T)
    C=sorted(cuts)
    count=0
    size=len(C)-1
    if last is None:last=size
    require(0<=first<last<=size,'block range')
    base=C[first:last+1]
    def larger(x,y):
        return x if x>y else y if y>x else x.union(y).upper()
    def refine(l,r,level):
        al,be=chord(l,r)
        if endpoint(l,al,be) and endpoint(r,al,be):return 1
        require(level<14,f'unresolved on {l}, {r}')
        m=(l+r)/2
        return refine(l,m,level+1)+refine(m,r,level+1)
    errors=[chord(l,r) for l,r in zip(base,base[1:])]
    errors=[(A(0),A(0))]+errors+[(A(0),A(0))]
    ok=[]
    for j,t in enumerate(base):
        al,be=(larger(x,y) for x,y in zip(errors[j],errors[j+1]))
        ok.append(endpoint(t,al,be))
        if j%1000==0:print('At',first+j,'of',size,'ratio',t,'cells',count,flush=True)
        if not ok[-1]:
            require(endpoint(t,A(0),A(0)),f'endpoint failed {t}')
    pieces=sum(1 if ok[j] and ok[j+1] else refine(l,r,0)
               for j,(l,r) in enumerate(zip(base,base[1:])))
    print('full proof' if (first,last)==(0,size) else 'PARTIAL CHECK',first,last,size)
    print('r intervals',pieces,'y intervals checked',count)
    print('PASS',K,hashlib.sha256(raw).hexdigest(),flush=True)
if __name__=='__main__':
    verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('certificate.json'),
           *map(int,sys.argv[2:]))
