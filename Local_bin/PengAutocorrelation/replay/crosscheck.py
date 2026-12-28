"""Cross-check using explicit logarithmic derivatives and a polynomial test.
Uses Arb at 160 bits, no series, no import of the first implementation.
"""
import json
import sys
from pathlib import Path
from fractions import Fraction as Q
from bisect import bisect
from flint import arb as A, ctx
ctx.prec = 160


def check(ok):
    if not ok:
        raise ArithmeticError("Unverified inequality or invalid parameter")


def exact(v):
    x = Q(v)
    return A(x.numerator) / x.denominator


infile = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("certificate.json")
d = json.loads(infile.read_text())
K = exact(d['bound'])
check(2 < K < exact('2.00355'))
log2 = A(2).log()
rootpi = A.pi().sqrt()
knots = [Q(1)]
for top, frequency in zip([2,4,9,27,55,108,180,640], [1200,400,200,100,50,25,5,1]):
    while knots[-1] < top:
        knots.append(knots[-1] + Q(1,frequency))
    check(knots[-1] == top)
H = [A(a)/10**12 for a in d['H']]
check(len(H)==len(knots) and min(d['H']) > 0)
slopes = [(y-x)/exact(b-a) for a,b,x,y in zip(knots,knots[1:],H,H[1:])]

# Compute lambda, M and B by their defining sums, including the square roots.
params = []
for r in d['rows']:
    p,R,alpha,s,z,u,v = map(exact,r)
    check(p>0 and s>0 and R>0 and z>0)
    m = 0
    while (m+1)**2 < alpha:
        m += 1
    check(m>0 and (m+1)**2 >= alpha)
    base = [(1-j*j/alpha)**2 for j in range(1,m+1)]
    weight = [x/sum(base) for x in base]
    moment = sum(w*j*j for j,w in enumerate(weight,1))
    coef = (exact('0.324761')*sum(w.sqrt()*w for w in weight)**2).root(3)
    check(R*A(2).sqrt()<640 and (640*R).log()> (log2+s*s)/2)
    check(3*A(640).log()>4*abs(v)*s*s)
    params.append((p,R,s,z,u,v,moment,coef))


def G(t,s):
    left,right = (t-log2/2)/s,(t+log2/2)/s
    avg = s*rootpi*(right.erf()-left.erf())/(2*log2)
    slope = ((-right*right).exp()-(-left*left).exp())/log2
    return avg,slope


def available(t,branch):
    w = t.log()
    value,deriv = A(2),A(0)
    for p,R,s,z,u,v,M,B in params:
        g,g1 = G((t/R).log(),s)
        dq = (u*w).exp() if branch else 0
        D = (1-branch*w/log2)*dq
        E = s*(2*A.pi()/3).sqrt()*(w*(v-3*w/(8*s*s))).exp()/log2
        value -= 2*p*((M-1)*g/t + B/3*(z**2*D + 2*E/z))
        D1 = u*D - branch*dq/log2
        E1 = E*(v-3*w/(4*s*s))
        deriv -= 2*p*((M-1)*(g1-g)/t + B/3*(z**2*D1+2*E1/z))
    return value,deriv


def line(t,ref):
    if ref>=640:
        return H[-1],A(0)
    i = bisect(knots,ref)-1
    return H[i+1]+(t-exact(knots[i+1]))*slopes[i], t*slopes[i]


def need(t):
    x = 1/t
    b = 2/(K*(1+x).sqrt())
    g = b*(1+x+x*x)
    g1 = g*x/(2*(1+x))-b*x*(1+2*x)
    f = (t*t+t).sqrt()
    f1 = (2*t+1)/(2*(t+1))
    delta = (1+x).log()
    for p,R,s,z,u,v,M,B in params:
        avg,slope = G((f/R).log(),s)
        fct = p*M*(-delta**2/(4*s*s)).exp()/f
        g -= fct*avg
        g1 -= fct*(slope*f1 + avg*(delta/(2*s*s*(t+1))-f1))
    return g,g1

def polys(t,ref):
    # All derivatives returned by this function are wrt log(t).
    branch = int(ref<2)
    a,da = available(t,branch)
    g,dg = line(t,ref)
    b,db = available(t+1,0)
    h,dh = line(t+1,ref+1)
    c,dc = available(1/t,-branch)
    e,de = available(1+1/t,1)
    k,dk = line(1+1/t,1+1/ref)
    val,dval = need(t)
    X,Y = g*(b-h), c*(e-k)/t**3
    dX = dg*(b-h)+g*(db-dh)*t/(t+1)
    dY = (-dc*(e-k)-c*(de-dk)/(t+1))/t**3-3*Y
    R = val**2-X-Y
    dR = 2*val*dval-dX-dY
    return ((a-g,da-dg),(b-h,(db-dh)*t/(t+1)),(c,-dc),(e-k,-(de-dk)/(t+1)),
            (-R,-dR),(4*X*Y-R**2,4*(dX*Y+X*dY)-2*R*dR))


def audit(lo,hi,depth=0):
    middle = (lo+hi)/2
    arg = exact(lo).union(exact(hi))
    deriv = polys(arg,middle)
    vals = polys(exact(middle),middle)
    dist = exact((hi-lo)/(2*lo))
    yes = [x>0 or y>dist*abs(x1) for (x,x1),(y,_) in zip(deriv,vals)]
    if all(yes[:4]) and any(yes[4:]):
        return 1
    if depth>=24:
        raise ArithmeticError(f'unresolved interval {lo}, {hi}')
    return audit(lo,middle,depth+1)+audit(middle,hi,depth+1)


check(available(A(640),0)[0]>2*H[-1] and available(A(1)/640,0)[0]>0)
q=A(1)/640
check(H[-1]*K*(1+q).sqrt()>2*(1+q+q**2))
parts = set(knots)
for x in knots[1:]:
    for y in [x-1, 1/(x-1)]:
        if 1<y<640:
            parts.add(y)
parts = sorted(parts)
count = sum(audit(u,v) for u,v in zip(parts,parts[1:]))
print('PASS: logarithmic derivatives and squared comparison', Q(d['bound']))
print(len(params),'rows,',len(knots),'knots,',len(parts)-1,'pieces,',count,'verified intervals')
