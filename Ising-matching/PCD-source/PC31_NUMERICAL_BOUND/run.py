"""PC31 exact transfer-graph replay, NumPy implementation.
Based on the selected-geodesic method of Qiu, Jiang, Fang, Hao, Fan,
MIT-licensed source pin 2a77d1ccd86a2faf1407c8d85b8d45d8de52e659.
This independently generates a length/word-sorted graph rather than using
the authors' hash-table search; all final checks are integer inequalities.
"""
import numpy as np
from fractions import Fraction as Q
import time,sys,json
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
NUNIT=2**32
HUNIT=2**30
BATCH=65536
DIRS=np.array([[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]],dtype=np.int8)
ABSENT=np.uint32(2**32-1)
def steps_coords(words,n):
    if n==0:
        return np.empty((len(words),0),np.int8),np.zeros((len(words),1,3),np.int8)
    shifts=np.arange(3*(n-1),-1,-3,dtype=np.uint64)
    steps=((words[:,None]>>shifts)&7).astype(np.int8)
    xyz=np.empty((len(words),n+1,3),np.int8)
    xyz[:,0]=0
    xyz[:,1:]=np.cumsum(DIRS[steps],axis=1,dtype=np.int8)
    return steps,xyz
def chunks(a):
    for i in range(0,len(a),BATCH):
        yield i,a[i:i+BATCH]
def enumerate_words(m):
    H=2*((m+2)//2)
    levels=[np.array([1],dtype=np.uint64)]
    for n in range(m):
        out=[]
        for _,w in chunks(levels[-1]):
            st,xyz=steps_coords(w,n)
            used=st.max(axis=1)//2+1 if n else np.zeros(len(w),np.int8)
            for d in range(6):
                end=xyz[:,-1]+DIRS[d]
                dist=np.abs(xyz-end[:,None,:]).sum(axis=2,dtype=np.int8)
                ok=(dist.min(axis=1)>0)&(n+1+dist[:,0]<=H)
                ok &= ((d//2<used)|(d==2*used))
                out.append((w[ok]<<3)|np.uint64(d))
        nxt=np.concatenate(out);nxt.sort()
        if len(nxt)>1:assert np.all(nxt[1:]>nxt[:-1])
        levels.append(nxt)
        print('level',n+1,'states',len(nxt),flush=True)
    words=np.concatenate(levels)
    return levels,words
def canonical_suffix(st,first):
    b,n=st.shape; ar=np.arange(n,dtype=np.int8)[None,:]
    ax=st//2
    active=ar>=first[:,None]
    occ=np.stack([np.where((ax==i)&active,ar,127).min(axis=1) for i in range(3)],axis=1)
    rows=np.arange(b)
    rank=(occ[:,:,None]>occ[:,None,:]).sum(axis=2,dtype=np.int8)
    sign=st[rows[:,None],np.minimum(occ,n-1)]&1
    can=2*rank[rows[:,None],ax]+((st&1)^sign[rows[:,None],ax])
    # Leading sentinel at the length of the suffix, then 3-bit digits.
    shifts=np.arange(3*(n-1),-1,-3,dtype=np.uint64)
    body=np.sum(np.where(active,can,0).astype(np.uint64)<<shifts,axis=1,dtype=np.uint64)
    return (np.uint64(1)<<(3*(n-first)).astype(np.uint64))|body
def build(m):
    H=2*((m+2)//2)
    levels,words=enumerate_words(m)
    print('total',len(words),flush=True)
    rows=np.full((len(words),6),ABSENT,dtype=np.uint32)
    pos=0
    for n,lev in enumerate(levels):
        inds=np.arange(n,dtype=np.int8)
        span=n+1-inds
        shorter=np.where(span==3,2,1).astype(np.int8)
        longer=np.where(span+2>m+1,2,1).astype(np.int8)
        for start,w in chunks(lev):
            st,xyz=steps_coords(w,n)
            for d in range(6):
                end=xyz[:,-1]+DIRS[d]
                dif=end[:,None,:]-xyz
                dist=np.abs(dif).sum(axis=2,dtype=np.int8)
                valid=dist.min(axis=1)>0
                ix=np.flatnonzero(valid)
                if not len(ix):continue
                dst=dist[ix];s=st[ix];dif=dif[ix]
                stnew=np.concatenate((s,np.full((len(ix),1),d,np.int8)),axis=1)
                if n:
                    chord=(dst[:,:n]==1)
                    k=chord.sum(axis=1,dtype=np.int8)
                    # Chord direction from old endpoint to new endpoint.
                    e=2*np.abs(dif[:,:n]).argmax(axis=2).astype(np.int8)+(dif[:,:n].min(axis=2)<0)
                    turn=(s[:,-1]//2!=d//2).astype(np.int8)
                    turns=stnew[:,:-1]//2!=stnew[:,1:]//2
                    marks=(chord*shorter[None,:]*(turns&(stnew[:,1:]==e))).sum(axis=1,dtype=np.int8)
                    prev=np.ones_like(chord)
                    if n>=3:prev[:,2:]=turns[:,:n-2]&((s[:,:n-2]^1)==e[:,2:])
                    marks+=(chord*longer[None,:]*prev).sum(axis=1,dtype=np.int8)
                    marks+=(chord*shorter[None,:]*(turn[:,None]!=0)*(s[:,-1,None]==e)).sum(axis=1,dtype=np.int8)
                    marks+=np.max(chord*longer[None,:],axis=1)
                    assert np.all((k<=5)&(marks<=8*k))
                    label=(8*k.astype(np.int16)*(k.astype(np.int16)-1)+2*k+2*marks+turn).astype(np.uint32)
                else:label=np.zeros(len(ix),np.uint32)
                earliest=max(0,n+1-m)
                # The sum of elapsed length and distance is nonincreasing
                # as the earlier endpoint advances. The last stored vertex
                # always satisfies the test.
                bad=(n+1-np.arange(earliest,n+1)[None,:]+dst[:,earliest:]>H)
                first=(earliest+bad.sum(axis=1)).astype(np.int8)
                child=canonical_suffix(stnew,first)
                ids=np.searchsorted(words,child)
                assert np.all(ids<len(words)) and np.all(words[ids]==child)
                assert np.all(label<252) and len(words)<2**24-1
                rows[pos+start+ix,d]=(ids.astype(np.uint32)<<8)|label
        pos+=len(lev)
        print('row level',n,'done',pos,flush=True)
    return rows
def upper_weights(p):
    f=1-p*p/2;q=1-p
    w=[]
    for k in range(6):
        for s in range(8*k+1):
            for t in (0,1):
                square=(NUNIT*p*(q/f**4)**k)**2*f**(2*t+8*k-s)
                # Integer bisection; exact cross multiplication.
                lo,hi=0,NUNIT
                assert hi*hi*square.denominator>=square.numerator
                while lo<hi:
                    mid=(lo+hi)//2
                    if mid*mid*square.denominator>=square.numerator:hi=mid
                    else:lo=mid+1
                assert (lo-1)**2<square<=lo**2
                w.append(lo)
    assert len(w)==252
    return np.array(w+[0]*4,dtype=np.uint32)
def image(dest,weights,h,out):
    for i in range(0,len(h),BATCH*4):
        j=min(i+BATCH*4,len(h))
        products=np.multiply(h[dest[i:j]],weights[i:j],dtype=np.uint64)
        out[i:j]=products.sum(axis=1,dtype=np.uint64)
def verify(m,p):
    rows=build(m)
    transitions=int(np.count_nonzero(rows!=ABSENT))
    print('memory',m,'states',len(rows),'transitions',transitions,flush=True)
    if m==14:assert len(rows)==8428182 and transitions==37135157
    elif m==10:assert len(rows)==30499 and transitions==135750
    dest=rows>>8;dest[rows==ABSENT]=0
    # Independent known self-avoiding walk counts through memory+1.
    known=[1,6,30,150,726,3534,16926,81390,387966,1853886,
           8809878,41934150,198842742,943974510,4468911678,21175146054]
    valid=rows!=ABSENT
    count=np.ones(len(dest),np.uint64);next_count=np.empty_like(count)
    for n in range(1,m+2):
        image(dest,valid,count,next_count)
        count,next_count=next_count,count
        assert int(count[0])==known[n]
    print('walk_count',m+1,int(count[0]),flush=True)
    del valid,count,next_count
    lab=rows&255
    weights=upper_weights(p)[lab];del lab,rows
    assert np.max(weights)<=NUNIT//2
    # Positive vector selection: conservative integer scaling instead of
    # 128-bit multiplication. Not a trusted numerical estimate.
    h=np.full(len(dest),HUNIT,np.uint32);out=np.empty(len(h),np.uint64)
    for it in range(72):
        image(dest,weights,h,out)
        largest=int(out.max());assert largest
        divisor=(largest+HUNIT-1)//HUNIT
        h=(out//divisor+1).astype(np.uint32)
        assert np.all(h>0) and np.all(h<=HUNIT+1)
        if it%12==11:print('iteration',it+1,flush=True)
    image(dest,weights,h,out)
    # Exact upper dyadic alpha: max ceil((D h)_i / h_i)/2^32.
    # Row products and sums fit uint64: 6*2^31*(2^30+1)<2^64.
    # The addition h_i-1 also fits in uint64.
    t=int(np.max((out+h-1)//h))
    assert 0<t<NUNIT
    assert np.all(out<=np.uint64(t)*h.astype(np.uint64))
    print('dyadic alpha',t,'/',NUNIT,'failed rows',np.count_nonzero(out>=NUNIT*h.astype(np.uint64)),flush=True)
    L=p/Q(t,NUNIT)
    assert p<L<Q(1,4)
    print('bound',L,float(L),flush=True)
    return L
def enclosure():
    # The upper endpoint is from the proved cubic-to-triangular comparison.
    # x^3-3x+1 decreases on (0,1); its unique root is 2 sin(pi/18).
    upper=Q(3473,10000)
    assert 0<upper<1 and upper**3-3*upper+1<0
    lower=verify(14,Q(22256,100000))
    return lower,upper

if __name__=="__main__":
    start=time.monotonic()
    lo,hi=enclosure()
    print("elapsed_seconds",time.monotonic()-start,flush=True)
    print(json.dumps({"interval":[str(lo),str(hi)]}),flush=True)

# Original donor license notice retained:
# MIT License
# 
# Copyright (c) 2026 Zhongpu Qiu, Yuan Jiang, Sheng Fang, Hongxia Hao, Jingfang Fan
# 
# Permission is hereby granted, free of charge, to any person obtaining a copy
# of this software and associated documentation files (the "Software"), to deal
# in the Software without restriction, including without limitation the rights
# to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
# copies of the Software, and to permit persons to whom the Software is
# furnished to do so, subject to the following conditions:
# 
# The above copyright notice and this permission notice shall be included in all
# copies or substantial portions of the Software.
# 
# THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
# IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
# FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
# AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
# LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
# OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
# SOFTWARE.
# 
