"use strict";
// Independent direct proof for q >= 2, n > q, x = q*n*(n+q)+1 < 10^6.
// Integer arithmetic only. Array indices and all sieve/cutoff operations are < 2^53.
const X = 1000000, cap = 2*X, scale = 1n << 36n;
const composite = new Uint8Array(cap);
for(let p=2;p*p<cap;p++)if(!composite[p])
    for(let i=p*p;i<cap;i+=p)composite[i]=1;
// For 0 <= a/b <= 1/3, return a lower bound for scale*2*atanh(a/b).
// Truncating 10 terms costs <= 2*scale/(21*3^21*(1-1/9)) < 1.
// With 10 integer divisions the total error is less than 11.
function series(a,b) {
    let u=a, v=b, s=0n;
    for(let r=1n;r<21n;r+=2n){
        s+=2n*scale*u/(v*r);
        u*=a*a; v*=b*b;
    }
    return s;
}
const log2=series(1n,3n), logs=[];
function logInterval(p){
    if (!logs[p]) {
        let d=1,k=0;
        while(2*d<=p) {d*=2; k++;}
        const lo=BigInt(k)*log2 + series(BigInt(p-d), BigInt(p+d));
        logs[p]=[lo,lo+11n*BigInt(k+1)];
    }
    return logs[p];
}
let count=0, matched=0, maxN=0, maxQ=0, minGap=null, witness=null;
for(let q=2;2*q*q*q<X;q++){
    let events=[];
    for(let n=q+1;q*n*(n+q)+1<X;n++){
        const a=n*(n+q), b=2*n*n;
        events.push([a,n,1],[b,n,0]);
    }
    events.sort((a,b)=>a[0]-b[0]);
    let j=1, L=0n, H=0n, JL=0n, JH=0n, saved=[];
    for(const [t,n,isA] of events) {
        while(j<t) {
            let p=q*j+1;
            if(p>=cap)throw Error('sieve too short');
            if(!composite[p]) {
                let [l,h]=logInterval(p);
                L+=l; H+=h; JL+=BigInt(j)*l; JH+=BigInt(j)*h;
            }
            j++;
        }
        if(isA) saved[n]=4n*(BigInt(t)*L-JL);
        else {
            const gap=saved[n]-(BigInt(t)*H-JH);
            if(gap<=0n)throw Error('unresolved q='+q+' n='+n);
            if(minGap===null||gap<minGap){minGap=gap;witness=[q,n];}
            count++; if((n+q)%2===0)matched++;
            maxN=Math.max(n,maxN); maxQ=Math.max(q,maxQ);
        }
    }
}
console.log({count,matched,maxQ,maxN,minGap,scale,witness});
