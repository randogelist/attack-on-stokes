'use strict';
// FRONTIER10C E10. Independent exact coefficient and finite prime-gate samples.
// No other scripts, floating-point coefficients, external modules or infinite tails.
const assert=require('node:assert/strict');
const abs=x=>x<0n?-x:x;
function gcd(a,b){ a=abs(a);while(b!==0n)[a,b]=[b,a%b];return a; }
const lcm=(a,b)=>a/gcd(a,b)*b;
const max=(x,y)=>x>y?x:y;
const mod=(a,p)=>(a%p+p)%p;
function prime(p){
  if(p<2n)return false;
  for(let m=2n;m*m<=p;m++)if(p%m===0n)return false;
  return true;
}
function nextPrime(bound){
  let p=bound+1n;while(!prime(p))++p;return p;
}
function inv(a,p) {
  // For a nonzero residue in the prime field.
  let n=p-2n,t=1n;a=mod(a,p);assert(a!==0n);
  for(;n;n>>=1n,a=a*a%p) if(n&1n)t=t*a%p;
  return t;
}
function factorial(n){let a=1n;for(let i=2n;i<=n;++i)a*=i;return a;}
const key=(s,n)=>BigInt('0b1'+s.slice(0,n));

// Rational polynomial terms [numerator, denominator, sorted array of factors].
// Variable w*(J+1)+j is the j-th Euler derivative on path w.
function setup(paths,n,J,P){
  const indices=new Set(),m=paths.length*(J+1);
  let D=0n,c=1n;
  for(const [a,b,v] of P){
    assert(b>0n && a!==0n && gcd(a,b)===1n);
    assert(v.every((x,i)=>Number.isInteger(x)&&x>=0&&x<m&&(!i||v[i-1]<=x)));
    const label=v.join('/');assert(!indices.has(label));indices.add(label);
    c=lcm(c,b);D=max(D,BigInt(v.length));
  }
  assert(D>0n && n>=1);
  assert.equal(new Set(paths.map(s=>s.slice(0,n))).size,paths.length);
  const height=P.reduce((h,[a,b])=>max(h,abs(a)*(c/b)),0n);
  const markers=paths.map(s=>{
    assert(/^[01]+$/.test(s)&&s.length>=n+J&&key(s,n)>D);
    return Array.from({length:s.length},(_,j)=>factorial(key(s,j+1)));
  });
  const selected=markers.map(row=>row.slice(n-1,n+J));
  const top=selected.flat().reduce(max,0n);
  const bound=max(max(D*top,height),c);
  const guaranteed=nextPrime(bound);
  const unknown=paths.map(s=>factorial(2n*key(s,s.length))).reduce((a,b)=>a<b?a:b);
  assert(guaranteed<=unknown,'supply longer prefixes to cover the gate');
  // Compute cH in Z[Z] by direct enumeration of products of markers.
  const A=new Map();
  for(const [a,b,factors] of P){
    function visit(i,k,v){
      if(i===factors.length){A.set(k,(A.get(k)??0n)+v);return;}
      const path=Math.floor(factors[i]/(J+1)),j=factors[i]%(J+1);
      for(const d of markers[path])visit(i+1,k+d,v*d**BigInt(j));
    }
    visit(0,0n,a*(c/b));
  }
  // The actual scanner tests both numerator and denominator after reduction.
  function scan(p){
    assert(p<=unknown,'unseen continuation may affect a tested coefficient');
    if(!prime(p))return null;
    let first=null;
    for(const [k,v] of A){
      if(k<=0n||k>=p||v===0n)continue;
      const g=gcd(v,c),u=v/g,b=c/g;
      if(u%p!==0n&&b%p!==0n&&(first===null||k<first.k)) first={k,u,b};
    }
    return first;
  }
  // Independently reduce P modulo the guaranteed prime first, then expand
  // with only selected markers. E09 isolates these coefficients in H.
  const p=guaranteed;
  const B=new Map();
  for(const [a,b,v] of P){
    let Q=new Map([[0n,mod(a*inv(b,p),p)]]);
    for(const idx of v){
      const path=Math.floor(idx/(J+1)),j=BigInt(idx%(J+1)),R=new Map();
      for(const d of selected[path])for(const [e,z] of Q){
        R.set(e+d,mod((R.get(e+d)??0n)+z*d**j,p));
      }
      Q=R;
    }
    for(const [d,z] of Q)B.set(d,mod((B.get(d)??0n)+z,p));
  }
  let positive=0;
  const invC=inv(c,p);
  for(const [d,z] of B){
    assert(d<p);
    assert.equal(mod((A.get(d)??0n)*invC,p),z);
    if(d>0n&&z!==0n)++positive;
  }
  assert(positive>0 && scan(p)!==null);
  return {scan,A,D,c,height,top,bound,guaranteed,positive};
}

const R=setup(['10'],1,1,[[1n,1n,[0,1]],[-6n,1n,[0,0]]]);
assert.deepEqual([R.D,R.top,R.height,R.c,R.bound,R.guaranteed],[2n,720n,6n,1n,1440n,1447n]);
assert.deepEqual([R.A.get(12n),R.A.get(726n),R.A.get(1440n)],[0n,714n,714n]);
for(const p of [2n,3n,7n])assert.equal(R.scan(p),null);
for(const p of [727n,1447n,1451n])assert.deepEqual(R.scan(p),{k:726n,u:714n,b:1n});
console.log('E10 sample F Theta(F) - 6 F^2, prefix 10, D=2, J=1, n=1');
console.log('Lmax=720, c=1, height=6, bound=1440, next prime=1447');
console.log('p=2,3,7 rejected. p=727,1447,1451 accepted at degree 726 with coefficient 714.');
console.log('The sufficient bound need not be the first successful prime.');

// The rational normalization must account for cancellations before scanning.
const Q=setup(['10'],1,1,[[1n,5n,[0,1]],[-6n,5n,[0,0]],[1n,11n,[]]]);
assert.deepEqual([Q.c,Q.height,Q.guaranteed],[55n,66n,1447n]);
assert.deepEqual(Q.scan(1451n),{k:726n,u:714n,b:5n});
console.log('E10 sample (F Theta(F) - 6 F^2)/5 + 1/11, c=55, height=66');
console.log('p=1451 accepted at degree 726 with reduced coefficient 714/5.');
const den=setup(['000'],1,0,[[1n,727n,[0]]]);
const height=setup(['000'],1,0,[[727n,1n,[0]],[1n,1n,[]]]);
assert.equal(den.scan(727n),null);
assert.equal(height.scan(727n),null);
assert.equal(den.bound,727n);
assert.equal(height.bound,727n);
const reduced=setup(['000'],1,0,[[1n,727n,[]],[1n,1n,[0]]]);
assert.deepEqual(reduced.scan(727n),{k:2n,u:1n,b:1n});
assert.equal(reduced.scan(729n),null);
console.log('E10 sample controls at 727 rejected F/727 and 727F+1, accepted F+1/727. Composite 729 rejected.');

let cases=0,coefficients=0;
for(const [paths,n,J,Dmax] of [
  [['000','100'],1,1,1],[['100'],1,1,2],[['000','010'],2,0,3],
  [['000','100'],2,0,3],[['000'],2,1,3]
]) {
  const count=paths.length*(J+1);
  for(let D=1;D<=Dmax;++D)for(const d of [1n,5n,13n]) {
    const P=[[2n,3n,[]]];
    for(let i=0;i<count;++i) {
      P.push([i%2===0?1n:-2n,d,Array(D).fill(i)]);
      if(D>1)P.push([BigInt(i+1),1n,[i]]);
    }
    const test=setup(paths,n,J,P);
    ++cases;coefficients+=test.positive;
  }
}
console.log('E10 additional rational polynomial samples |',cases,'| nonzero positive-degree selected residues |',coefficients);
console.log('All finite checks passed. No infinite theorem or Lean verification is inferred.');
