'use strict';
// Finite regression for gate_jet_iff. The tested implementation reads actual
// coefficients, while the comparison function reads the first bit alone.
const assert=require('node:assert/strict');
const limit=727;
const primes=Array(limit+1).fill(true);
primes[0]=primes[1]=false;
for(let p=2;p*p<=limit;p++)if(primes[p])
  for(let m=p*p;m<=limit;m+=p)primes[m]=false;
function first(bit,p){
  if(p<2)return false;
  for(let d=2;d*d<=p;d++)if(p%d===0)return false;
  return p>(bit?6:2);
}
function marks(word){
  const res=[];let k=1;
  for(const b of word){
    k=2*k+Number(b);
    let L=1;
    for(let i=2;i<=k;i++){
      L*=i;
      if(L>=limit)return res;
    }
    res.push(L);
  }
  throw Error('More bits needed');
}
function gate(terms,p){
  if(!primes[p])return false;
  return terms.some(([m,u])=>m>0&&m<p&&u%BigInt(p)!==0n);
}
const orders=[...Array.from({length:33},(_,i)=>i),63,64,127,255,1024];
const common=primes.slice();
let checks=0, passing=0, seven=0;
for(let word=0;word<256;word++){
  const w=word.toString(2).padStart(8,'0'),ms=marks(w);
  for(const j of orders){
    const terms=ms.map(m=>[m,BigInt(m)**BigInt(j)]);
    for(let p=0;p<=limit;p++){
      const g=gate(terms,p);
      assert.equal(g,first(w[0]==='1',p));
      common[p]=common[p]&&g;
      checks++;
      if(g)passing++;
      if(g&&p===7)seven++;
    }
  }
}
assert.equal(common.indexOf(true),7);
for(let p=0;p<=limit;p++)assert.equal(common[p],primes[p]&&p>=7);
assert.equal(seven,256*orders.length);
// Multiplication by seven makes p=7 fail on a nonconstant expression.
for(const word of ['00000000','10000000']){
  const timesSeven=marks(word).map(m=>[m,7n]);
  assert.equal(gate(timesSeven,7),false);
  assert.equal(gate(timesSeven,11),true);
}
console.log('Single-jet comparison | inputs 0..727 | 256 eight-bit prefixes | '+orders.length+' Euler orders (0..32, 63, 64, 127, 255, 1024)');
console.log('Exact comparisons | '+checks+' | acceptances '+passing+' | mismatches 0');
console.log('At p=7 | '+seven+' accepted | least common prime among sampled cases '+common.indexOf(true));
console.log('Scope control | 7F rejected at p=7, accepted at p=11 for both first bits.');
console.log('Finite arithmetic only. No analytic limit or Lean result is inferred.');
