'use strict';
// Exact E09 checks. Coefficients and univariate exponents are BigInts.
const assert=require('node:assert/strict');
const zero=n=>Array(n).fill(0);
function fact(n) { let r=1n;for(let i=2;i<=n;++i)r*=BigInt(i);return r; }
const key=(path,n)=>parseInt('1'+path.slice(0,n),2);
const L=(path,n)=>fact(key(path,n));
function inc(P,u,c) {
  const x=(P.get(u)||0n)+c;
  if(x===0n)P.delete(u); else P.set(u,x);
}
const encode=v=>v.join(',');
const decode=k=>k.split(',').map(Number);
const addU=(x,y)=>x+y;
const addM=(x,y)=>{const a=decode(x),b=decode(y);return encode(a.map((c,i)=>c+b[i]));};
function product(A,B,op) {
  const R=new Map();
  for(const [x,a] of A)for(const [y,b] of B)inc(R,op(x,y),a*b);
  return R;
}
function substitute(P,T,unit,op) {
  const R=new Map();
  for(const [code,c] of P) {
    let v=new Map([[unit,c]]);
    decode(code).forEach((a,i)=>{for(let k=0;k<a;k++)v=product(v,T[i],op);});
    for(const [u,z] of v)inc(R,u,z);
  }
  return R;
}
function vectors(n,D){
  const out=[];
  function rec(a,left){
    if(a.length===n){out.push(a);return;}
    for(let i=0;i<=left;i++)rec(a.concat(i),left-i);
  }
  rec([],D);return out;
}
const scalar=(A,f)=>new Map([...A].map(([x,c])=>[x,c*f]));
const minor=(A,i,j)=>A.filter((_,k)=>i!==k).map(r=>r.filter((_,k)=>j!==k));
function det(A){
  if(A.length===0)return 1n;
  return A[0].reduce((z,x,j)=>x===0n?z:z+(j%2?-1n:1n)*x*det(minor(A,0,j)),0n);
}
const adj=A=>A.map((row,i)=>row.map((_,j)=>((i+j)%2?-1n:1n)*det(minor(A,j,i))));
const lin=A=>A.map(row=>{
  const R=new Map();row.forEach((v,i)=>{if(v){const a=zero(A.length);a[i]=1;R.set(encode(a),v);}});return R;
});
function deriv(P,i) {
  const R=new Map();
  for(const [key,c] of P) {
    const v=decode(key);if(!v[i])continue;
    const a=BigInt(v[i]);v[i]--;inc(R,encode(v),c*a);
  }
  return R;
}
let count=0,samples=0,coeffs=0,blocks=0;
function check(paths,n,J,D,manual=false) {
  assert(n>=1 && paths.every(w=>key(w,n)>D));
  assert.equal(new Set(paths.map(w=>w.slice(0,n))).size,paths.length);
  const coords=[];
  for(const w of paths){
    assert(w.length>=n+J);
    for(let j=0;j<=J;j++)coords.push({w,j,m:L(w,n+j)});
  }
  const r=coords.length,box=vectors(r,D),unit=encode(zero(r));
  // Any next term is above D times the largest selected marker.
  const X=coords.map(({w,j})=>{
    const f=new Map();
    for(let i=1;i<=n+J;i++)inc(f,L(w,i),L(w,i)**BigInt(j));
    return f;
  });
  const V=coords.map(({w,j})=>coords.map(({w:u,m})=>w===u?m**BigInt(j):0n));
  const delta=det(V);assert.notEqual(delta,0n);
  const P=new Map();
  if(manual){
    assert(r===2&&D===2);
    P.set('1,1',1n);P.set('2,0',-6n);
  }else{
    box.forEach((v,i)=>inc(P,encode(v),BigInt((11*i+5*D+7*J)%17-8)));
  }
  // Direct convolution, including unselected small markers.
  const H=substitute(P,X,0n,addU);
  const seen=new Set(),Q=new Map();
  for(const v of box){
    const u=v.reduce((s,c,i)=>s+BigInt(c)*coords[i].m,0n);
    assert(!seen.has(u));seen.add(u);inc(Q,encode(v),H.get(u)||0n);samples++;
  }
  assert.deepEqual(Q,substitute(P,lin(V),unit,addM));
  // Recover delta^D times P using the exact integer adjugate.
  const scaled=new Map();
  for(const [u,c] of Q){
    const degree=decode(u).reduce((a,b)=>a+b,0);
    scaled.set(u,c*delta**BigInt(D-degree));
  }
  assert.deepEqual(substitute(scaled,lin(adj(V)),unit,addM),scalar(P,delta**BigInt(D)));
  // Check all offsets, including nonleading paths, by sparse equality.
  const partials=coords.map((_,i)=>substitute(deriv(P,i),X,0n,addU));
  for(const {m,w} of coords){
    const observed=new Map(), predicted=new Map();
    for(const [u,c] of H)if(u>=m&&u<2n*m)inc(observed,u-m,c);
    coords.forEach(({w:v,j},i)=>{
      if(v===w)for(const [u,c] of partials[i])if(u<m)inc(predicted,u,c*m**BigInt(j));
    });
    assert.deepEqual(observed,predicted);
    blocks++;coeffs+=observed.size;
  }
  if(manual){
    assert.equal(delta,714n);
    assert.deepEqual([12n,726n,1440n].map(u=>H.get(u)||0n),[0n,714n,714n]);
    console.log('E09 | cancellation example | h12=0, h726=714, h1440=714, det=714');
  }
  count++;
}
check(['10'],1,1,2,true);
for(const paths of [['0010'],['0000','1000'],['0011','0101'],['0000','0110','1100']]){
  for(let J=0;J<=2;J++)for(let D=1;D<=3;D++)check(paths,2,J,D);
}
// D=k violates the low-degree guard, and coincident prefixes defeat isolation.
assert.equal(4n*fact(3),fact(4));
assert.equal(L('001',2),L('000',2));
console.log('E09 | exact polynomial recoveries:',count,'| sampled coefficients:',samples);
console.log('E09 | entire sparse blocks:',blocks,'| nonzero offset coefficients:',coeffs);
console.log('E09 | both guard controls passed. All calculations were finite.');
