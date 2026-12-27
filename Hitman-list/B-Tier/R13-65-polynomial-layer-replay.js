// Exact R12 iterative fixed-point restricted finite replay; not Lean proof.
'use strict';
// R10 exact new-gate layer and q-direction counts for N0*q^A, p<=10^7.
const P=10000000,N0=4324320,spf=new Uint32Array(P+1),pr=[];
for(let i=2;i<=P;i++){if(!spf[i]){spf[i]=i;pr.push(i);}for(let l of pr){if(l>spf[i]||l*i>P)break;spf[l*i]=l;}}
function gcd(a,b){while(b){let c=a%b;a=b;b=c}return a;}
function pow(a,n,p){let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2)}return r;}

let orders=[];for(let p of pr){if(p<5)continue;let e=p-1,h=e,fac=[];while(h>1){let q=spf[h];fac.push(q);while(h%q===0)h/=q}for(let q of fac)while(e%q===0&&pow(2,e/q,p)===1&&pow(3,e/q,p)===1)e/=q;let factors=[];for(let q of fac){if(e%q)continue;let a=0,d=e;while(d%q===0){a++;d/=q}factors.push([q,a])}orders.push({p,e,factors})}
function base(q){let a=0,d=N0;while(d%q===0){a++;d/=q}return a}
let round=0;
while(true){let map=new Map;for(let {factors} of orders)for(let [q,a] of factors){let row=map.get(q)||[];while(row.length<a)row.push(0);row[a-1]++;map.set(q,row)}let cap=new Map,retain=[],wholeDrop=0,layerDrop=0;for(let [q,row] of map){let a=row.findLastIndex(x=>x>0)+1,b=base(q),c=b;for(let s=b+1;s<=a;s++)if(row[s-1]>=q)c=s;
if(!b){let d=q**Math.max(2,a),n=row.reduce((z,c,i)=>z+(c?c*(d/q**(i+1)):0),0)+d/(q*q);if(!Number.isSafeInteger(d)||!Number.isSafeInteger(n))throw Error('unsafe integer');if(n<d){c=0;wholeDrop++}}
cap.set(q,c);if(c<a)layerDrop++;if(c>0)retain.push([q,c])}
retain.sort((a,b)=>a[0]-b[0]);let next=orders.filter(o=>o.factors.every(([q,a])=>a<=cap.get(q)));console.log(JSON.stringify({round,orders:orders.length,next:next.length,distinct:map.size,wholeDrop,layerDrop,retained:retain.length,max:retain.at(-1),powers:retain.filter(x=>x[1]>1)}));if(next.length===orders.length){if(next.length!==161355||retain.length!==132||retain.at(-1)[0]!==751)throw Error('unexpected fixed point');console.log(JSON.stringify({retained:retain,missing:pr.filter(p=>p<=751&&!retain.some(([q])=>q===p))}));break}orders=next;round++}

let pass=0;while(true){let map=new Map;for(let {p,e,factors} of orders)for(let [q,a] of factors){if(a<=base(q))continue;let A=pow(2,e/q,p),B=pow(3,e/q,p),dir;
if(B===1)dir=q;else{let t=1;dir=0;while(t!==A&&dir<q){t=t*B%p;dir++}if(t!==A||dir>=q)throw Error('dlog')}
let key=q+','+a,row=map.get(key)||new Int32Array(q+1);row[dir]++;map.set(key,row)}
let cap=new Map,excl=[];for(let [key,row] of map){let [q,a]=key.split(',').map(Number),N=row.reduce((a,b)=>a+b),m=Math.max(...row),missing=row.includes(0),free=a===1;let impossible=N<q;
if(q>=3&&m<q-(free?1:0)&&(N-m<q||missing&&N<3*(q+1)/2-1-(free?1:0)))impossible=true;
if(impossible)excl.push({q,a,N,m,missing});else cap.set(q,Math.max(cap.get(q)||base(q),a))}
let next=orders.filter(o=>o.factors.every(([q,a])=>a<=(cap.get(q)||base(q))));console.log(JSON.stringify({pass,orders:orders.length,next:next.length,excluded:excl}));if(next.length===orders.length){let final=new Map;for(let o of orders)for(let [q,a] of o.factors)final.set(q,Math.max(final.get(q)||0,a));let v=[...final].sort((a,b)=>a[0]-b[0]);if(next.length!==140334||v.at(-1)[0]!==577)throw Error('unexpected direction fixed point');console.log(JSON.stringify({final:v,missing:pr.filter(p=>p<=577&&!final.has(p))}));break}orders=next;pass++}

let checkMap=new Map;
for(let {factors} of orders)for(let [q,a] of factors){let row=checkMap.get(q)||[];while(row.length<a)row.push(0);row[a-1]++;checkMap.set(q,row)}
let drop=[];
for(let [q,row] of checkMap){let a=row.findLastIndex(x=>x>0)+1,b=base(q),c=b;for(let s=b+1;s<=a;s++)if(row[s-1]>=q)c=s;
 if(!b){let d=q**Math.max(2,a),n=row.reduce((z,x,i)=>z+(x?x*(d/q**(i+1)):0),0)+d/(q*q);if(!Number.isSafeInteger(d)||!Number.isSafeInteger(n))throw Error('unsafe integer');if(n<d)c=0}
 if(c<a)drop.push([q,a,c])}
if(drop.length||checkMap.size!==106)throw Error('not combined fixed point');
console.log(JSON.stringify({combinedFixedPoint:true,distinct:checkMap.size,gates:orders.length,drop}));

// R13 polynomial top homogeneous coefficient obstruction.
function poly(q,a,row,N){if(N>2*q-2-(a===1?1:0))return [-1,0];let coeff=[1];for(let j=0;j<=q;j++)for(let r=0;r<row[j];r++){let c=Array(coeff.length+1).fill(0);for(let i=0;i<coeff.length;i++){if(j===q)c[i+1]=(c[i+1]+coeff[i])%q;else{c[i]=(c[i]+coeff[i])%q;c[i+1]=(c[i+1]+j*coeff[i])%q}}coeff=c}for(let j=Math.max(0,N-q+1);j<=Math.min(q-1,N);j++)if(coeff[j])return [j,coeff[j]];return [-1,0]} for(let o of orders){let {p,e,factors}=o;o.dirs=factors.map(([q,a])=>{if(a<=base(q))return -1;let A=pow(2,e/q,p),B=pow(3,e/q,p),dir;if(B===1)dir=q;else{let t=1;dir=0;while(t!==A&&dir<q){t=t*B%p;dir++}if(t!==A||dir>=q)throw Error('dlog')}return dir})} for(let it=0;;it++){let counts=new Map,rows=new Map;for(let {factors,dirs}of orders)for(let i=0;i<factors.length;i++){let [q,a]=factors[i],c=counts.get(q)||[];while(c.length<a)c.push(0);c[a-1]++;counts.set(q,c);if(dirs[i]===-1)continue;let key=q+','+a,row=rows.get(key)||new Int32Array(q+1);row[dirs[i]]++;rows.set(key,row)}let cap=new Map,excl=[],whole=[];for(let [q,c] of counts){let b=base(q),a=c.length,h=b;if(!b){let d=q**Math.max(2,a),n=c.reduce((z,x,i)=>z+(x?x*(d/q**(i+1)):0),0)+d/(q*q);if(!Number.isSafeInteger(d)||!Number.isSafeInteger(n))throw Error('unsafe integer');if(n<d){cap.set(q,0);whole.push(q);continue}}for(let s=b+1;s<=a;s++){let row=rows.get(q+','+s);if(!row)continue;let N=c[s-1],m=Math.max(...row),missing=row.includes(0),free=s===1;let impossible=N<q;if(q>=3&&m<q-(free?1:0)&&(N-m<q||missing&&N<3*(q+1)/2-1-(free?1:0)))impossible=true;let w=poly(q,s,row,N);if(impossible||w[0]>=0)excl.push({q,s,N,m,reason:impossible?'countdir':'poly',w});else h=s;}cap.set(q,h)}let next=orders.filter(o=>o.factors.every(([q,a])=>a<=cap.get(q)));let v=[...cap].filter(([,a])=>a>0).sort((a,b)=>a[0]-b[0]);console.log({it,orders:orders.length,next:next.length,retained:v.length,max:v.at(-1),excluded:excl,whole});if(next.length===orders.length){console.log({final:v});if(next.length!==129042||v.length!==94||v.at(-1)[0]!==491)throw Error("unexpected R13 fixed point");break}orders=next;}
