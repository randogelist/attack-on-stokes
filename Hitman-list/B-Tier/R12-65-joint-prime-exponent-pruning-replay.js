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
