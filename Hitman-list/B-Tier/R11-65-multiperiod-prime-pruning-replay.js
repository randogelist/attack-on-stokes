// Exact R11 restricted finite replay; not Lean proof.
'use strict';
// R10 exact new-gate layer and q-direction counts for N0*q^A, p<=10^7.
const P=10000000,N0=4324320,spf=new Uint32Array(P+1),pr=[];
for(let i=2;i<=P;i++){if(!spf[i]){spf[i]=i;pr.push(i);}for(let l of pr){if(l>spf[i]||l*i>P)break;spf[l*i]=l;}}
function gcd(a,b){while(b){let c=a%b;a=b;b=c}return a;}
function pow(a,n,p){let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2)}return r;}
let map=new Map();for(let p of pr){if(p<5)continue;let e=p-1,h=e,fac=[];while(h>1){let q=spf[h];fac.push(q);while(h%q===0)h/=q}for(let q of fac)while(e%q===0&&pow(2,e/q,p)===1&&pow(3,e/q,p)===1)e/=q;for(let q of fac){if(q<=13||e%q)continue;let a=0,d=e;while(d%q===0){a++;d/=q}let row=map.get(q)||[0,0,0,0,0,0];row[a-1]++;map.set(q,row)}}let retain=[],drop=0;for(let[q,row]of map){let a=row.findLastIndex(x=>x>0)+1,d=q**Math.max(2,a),n=row.reduce((z,c,i)=>z+(c?c*(d/q**(i+1)):0),0)+d/(q*q);if(n>=d)retain.push({q,row,n,d});else drop++;}retain.sort((a,b)=>a.q-b.q);console.log({primes:pr.length,distinct:map.size,drop,retainCount:retain.length,retainedMax:retain.at(-1)});
