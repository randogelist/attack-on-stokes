'use strict';
// Exact exhaustive new-gate counts for N0*q at all p<=10^7; no q bound.
const P=10000000,N0=4324320,spf=new Uint32Array(P+1),pr=[];
for(let i=2;i<=P;i++){if(!spf[i]){spf[i]=i;pr.push(i);}for(let l of pr){if(l>spf[i]||l*i>P)break;spf[l*i]=l;}}
function gcd(a,b){while(b){let c=a%b;a=b;b=c}return a;}
function pow(a,n,p){let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2)}return r;}
let counts=new Map(),old=0,total=0;
for(let p of pr){if(p<5)continue;let g=gcd(p-1,N0),a=pow(2,g,p),b=pow(3,g,p);if(a===1&&b===1){old++;continue;}let h=(p-1)/g;while(h>1){let q=spf[h];if(q>13&&pow(a,q,p)===1&&pow(b,q,p)===1){counts.set(q,(counts.get(q)||0)+1);total++;}while(h%q===0)h/=q;}}
let maxq=Math.max(...counts.keys()),heavy=[...counts].filter(([q,c])=>c>=q).sort((a,b)=>a[0]-b[0]);
if(old!==152||counts.size!==98688||total!==260174||maxq!==4999523||JSON.stringify(heavy)!==JSON.stringify([[17,141],[19,120],[23,114],[29,105],[31,113],[37,105],[41,102],[43,104],[47,110],[53,94],[59,97],[61,97],[67,99],[71,100],[73,99],[79,96]]))throw Error('scan mismatch');
console.log(JSON.stringify({primeCount:pr.length,old,newQ:counts.size,total,maxq,heavy}));
