'use strict';
// R10 exact new-gate layer and q-direction counts for N0*q^A, p<=10^7.
const P=10000000,N0=4324320,spf=new Uint32Array(P+1),pr=[];
for(let i=2;i<=P;i++){if(!spf[i]){spf[i]=i;pr.push(i);}for(let l of pr){if(l>spf[i]||l*i>P)break;spf[l*i]=l;}}
function gcd(a,b){while(b){let c=a%b;a=b;b=c}return a;}
function pow(a,n,p){let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2)}return r;}
let counts=new Map(),old=0,total=0;
const L=[23,29,31,37,41],dirs=Object.fromEntries(L.map(q=>[q,Array.from({length:q+1},()=>[0,0,0,0,0,0])]));
for(let p of pr){if(p<5)continue;let g=gcd(p-1,N0),a=pow(2,g,p),b=pow(3,g,p);if(a===1&&b===1){old++;continue;}let h=(p-1)/g;while(h>1){let q=spf[h],power=1,s=0,found=false;while(h%q===0){h/=q;power*=q;s++;if(!found&&q>13&&pow(a,power,p)===1&&pow(b,power,p)===1){let row=counts.get(q)||[0,0,0,0,0,0];row[s-1]++;counts.set(q,row);total++;found=true;
 if(s>=2&&L.includes(q)){let e=g*power;for(let l of [2,3,5,7,11,13])while(e%l===0&&pow(2,e/l,p)===1&&pow(3,e/l,p)===1)e/=l;let qa=pow(2,e/q,p),qb=pow(3,e/q,p),dir=q;if(qa!==1){dir=0;let z=1;while(z!==qb){dir++;z=z*qa%p;if(dir>=q)throw Error('slope')}}dirs[q][dir][s-1]++;}
}}}}
let higher=0,heavy=[];for(let [q,row] of counts){let H=row.slice(1).reduce((a,b)=>a+b,0);if(H)higher++;if(H>=q)heavy.push([q,row]);}
heavy.sort((a,b)=>a[0]-b[0]);if(old!==152||total!==261736||higher!==151||heavy.map(x=>x[0]).join()!=='17,19,23,29,31,37,41,43')throw Error('layer scan mismatch');
let bounds=[];for(let q of L){let w=counts.get(q);if(w.slice(4).some(Boolean))throw Error('unexpected high layer');let W=w[1]*q*q+w[2]*q+w[3],M=Math.max(...dirs[q].map(r=>r[1]*q*q+r[2]*q+r[3])),D=q*q*q,B=q===23?5:q===29?3:2;
if(q===23){const weights=dirs[q].map(r=>r[1]*q*q+r[2]*q+r[3]);const exp=[1610,1058,1081,552,1081,529,2141,1633,3703,0,3174,2645,1633,1587,529,0,552,1058,2714,23,1587,1058,1058,2691];if(weights.join()!==exp.join())throw Error('q23 directions');let dp=Array(11).fill(-Infinity);dp[0]=0;for(let w of weights){let nd=Array(11).fill(-Infinity);for(let i=0;i<=10;i++)for(let m=1;m<=5;m++){let j=i+m*(m-1)/2;if(j<=10)nd[j]=Math.max(nd[j],dp[i]+w*(m-1));}dp=nd;}if(W!==33697||Math.max(...dp)!==24037||W+Math.max(...dp)>=B*D)throw Error('q23 DP');console.log(JSON.stringify({q,weights,dp,W,D,B}));}
else if(M>(q===29?5:4)*q*q||W+B*(B-1)/2*M>=B*D)throw Error('weighted coverage fails');
bounds.push({q,W,M,D,B,row:w,dirRows:dirs[q]});}
const row43=counts.get(43);if(row43[1]*43+row43[2]>=43*43||row43.slice(3).some(Boolean))throw Error('q43');
console.log(JSON.stringify({primeCount:pr.length,old,total,higher,heavy,row43,bounds}));
