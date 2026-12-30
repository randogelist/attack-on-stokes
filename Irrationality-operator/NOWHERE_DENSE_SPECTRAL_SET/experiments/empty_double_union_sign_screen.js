// Exact candidate union and Fourier-sign consistency screen.
const A=[0,1,305,304,895,894,1814,1815,1753,1752,1199,1198,67,66,366,367,732,733,1464,1465,901,900,738,739], L=[0,1,2,5,8,17,33,65,129,256,512,1022,1112,1176,1224,1233,1241,1240,1243,1244,1272,1497,1753,1831];
const N=2048,par=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return(0x6996>>>(x&15))&1};
function fw(C){let a=new Int32Array(N);for(let x of C)a[x]++;for(let k=1;k<N;k*=2)for(let i=0;i<N;i+=2*k)for(let j=i;j<i+k;j++){let x=a[j],y=a[j+k];a[j]=x+y;a[j+k]=x-y}return a}
const WA=fw(A),outside=Array.from({length:N},(_,x)=>x).filter(v=>!L.includes(v));
let buckets=new Map();
for(let x of outside.concat(L))if(!A.includes(x)){
 let mask=0;A.forEach((a,i)=>{if(WA.length&&L.reduce((s,l)=>s+(par(l&(x^a))?-1:1),0)!==0)mask|=1<<i});
 if(mask.toString(2).replace(/0/g,'').length===6){if(!buckets.has(mask))buckets.set(mask,[]);buckets.get(mask).push(x)}
}
let candidates=[A,...[...buckets].map(([m,x])=>A.filter((a,i)=>!(m&(1<<i))).concat(x))];
let absMatch=0,solved=0,tested=0,hist={};
for(let B of candidates){
 let WB=fw(B),forbid=new Uint8Array(N);
 for(let a of A)for(let b of B)forbid[a^b]=1;
 let byT=Array.from({length:N},()=>[]);
 for(let v of outside){
  let okay=true;for(let u of L)if(Math.abs(WA[v^u])!==Math.abs(WB[v^u])){okay=false;break}
  if(!okay)continue;absMatch++;
  let basis=new Int32Array(11);
  for(let u of L){let d=v^u;if(!WA[d])continue;
   let z=d|((WA[d]===WB[d]?1:0)<<11);
   for(let j=10;j>=0;j--)if(z&(1<<j)){if(basis[j])z^=basis[j];else{basis[j]=z;z=0;break;}}
   if(z===2048){okay=false;break}
  }
  if(!okay)continue;solved++;
  for(let t=0;t<N;t++)if(!forbid[t]&&basis.every(z=>!z||par((z&2047)&t)===(z>>11)))byT[t].push(v);
 }
 for(let t=0;t<N;t++)if(!forbid[t]){let n=byT[t].length;hist[n]=(hist[n]??0)+1;tested++;}
}
console.log(JSON.stringify({candidates:candidates.length,absMatch,solved,tested,hist}));
