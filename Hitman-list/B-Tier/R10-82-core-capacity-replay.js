// R10 Ban-Linial threshold: exact integer margin replay.
// R9 tail beyond these intervals remains unchanged.
const Q=10000n;
function solve(N,D){
 const B=Math.max(25,Math.floor((N+1125-11*D)/20));let worst=null;
 for(let n0=0;n0<=B;n0++){
 let best=null;
 for(let L=7;L<=12;L++){
  const rhs=BigInt(N-n0)*Q**BigInt(L);
  let lo=Q+1n,hi=2n*Q;
  if(hi*(2n*hi-Q)**BigInt(L-1)<rhs)continue;
  while(lo<hi){const m=(lo+hi)/2n;if(m*(2n*m-Q)**BigInt(L-1)>=rhs)hi=m;else lo=m+1n;}
  const a=lo,margin=(3n*Q-a)*BigInt(N)-(12n*Q-2n*a)*BigInt(n0)+(13n*Q/2n-a)*BigInt(D)-(6n*Q-a)*BigInt(15*L-10);
  if(best===null||margin>best.margin)best={margin,N,n0,L,a};
 }
 if(best===null)throw Error('No radius');
 if(worst===null||best.margin<worst.margin)worst=best;
 }
 return worst;
}
const results=[];
for(const [D,start,end] of [[6,1029,1051],[8,1008,1028],[10,988,1005]]){
 let min=null;for(let N=start;N<=end;N++){const r=solve(N,D);if(r.margin<=0n)throw Error('nonpositive margin '+N);if(min===null||r.margin<min.margin)min=r;}
 results.push({D,start,end,min,previous:solve(start-1,D)});
}
console.log(JSON.stringify(results,(_,v)=>typeof v==='bigint'?v.toString():v));
