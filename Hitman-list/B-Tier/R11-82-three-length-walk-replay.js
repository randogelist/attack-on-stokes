// Exact finite R11 replay; not Lean proof.
// R11 three consecutive nonbacktracking-length certificate
// Prior R10 core-capacity replay and R9 tail cover higher N.
const Q=10000n; const cache=new Map(); function getA(K,L){const key=K*32+L;if(cache.has(key))return cache.get(key);const rhs=BigInt(K)*Q**BigInt(L);let lo=Q+1n,hi=2n*Q;const cap=a=>{const b=2n*a-Q;return a*b**BigInt(L-3)*(b*b+Q*b+Q*Q)};if(cap(hi)<rhs)return null;while(lo<hi){const m=(lo+hi)/2n;if(cap(m)>=rhs)hi=m;else lo=m+1n;}cache.set(key,Number(lo));return Number(lo);}
function solve(N,Dmin,mode){
 const B0=Math.max(25,Math.floor((N+1125-11*Dmin)/20));let worst=null,worstL=0;
 for(let D=Dmin;D<=B0;D+=2){
 const B=Math.max(25,Math.floor((N+1125-11*D)/20));
 for(let n0=D;n0<=B;n0++){
 for(let n3=0;n3<=(mode===2?Math.floor((n0-D)/2):0);n3++){
 let K=mode===2?N-2*n0+D+n3:N-n0-Math.ceil((n0-D)/2);
 let best=null;
 for(let L=6;L<=12;L++){
  const a=getA(K,L);if(a===null)continue;const q=10000,margin=(3*q-a)*N-(12*q-2*a)*n0+(13*q/2-a)*D-(6*q-a)*(15*L-10)+(mode===2?(6*q-a)*n3:0);
  if(best===null||margin>best.margin)best={margin,N,D,n0,n3,L,a};
 }
 if(best===null)throw Error('No radius');worstL=Math.max(worstL,best.L);
 if(worst===null||best.margin<worst.margin)worst=best;
 }
 }}
 return {worst,worstL};
}
const results=[];
for(const [mode,D,start,end] of [[2,6,969,1021],[2,8,949,994],[2,10,929,973]]){
 let min=null,maxL=0;for(let N=start;N<=end;N++){const {worst:r,worstL}=solve(N,D,mode);if(r.margin<=0)throw Error('nonpositive margin '+N);maxL=Math.max(maxL,worstL);if(min===null||r.margin<min.margin)min=r;}
 results.push({mode,D,start,end,min,maxL});
}
console.log(JSON.stringify(results,(_,v)=>typeof v==='bigint'?v.toString():v));

