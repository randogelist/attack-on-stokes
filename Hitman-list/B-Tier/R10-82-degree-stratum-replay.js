// R10 Ban-Linial final exact degree-stratum interval certificate.
// Prior R10 core-capacity replay and R9 tail cover higher N.
const Q=10000n;
function solve(N,Dmin,mode){
 const B0=Math.max(25,Math.floor((N+1125-11*Dmin)/20));let worst=null,worstL=0;
 for(let D=Dmin;D<=B0;D+=2){
 const B=Math.max(25,Math.floor((N+1125-11*D)/20));
 for(let n0=D;n0<=B;n0++){
 for(let n3=0;n3<=(mode===2?Math.floor((n0-D)/2):0);n3++){
 let K=mode===2?N-2*n0+D+n3:N-n0-Math.ceil((n0-D)/2);
 let best=null;
 for(let L=7;L<=12;L++){
  const rhs=BigInt(K)*Q**BigInt(L);
  let lo=Q+1n,hi=2n*Q;
  if(hi*(2n*hi-Q)**BigInt(L-1)<rhs)continue;
  while(lo<hi){const m=(lo+hi)/2n;if(m*(2n*m-Q)**BigInt(L-1)>=rhs)hi=m;else lo=m+1n;}
  const a=lo,margin=(3n*Q-a)*BigInt(N)-(12n*Q-2n*a)*BigInt(n0)+(13n*Q/2n-a)*BigInt(D)-(6n*Q-a)*BigInt(15*L-10)+(mode===2?(6n*Q-a)*BigInt(n3):0n);
  if(best===null||margin>best.margin)best={margin,N,D,n0,n3,L,a};
 }
 if(best===null)throw Error('No radius');worstL=Math.max(worstL,best.L);
 if(worst===null||best.margin<worst.margin)worst=best;
 }
 }}
 return {worst,worstL};
}
const results=[];
for(const [mode,D,start,end] of [[1,6,1026,1028],[1,8,1005,1007],[1,10,978,987],[2,6,1022,1025],[2,8,995,1004],[2,10,974,977]]){
 let min=null,maxL=0;for(let N=start;N<=end;N++){const {worst:r,worstL}=solve(N,D,mode);if(r.margin<=0n)throw Error('nonpositive margin '+N);maxL=Math.max(maxL,worstL);if(min===null||r.margin<min.margin)min=r;}
 results.push({mode,D,start,end,min,maxL});
}
console.log(JSON.stringify(results,(_,v)=>typeof v==='bigint'?v.toString():v));
