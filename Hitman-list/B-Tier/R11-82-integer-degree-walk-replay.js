// Exact arithmetic replay of the three-length capacity with integer-degree entropy.
// Adapted from R11-82-three-length-walk-replay.js; run with Node.
const Q=10000n;
function growth(a){
 const den=2n*a; let top;
 if(a<=15000n){const y=7n*(6n*Q-4n*a), z=10n*den; // x=.7*(1-3*(mu-2)/mu)
 const n=120n*z**5n-120n*y*z**4n+60n*y*y*z**3n-20n*y**3n*z*z+5n*y**4n*z-y**5n;
 top=2n*Q*n/(120n*z**5n);
 }else{const y=8n*(2n*a-3n*Q),z=5n*den; // x=.4*4*(mu-3)/mu
 top=2n*Q*(6n*z**3n+6n*y*z*z+3n*y*y*z+y**3n)/(6n*z**3n);
 }
 return top>2n*a-Q?top:2n*a-Q;
}
const growthTable=Array.from({length:10000},(_,i)=>growth(BigInt(10001+i)));
for(let i=1;i<growthTable.length;i++)if(growthTable[i]<growthTable[i-1])throw Error('nonmonotone growth');
const cache=new Map();
function getA(K,L){const key=K*32+L;if(cache.has(key))return cache.get(key);
const rhs=BigInt(K)*Q**BigInt(L);let lo=Q+1n,hi=2n*Q;const cap=a=>{const b=growthTable[Number(a-Q-1n)];return a*b**BigInt(L-3)*(b*b+Q*b+Q*Q)};
if(cap(hi)<rhs)return null;while(lo<hi){const m=(lo+hi)/2n;if(cap(m)>=rhs)hi=m;else lo=m+1n;}cache.set(key,Number(lo));return Number(lo);}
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
const results=[];for(const [D,start,end] of [[6,969,1021],[8,949,994],[10,929,973]]){let min=null,maxL=0;let N=start-1;for(;N>700;N--){const {worst:r,worstL}=solve(N,D,2);if(r.margin<=0){results.push({D,start:N+1,end,failure:r});break;}}for(let j=N+1;j<=end;j++){const {worst:r,worstL}=solve(j,D,2);if(r.margin<=0)throw Error('nonpositive margin '+j);maxL=Math.max(maxL,worstL);if(min===null||r.margin<min.margin)min=r;}results.at(-1).min=min;results.at(-1).maxL=maxL;}console.log(JSON.stringify(results,null,2));