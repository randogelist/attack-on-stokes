// R12 #03 exact safe relaxation of trace A^4 and two-step Rayleigh bounds.
// Nondecreasing integer row degrees. Directed capacities relax symmetry.
// All spectral products BigInt; remaining integer marginal sums < 10^6.
const Q=10000n,TARGET=56065n,pow=(a,b)=>a**BigInt(b);
let total=0,first=0,r11=0,trace12=0,both12=0,minM=101,maxM=0,minR=1001,maxR=0;
function pass(m,trace,l,U){let num=z=>(m*m-trace)*Q*Q-2n*m*Q*z+2n*z*z+10000n;let B=num(l),B2=num(U);if(B2>B)B=B2;return B>0n&&U*pow(B,4)>TARGET*Q*pow(56n*Q*Q,4)}
function relax(row,M,R){
 let lowerSum=0,cost=0,pool=[],tBase=0,tPool=[],tlSum=0;
 for(let i=0;i<10;i++){
  let li=0,ui=0,r=row[i],marg=[];
  for(let j=0;j<10;j++)if(j!==i){let l=Math.max(0,r+row[j]-10),u=Math.min(r,row[j]);li+=l;ui+=u;cost+=l*l;for(let k=l;k<u;k++)marg.push(2*k+1)}
  let L=Math.max(li,row.slice(0,r).reduce((a,b)=>a+b,0)-r),U=Math.min(ui,row.slice(10-r).reduce((a,b)=>a+b,0)-r);
  if(L>U)return null;
  marg.sort((a,b)=>a-b);for(let k=0;k<L-li;k++)cost+=marg[k];pool.push(...marg.slice(L-li,U-li));lowerSum+=L;
  let tl=L+r,tu=U+r;tlSum+=tl;tBase+=tl*tl;for(let k=tl;k<tu;k++)tPool.push(2*k+1);
 }
 let rest=R-M-lowerSum;if(rest<0||rest>pool.length)return null;
 pool.sort((a,b)=>a-b);for(let i=0;i<rest;i++)cost+=pool[i];
 let trest=R-tlSum;if(trest<0||trest>tPool.length)return null;
 tPool.sort((a,b)=>a-b);for(let i=0;i<trest;i++)tBase+=tPool[i];
 return [R+cost,tBase];
}
function check(row){
 total++;if(row[0]===row[9])return;
 let M=row.reduce((a,b)=>a+b,0),R=row.reduce((a,b)=>a+b*b,0),m=BigInt(M),r=BigInt(R);
 if(pow(m,9)<=TARGET*pow(9n,9))return;
 let l=m*Q/9n,h=m*Q,C=TARGET*pow(8n,8)*pow(Q,9);
 while(h-l>1n){let z=(h+l)/2n;if(z*pow(m*Q-z,8)>C)l=z;else h=z}
 let U=h;if(r*Q>10n*U)return;
 first++;
 let S=(r-m)/2n,a=S/45n,b=S%45n,trace=r+2n*((45n-b)*a*a+b*(a+1n)*(a+1n)),u0=r*Q/10n;
 if(!pass(m,trace,u0,U))return;
 r11++;
 let rel=relax(row,M,R);if(!rel)return;let t=BigInt(rel[0]),u1=BigInt(rel[1])*Q/r;
 if(t<trace)throw Error('weaker trace');
 if(!pass(m,t,u0,U))return;
 trace12++;
 if(u1<u0)u1=u0;if(u1>U||!pass(m,t,u1,U))return;
 both12++;minM=Math.min(minM,M);maxM=Math.max(maxM,M);minR=Math.min(minR,R);maxR=Math.max(maxR,R);
}
function walk(row,d){if(row.length===10){check(row);return}for(let i=d;i<=10;i++)walk([...row,i],i)}
walk([],1);console.log(JSON.stringify({total,first,r11,trace12,both12,minM,maxM,minR,maxR}));
