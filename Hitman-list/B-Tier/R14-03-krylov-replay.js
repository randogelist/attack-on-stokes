// R14 #03 R13 codegree dual plus exact integer Krylov/Ritz relaxation.
// Nondecreasing integer row degrees. Directed capacities relax symmetry.
// All spectral products BigInt; remaining integer marginal sums < 10^6.
const Q=10000n,TARGET=56065n,pow=(a,b)=>a**BigInt(b);
let total=0,first=0,r11=0,trace12=0,both12=0,minM=101,maxM=0,minR=1001,maxR=0;
function pass(m,trace,l,U){let num=z=>(m*m-trace)*Q*Q-2n*m*Q*z+2n*z*z+10000n;let B=num(l),B2=num(U);if(B2>B)B=B2;return B>0n&&U*pow(B,4)>TARGET*Q*pow(56n*Q*Q,4)}
function relax(row,M,R){
 let lowerSum=0,cost=0,pool=[],tBase=0,tPool=[],tlSum=0,wBase=0,wPool=[];
 for(let i=0;i<10;i++){
  let li=0,ui=0,r=row[i],marg=[];
  for(let j=0;j<10;j++)if(j!==i){let l=Math.max(0,r+row[j]-10),u=Math.min(r,row[j]);li+=l;ui+=u;cost+=l*l;for(let k=l;k<u;k++)marg.push(2*k+1)}
  let L=Math.max(li,row.slice(0,r).reduce((a,b)=>a+b,0)-r),U=Math.min(ui,row.slice(10-r).reduce((a,b)=>a+b,0)-r);
  if(L>U)return null;
  marg.sort((a,b)=>a-b);for(let k=0;k<L-li;k++)cost+=marg[k];pool.push(...marg.slice(L-li,U-li));lowerSum+=L;
  let tl=L+r,tu=U+r;tlSum+=tl;tBase+=tl*tl;wBase+=tl*r;for(let k=tl;k<tu;k++)wPool.push(r);for(let k=tl;k<tu;k++)tPool.push(2*k+1);
 }
 let rest=R-M-lowerSum;if(rest<0||rest>pool.length)return null;
 pool.sort((a,b)=>a-b);for(let i=0;i<rest;i++)cost+=pool[i];
 let trest=R-tlSum;if(trest<0||trest>tPool.length)return null;
 tPool.sort((a,b)=>a-b);for(let i=0;i<trest;i++)tBase+=tPool[i];
 wPool.sort((a,b)=>a-b);for(let i=0;i<trest;i++)wBase+=wPool[i];return [R+cost,tBase,wBase];
}
let sym0=0,sym1=0,strong=0,gain=0,ritz=0,ritzGain=0,dualGain=0,ritzJoint=0,ritzJointGain=0;
function weighted(row){let b=row.map(r=>r*r),t;function score(){let z=0;for(let i=0;i<10;i++){z+=b[i]*row[i]+Math.min(0,row[i]*row[i]-b[i]);for(let j=i+1;j<10;j++)z+=Math.min(0,2*row[i]*row[j]-b[i]-b[j]);}return z;}t=score();let imp=true;while(imp){imp=false;for(let i=0;i<10;i++){let old=b[i],best=old,max=t;for(let d of [-8,-4,-2,-1,1,2,4,8]){b[i]=old+d;let a=score();if(a>max){best=old+d;max=a}}b[i]=best;if(max>t){imp=true;t=max}}}return t;}
function symRelax(row,M,R){let L=[],U=[],lo=[],hi=[],marg=[],base=[],pool=[],sumL=0,S=R-M;for(let i=0;i<10;i++){let li=0,ui=0,r=row[i],a=[],ll=[],uu=[];for(let j=0;j<10;j++){let l=Math.max(0,r+row[j]-10),u=Math.min(r,row[j]);ll.push(l);uu.push(u);if(j===i)continue;li+=l;ui+=u;for(let k=l;k<u;k++)a.push(2*k+1)}let x=Math.max(li,row.slice(0,r).reduce((a,b)=>a+b,0)-r),y=Math.min(ui,row.slice(10-r).reduce((a,b)=>a+b,0)-r);if(x>y)return null;a.sort((a,b)=>a-b);pool.push(...a.slice(x-li,y-li));sumL+=x;L.push(x);U.push(y);lo.push(ll);hi.push(uu);marg.push(a);base.push(li)}let rest=S-sumL;if(rest<0||rest>pool.length)return null;pool.sort((a,b)=>a-b);let g=rest===0?0:pool[rest-1],b=marg.map((a,i)=>Math.max(a[L[i]-base[i]-1]??-100,Math.min(g,a[U[i]-base[i]]??100)));function score(){let z=g*S;for(let i=0;i<10;i++)z+=(b[i]-g)*(b[i]>=g?L[i]:U[i]);for(let i=0;i<10;i++)for(let j=i+1;j<10;j++){let v=b[i]+b[j],c=Math.max(lo[i][j],Math.min(hi[i][j],Math.floor((v+2)/4)));z+=2*c*c-v*c}return z}let t=score(),init=t,imp=true;while(imp){imp=false;for(let i=0;i<10;i++){let old=b[i],best=old,max=t;for(let d of [-2,-1,1,2]){b[i]=old+d;let a=score();if(a>max){best=b[i];max=a}}b[i]=best;if(max>t){imp=true;t=max}}}return [R+init,R+t]}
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
 both12++;let sy=symRelax(row,M,R);if(!sy||sy[0]<rel[0]||sy[1]<sy[0])throw Error("bad dual");for(let j of [0,1])sy[j]+=((2*R-M-sy[j])%4+4)%4;
if(pass(m,BigInt(sy[0]),u1,U))sym0++;if(sy[1]>rel[0]){strong++;gain=Math.max(gain,sy[1]-rel[0])}if(!pass(m,BigInt(sy[1]),u1,U))return;sym1++;
let U2=u1,w=weighted(row);if(w>rel[2])dualGain++;let W=BigInt(Math.max(rel[2],w)),T=BigInt(rel[1]);
for(let a=0n;a<=20n;a++)for(let b=0n;b<=20n;b++){if(!a&&!b)continue;let den=10n*a*a+2n*a*b*m+b*b*r,num=a*a*r+2n*a*b*W+b*b*T;let z=Q*num/den;if(z>U2)U2=z;}
if(U2>u1)ritzGain++;if(U2>U||!pass(m,BigInt(sy[1]),U2,U))return;ritz++;
let L=[],H=[];for(let i=0;i<10;i++){let lo=0,hi=0,ri=row[i];for(let j=0;j<10;j++)if(i!==j){lo+=Math.max(0,ri+row[j]-10);hi+=Math.min(ri,row[j])}L.push(ri+Math.max(lo,row.slice(0,ri).reduce((a,b)=>a+b,0)-ri));H.push(ri+Math.min(hi,row.slice(10-ri).reduce((a,b)=>a+b,0)-ri))}
let U3=U2;for(let aa=0;aa<=12;aa++)for(let bb=1;bb<=12;bb++){let c=0,pool=[],rem=R;for(let i=0;i<10;i++){c+=bb*bb*L[i]*L[i]+2*aa*bb*row[i]*L[i];rem-=L[i];for(let k=L[i];k<H[i];k++)pool.push(bb*bb*(2*k+1)+2*aa*bb*row[i]);}pool.sort((a,b)=>a-b);for(let i=0;i<rem;i++)c+=pool[i];let a=BigInt(aa),b=BigInt(bb),z=Q*(a*a*r+BigInt(c))/(10n*a*a+2n*a*b*m+b*b*r);if(z>U3)U3=z;}
if(U3>U2)ritzJointGain++;if(U3>U||!pass(m,BigInt(sy[1]),U3,U))return;ritzJoint++;
minM=Math.min(minM,M);maxM=Math.max(maxM,M);minR=Math.min(minR,R);maxR=Math.max(maxR,R);
}
function walk(row,d){if(row.length===10){check(row);return}for(let i=d;i<=10;i++)walk([...row,i],i)}
walk([],1);console.log(JSON.stringify({total,first,r11,trace12,both12,sym0,sym1,ritz,ritzGain,dualGain,ritzJoint,ritzJointGain,strong,gain,minM,maxM,minR,maxR}));
