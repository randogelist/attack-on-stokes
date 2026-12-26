// R8 #03 exact independent histogram spectral replay. Node JS, no external dependencies.
// Hypotheses from R06/R07: det2 maximizing candidate M=50+k, k=1..9;
// P9^2>224360, balanced row sums 5/6, |lambda_min|<.005.
const T=224360n, B=10000n;
function hist(n,cap){
 const out=[];function go(a,v,left){if(!left){out.push(a);return;}for(let x=v;x<=cap;x++)go([...a,x],x,left-1);}go([],0,n);return out;
}
const sum=a=>a.reduce((s,x)=>s+x,0), sq=a=>sum(a.map(x=>x*x));
function minSq(s,n){if(n===0)return s===0?0:Infinity;let q=Math.floor(s/n),r=s%n;return (n-r)*q*q+r*(q+1)**2}
function groupCost(c,r,a,b,X){let ss=c.map(x=>4*r+x),xs=ss.map(()=>0);if(X<0||X>sum(ss))return Infinity;let t=sum(ss.map(s=>minSq(s,b)));for(let z=0;z<X;z++){let j=-1,best=Infinity;for(let i=0;i<xs.length;i++)if(xs[i]<ss[i]){let u=xs[i],s=ss[i],d=minSq(u+1,a)+minSq(s-u-1,b)-minSq(u,a)-minSq(s-u,b);if(d<best){j=i;best=d}}if(j<0)throw Error('infeasible');xs[j]++;t+=best;}return t;}
let counts=[],survivors=[],maxFloor=[],upper=[];
for(let k=1;k<=9;k++){let L=10-k,M=50+k,R=250+11*k,seen=0,pass=0,max=-1n;let U=BigInt(R)*1000n;
while(U*(B*BigInt(M)-U)**8n>T*B**9n*8n**8n)U++;
upper.push(Number(U));
for(let low of hist(L,Math.min(k,5)))for(let high of hist(k,Math.min(k,6))){
let h=sum(high),lh=sum(low);if(lh!==6*k-h||5*L-lh<0||5*L-lh>L*L)continue;
let C=sq(low)+sq(high),rc=5*lh+6*h;
let P=R,D=10;for(let a=1;a<=30;a++)for(let b=1;b<=40;b++){let pn=a*a*R+2*a*(b-a)*rc+(b-a)**2*C,d=L*a*a+k*b*b;if(pn*D>P*d){P=pn;D=d;}}
if(BigInt(P)*BigInt(M*D-P)**8n<=T*BigInt(D)**9n*8n**8n)continue;seen++;
let Tmin;
if(k>=6&&k<=8)Tmin=R+groupCost(low,5,k,L-1,rc-C)+groupCost(high,6,k-1,L,C-6*k);
else Tmin=R+sum(low.map(c=>minSq(20+c,9)))+sum(high.map(c=>minSq(24+c,9)));
if(!Number.isFinite(Tmin))continue;
let num=BigInt(M*M-Tmin)*B**2n-2n*BigInt(M)*U*B+2n*U**2n+B,den=56n*B**2n;
if(num<=0n)continue;let top=U*num**4n,bottom=B*den**4n,value=top/bottom;if(value>max)max=value;if(top>T*bottom)pass++;
}
counts.push(seen);survivors.push(pass);maxFloor.push(Number(max));
}
const result={counts,survivors,maxFloor,upper};

console.log(result);
