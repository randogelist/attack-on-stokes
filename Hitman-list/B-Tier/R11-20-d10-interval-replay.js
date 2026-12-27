// R11 #20 d10 conductors 228,264,660 certified interval LDL replay.
// Scale 10^-20. Directed integer rounding; remainders documented in accompanying text.
const Z=10n**20n;
function fd(a,b){if(b<0n)return fd(-a,-b);return a>=0n?a/b:-((-a+b-1n)/b)}function cd(a,b){return -fd(-a,b)}
function rat(a,b=1){a=BigInt(a);b=BigInt(b);return [fd(a*Z,b),cd(a*Z,b)]}
function add(a,b){return[a[0]+b[0],a[1]+b[1]]} function neg(a){return[-a[1],-a[0]]}function sub(a,b){return add(a,neg(b))}
function mul(a,b){let v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return[fd(v.reduce((x,y)=>x<y?x:y),Z),cd(v.reduce((x,y)=>x>y?x:y),Z)]}
function div(a,b){if(b[1]<0n)return div(neg(a),neg(b));if(b[0]<=0n)throw Error('zero denom');let lo=[fd(a[0]*Z,b[0]),fd(a[0]*Z,b[1]),fd(a[1]*Z,b[0]),fd(a[1]*Z,b[1])],hi=[cd(a[0]*Z,b[0]),cd(a[0]*Z,b[1]),cd(a[1]*Z,b[0]),cd(a[1]*Z,b[1])];return[lo.reduce((x,y)=>x<y?x:y),hi.reduce((x,y)=>x>y?x:y)]}
function eps(a){return[a[0]-1n,a[1]+1n]}
const pi=[314159265358979323846n,314159265358979323847n];
// Independently certify the hardcoded pi bracket by Machin's identity,
// 40 alternating terms for 1/5 and 20 for 1/239, higher precision.
// Geometric alternating remainder at most first omitted term.
{const W=10n**35n;function at(q,k){q=BigInt(q);let a=0n,b=0n;for(let i=0;i<k;i++){let d=BigInt(2*i+1)*q**BigInt(2*i+1);let l=W/d,u=(W+d-1n)/d;if(i%2){a-=u;b-=l}else{a+=l;b+=u}}let d=BigInt(2*k+1)*q**BigInt(2*k+1),u=(W+d-1n)/d;if(k%2)a-=u;else b+=u;return[a,b]}let a=at(5,40),b=at(239,20),lo=16n*a[0]-4n*b[1],hi=16n*a[1]-4n*b[0];if(lo*Z<pi[0]*W||hi*Z>pi[1]*W)throw Error('pi bracket failed');}
function isqrt(x){let a=0n,b=x+1n;while(b-a>1n){let m=(a+b)/2n;if(m*m<=x)a=m;else b=m}return a}
const sqrt=Object.fromEntries([2,5,11,19].map(p=>{let a=isqrt(BigInt(p)*Z*Z);return[p,[a,a+1n]]}));
function snum(n,d){n=((n+d)%(2*d)+2*d)%(2*d)-d;let x=mul(pi,rat(n,d)), xx=mul(x,x),t=x,v=x;for(let j=1;j<=28;j++){t=neg(div(mul(t,xx),rat(2*j*(2*j+1))));v=add(v,t)}return eps(v)}
function logsmall(x){let z=div(sub(x,rat(1)),add(x,rat(1)));if(z[0]<-Z/2n||z[1]>Z/2n)throw Error('log range');let zz=mul(z,z),t=z,v=z;for(let j=1;j<=80;j++){t=mul(t,zz);v=add(v,div(t,rat(2*j+1)))}return eps(mul(rat(2),v))}
const l2=logsmall(rat(2));
function log(x){if(x[0]<=0n)throw Error('log');let j=0;while(x[0]<Z){x=mul(x,rat(2));j++}while(x[1]>2n*Z+10n){x=div(x,rat(2));j--}return sub(logsmall(x),mul(rat(j),l2))}
const gamma=[57721500000000000000n,57721700000000000000n];
let H=rat(0);for(let n=1;n<=16;n++)H=add(H,rat(1,n));
let g=add(sub(sub(H,mul(rat(4),l2)),rat(1,32)),sub(rat(1,12*16**2),rat(1,120*16**4)));
let gup=add(g,rat(1,252*16**6));if(g[0]<gamma[0]||gup[1]>gamma[1])throw Error('gamma bounds');
function beta(x){let z=div(mul(x,x),rat(4)), L=neg(add(log(div(x,rat(2))),gamma));let I=rat(1),dI=rat(0),S=rat(0),dS=rat(0),t=rat(1),H=rat(0);for(let m=1;m<=40;m++){t=div(mul(t,z),rat(m*m));H=add(H,rat(1,m));I=add(I,t);dI=add(dI,mul(rat(2*m),t));S=add(S,mul(H,t));dS=add(dS,mul(rat(2*m),mul(H,t)))}I=eps(I);dI=eps(dI);S=eps(S);dS=eps(dS);let K0=add(mul(L,I),S),xK1=sub(sub(I,mul(L,dI)),dS);return sub(div(xK1,K0),rat(1,2))}
function osc(p,c){let d=(p-1)/2,sign=Array.from({length:p},(_,x)=>x*x%p).includes(c)?1:-1;return{S:Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>div(mul(rat(-2*sign),snum(4*c*(i+1)*(j+1),p)),sqrt[p]))),t:Array.from({length:d},(_,i)=>c*(i+1)*(i+1)%p)}}
let results=[];
function test(N,S,fvec,tag){let m=fvec.map((f,i)=>{if(!f)throw Error('zero');return {i,f,beta:beta(mul(pi,rat(Math.abs(f),N/2)))}});
let B=m.map((u,i)=>m.map((v,j)=>{let f=u.f+v.f,si=f===0?rat(1):div(snum(f,N),mul(pi,rat(f,N)));return sub(i===j?add(u.beta,rat(905,1000)):rat(0),mul(rat(95,100),mul(S[u.i][v.i],si)))}));
let piv=[];for(let i=0;i<10;i++){let p=B[i][i];piv.push(p[0]);if(p[0]<=0n)throw Error('failed '+N+tag);for(let j=i+1;j<10;j++)for(let k=i+1;k<10;k++)B[j][k]=sub(B[j][k],div(mul(B[j][i],B[i][k]),p))}
results.push({N,tag,minPivot:piv.reduce((a,b)=>a<b?a:b).toString()})}
for(let a of [1,3])for(let b of [1,2])for(let c5 of [1,2])for(let c11 of [1,2]){
let U=osc(5,c5),V=osc(11,c11),S=Array.from({length:10},(_,i)=>Array.from({length:10},(_,j)=>mul(rat(a===1?-1:1),mul(U.S[Math.floor(i/5)][Math.floor(j/5)],V.S[i%5][j%5]))));
test(660,S,Array.from({length:10},(_,i)=>((165*a+220*b+132*U.t[Math.floor(i/5)]+60*V.t[i%5]+330)%660)-330),[a,b,c5,c11]);}
for(let a of [1,3])for(let b of [1,2])for(let c of [1,2]){
let S=Array.from({length:10},(_,i)=>Array.from({length:10},(_,j)=>{let fac=i===0&&j===0?rat(1):i===0||j===0?sqrt[2]:mul(rat(2),snum(19+8*c*i*j,38));return div(mul(rat((a===1?1:-1)*(c===1?1:-1)),fac),sqrt[19])}));
test(228,S,Array.from({length:10},(_,i)=>((57*a+76*b+12*c*i*i+114)%228+228)%228-114),[a,b,c]);}
for(let r of [1,5])for(let b of [1,2])for(let c of [1,2]){
let a=div(rat(1),sqrt[2]),sg=r===1?-1:1,V=[[mul(rat(sg),a),a],[a,mul(rat(-sg),a)]],U=osc(11,c),S=Array.from({length:10},(_,i)=>Array.from({length:10},(_,j)=>mul(V[Math.floor(i/5)][Math.floor(j/5)],U.S[i%5][j%5])));
test(264,S,Array.from({length:10},(_,i)=>((33*(r+2*Math.floor(i/5))+88*b+24*U.t[i%5]+132)%264+264)%264-132),[r,b,c]);}
console.log(JSON.stringify(results));
