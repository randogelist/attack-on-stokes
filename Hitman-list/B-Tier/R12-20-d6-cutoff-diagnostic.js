// R12 #20 conductor240 d6 negative sufficient-form diagnostic, R=3/2 (18 modes).
// Scale 10^-20. Directed integer rounding. x<=3*pi, z<23; factor 4*41^2*23^41/(41!)^2 bounds all omitted Bessel tails below 10^-20.
{let f=1n;for(let i=1n;i<=41n;i++)f*=i;if(4n*41n*41n*23n**41n*10n**20n>=f*f)throw Error('tail')}
// Gamma bracket via H64 Euler–Maclaurin. Negative interval pivots concern only the sufficient lower form, not actual eigenvalues.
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
const sqrt=Object.fromEntries([2,5,7].map(p=>{let a=isqrt(BigInt(p)*Z*Z);return[p,[a,a+1n]]}));
function snum(n,d){n=((n+d)%(2*d)+2*d)%(2*d)-d;let x=mul(pi,rat(n,d)), xx=mul(x,x),t=x,v=x;for(let j=1;j<=28;j++){t=neg(div(mul(t,xx),rat(2*j*(2*j+1))));v=add(v,t)}return eps(v)}
function logsmall(x){let z=div(sub(x,rat(1)),add(x,rat(1)));if(z[0]<-Z/2n||z[1]>Z/2n)throw Error('log range');let zz=mul(z,z),t=z,v=z;for(let j=1;j<=80;j++){t=mul(t,zz);v=add(v,div(t,rat(2*j+1)))}return eps(mul(rat(2),v))}
const l2=logsmall(rat(2));
function log(x){if(x[0]<=0n)throw Error('log');let j=0;while(x[0]<Z){x=mul(x,rat(2));j++}while(x[1]>2n*Z+10n){x=div(x,rat(2));j--}return sub(logsmall(x),mul(rat(j),l2))}
let gamma=[57721500000000000000n,57721700000000000000n];
let H=rat(0);for(let n=1;n<=64;n++)H=add(H,rat(1,n));
let g=add(sub(sub(H,mul(rat(6),l2)),rat(1,128)),sub(rat(1,12*64**2),rat(1,120*64**4)));
let gup=add(g,rat(1,252*64**6));if(g[0]<gamma[0]||gup[1]>gamma[1])throw Error('gamma bounds');gamma=[g[0],gup[1]];
function beta(x){let z=div(mul(x,x),rat(4)), L=neg(add(log(div(x,rat(2))),gamma));let I=rat(1),dI=rat(0),S=rat(0),dS=rat(0),t=rat(1),H=rat(0);for(let m=1;m<=40;m++){t=div(mul(t,z),rat(m*m));H=add(H,rat(1,m));I=add(I,t);dI=add(dI,mul(rat(2*m),t));S=add(S,mul(H,t));dS=add(dS,mul(rat(2*m),mul(H,t)))}I=eps(I);dI=eps(dI);S=eps(S);dS=eps(dS);let K0=add(mul(L,I),S),xK1=sub(sub(I,mul(L,dI)),dS);return sub(div(xK1,K0),rat(1,2))}
function osc(p,c){let d=(p-1)/2,sign=Array.from({length:p},(_,x)=>x*x%p).includes(c)?1:-1;return{S:Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>div(mul(rat(-2*sign),snum(4*c*(i+1)*(j+1),p)),sqrt[p]))),t:Array.from({length:d},(_,i)=>c*(i+1)*(i+1)%p)}}
let results=[];for(let [r,e,b,c] of [[1,3,1,2],[1,3,2,1],[7,1,1,1],[7,1,2,2]]){
let a=div(rat(1),sqrt[2]),sg=e===1?1:-1,V=[[rat(0),a,a],[a,rat(sg,2),rat(-sg,2)],[a,rat(-sg,2),rat(sg,2)]], U=osc(5,c),l=[2*r,-r-2*e,-r-2*e+8],m=[];let S=Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>neg(mul(V[Math.floor(i/2)][Math.floor(j/2)],U.S[i%2][j%2]))));for(let i=0;i<6;i++){let f=((15*l[Math.floor(i/2)]+80*b+48*U.t[i%2]+120)%240+240)%240-120;for(let k=-2;k<=2;k++){let j=f+240*k;if(Math.abs(j)<=360&&j!==0)m.push({i,f:j,beta:beta(mul(pi,rat(Math.abs(j),120)))})}}
let B=m.map((u,i)=>m.map((v,j)=>{let f=u.f+v.f,si=f===0?rat(1):div(snum(f,240),mul(pi,rat(f,240)));return sub(i===j?add(u.beta,rat(1965,1000)):rat(0),mul(rat(201,100),mul(S[u.i][v.i],si)))}));let piv=[];for(let i=0;i<m.length;i++){let p=B[i][i];piv.push(p);if(p[0]<=0n)break;for(let j=i+1;j<m.length;j++)for(let k=i+1;k<m.length;k++)B[j][k]=sub(B[j][k],div(mul(B[j][i],B[i][k]),p))}results.push({r,e,b,c,dim:m.length,failedPivot:piv[piv.length-1].map(String),pass:piv.length===m.length&&piv.every(v=>v[0]>0n)})}console.log(JSON.stringify(results));