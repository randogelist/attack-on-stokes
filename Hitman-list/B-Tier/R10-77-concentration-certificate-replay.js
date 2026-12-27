'use strict';
// Exact R10 #77 interval certificate for normalized local concentration >= .8635.
// No floating point except integer bitlength metadata in sqrt initial estimate.
function isqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}
const D=20000n,S=1000000n,m=8635n;
function lo(n,d){return isqrt(n*S*S/d)}
function hi(n,d){let z=lo(n,d);return z*z*d===n*S*S?z:z+1n}
let count=0;
for(let r=0n;r<71n*D/1000n;r++)for(let a=D*314n/1000n;a<=D/2n;a++){
let bH=D-r-a,bL=bH-2n;if(a>bH||bL<=0n)continue;
let rH=r+1n,aH=a+1n;
if(160000n*bH*bH*(aH*aH+rH*rH)<m*D**4n)continue;
count++;let H=hi(D,a)+hi(D,bL),X=S-hi(rH,a),Y=S+lo(rH,bH);
if(X<=0n)throw Error('denominator');
let sn=H*H*rH*(X*X+Y*Y),sd=D*X*X*Y*Y;
if(1252n*sn>=1000n*sd)throw Error('bound');
}
if(count!==1326650)throw Error('count');
console.log(JSON.stringify({count,failures:0,threshold:'8635/10000',C:'1252/1000'}));
