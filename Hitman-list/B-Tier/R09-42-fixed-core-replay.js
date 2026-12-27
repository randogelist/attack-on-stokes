// R09 #42 exact cores with one fixed and one growing old prime power.
// Search bound is finite; no primality/cofinality assertion.
const L=300000,sg=new Int32Array(L+1);for(let d=1;d<=L;d++)for(let m=d;m<=L;m+=d)sg[m]+=d;
function prime(n){if(n<2||!Number.isInteger(n))return false;if(n%2===0)return n===2;for(let p=3;p*p<=n;p+=2)if(n%p===0)return false;return true}
let found=[];
for(let B=1;B<=L;B++)for(let A=B+1;A<=L;A+=B){let s=sg[A],t=sg[B],num=B*s,E=num-t*(s-A);if(E<=0||num%E)continue;let q=num/E;if(!prime(q)||B%q===0)continue;let item={A,B,q};if(A%2===0?(B%2===0||q===2):(B%2===1&&q%2===1)){item.sameParity=true;found.push(item);continue}
let d=BigInt((A-1)/B),M=2n*BigInt(s-A),Q=BigInt(q),BB=BigInt(B),seen=new Map,allowed=[],V=Q%M,b=1;for(;!seen.has(V);b++,V=V*Q%M){seen.set(V,b);if(BB*(Q*V-1n)*(V+d)%M===0n&&(Q*(V+d)-1n)%2n!==0n)allowed.push(b)}item.start=seen.get(V);item.period=b-item.start;item.allowed=allowed;found.push(item)}
console.log(JSON.stringify(found));if(found.length!==12||found.filter(o=>o.sameParity).length!==4||found.filter(o=>o.allowed?.length).length!==3)throw Error('core counts');

// Third odd-integer survivor excluded through the two residue branches:
// b=11 mod12 => V mod5=3, 7(V+5)-1=0 mod5;
// b=9 mod12 => V=1+9z, P+1=40(2+21z)(2+3z)/13 =1 mod3.
for(let z=0;z<3;z++)if((40*(2+21*z)*(2+3*z))%3!==13%3)throw Error('P obstruction');
if((7*(3+5)-1)%5!==0)throw Error('Q obstruction');
console.log('Two core families survive these necessary tests');