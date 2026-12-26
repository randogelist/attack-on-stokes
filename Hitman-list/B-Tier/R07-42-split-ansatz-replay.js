// Hitman #42 R7, exact bounded core split-ansatz replay, not root proof.
// Node JS; no dependencies. Both ordered cores A,B in [2,100000];
// odd primes p <=199, p coprime to A B sigma(A) sigma(B).
const N=100000,sig=new Uint32Array(N+1);
for(let d=1;d<=N;d++)for(let m=d;m<=N;m+=d)sig[m]+=d;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function key(a,b){let g=gcd(a,b);return (a/g)+"/"+(b/g)}
let mp=new Map;
for(let a=2;a<=N;a++){let k=key(a,sig[a]);if(!mp.has(k))mp.set(k,[]);mp.get(k).push(a)}
let primes=[];for(let p=3;p<=199;p+=2)if(primes.every(q=>p%q))primes.push(p);
function sqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
let hits=[],count=0;
for(const p of primes)for(let A=2;A<=N;A++){
 let s=sig[A];if(A%p===0||s%p===0)continue;
 let u=p*s-(p-1)*A,v=(p-1)*s;if(u<=0)continue;
 for(const B of mp.get(key(u,v))??[]){
  let t=sig[B];if(B%p===0||t%p===0)continue;count++;
  let disc=BigInt(s)**2n*BigInt(B-A)**2n+4n*BigInt(p-1)*BigInt(s)*BigInt(A)**2n,d=sqrt(disc);
  if(d*d===disc)hits.push({p,A,B,s,t,d:d.toString()});
 }
}
console.log({count,hits});
if(count!==27609||hits.length!==6)throw Error("unexpected search count");
const feasible=hits.filter(z=>z.A%2||z.B%2);
if(feasible.length!==2)throw Error("unexpected parity count");
for(const z of [{p:29,A:117,B:132,s:182,t:336,G:5096,L1:54,K1:-1,L2:39,K2:1,expectedPeriod:336,expectedDivisors:24},{p:13,A:84,B:51,s:224,t:72,G:2688,L1:9,K1:-1,L2:42,K2:1,expectedPeriod:384,expectedDivisors:32}]){
 if(!feasible.some(h=>h.p===z.p&&h.A===z.A&&h.B===z.B))throw Error("missing core");
 let c=BigInt((z.p-1)*z.A),G=BigInt(z.G);
 if(G*BigInt(z.L1*z.L2)!==c*c||
 G*BigInt(z.L1*z.K2+z.L2*z.K1)!==BigInt((z.p-1)*z.s*(z.B-z.A))||
 G*BigInt(z.K1*z.K2)!==-BigInt((z.p-1)*z.s))throw Error("factor mismatch");
 let mod=BigInt(2*z.s*z.t),v=1n,us=[];
 do{us.push(v);v=v*BigInt(z.p)%mod}while(v!==1n&&us.length<1000000);
 let ds=[];for(let f=1;f<=z.G;f++)if(z.G%f===0)ds.push(f);
 let acc=0;
 for(let f of ds)for(let U of us){
  let Xn=(BigInt(f*z.L1)+c)*U+BigInt(f*z.K1),Yn=(BigInt((z.G/f)*z.L2)+c)*U+BigInt((z.G/f)*z.K2);
  if(Xn%BigInt(2*z.s)!==0n||Yn%BigInt(2*z.s)!==0n)continue;
  let X=Xn/BigInt(z.s),Y=Yn/BigInt(z.s);
  if(BigInt(z.s)*X*Y%BigInt(2*z.t)===0n)acc++;
 }
 console.log({p:z.p,period:us.length,divisors:ds.length,passing:acc});
 if(v!==1n||us.length!==z.expectedPeriod||ds.length!==z.expectedDivisors||acc!==0)throw Error("period result mismatch");
}
