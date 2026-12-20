"use strict";
// Integer certificate of the finite prefix, independent of RH.
// Only integer indices and exact powers of two use Number arithmetic.
function prefixCheck() {
function assert(ok,msg="invalid arithmetic bound"){if(!ok) throw new Error(msg);}
const N = 2 ** 20, S = 1n << 48n, K = 16n;
// S*log((1+z)/(1-z)), z=u/v in [0,1/3]. Summed lower floors.
// 2*S*z^(2K+1)/((2K+1)*(1-z^2)) < 1.
assert(18n*S < 8n*(2n*K+1n)*3n**(2n*K+1n));
function lower(u, v) {
  assert(0n <= u && 3n*u <= v);
  const a=u*u, b=v*v;
  let num=2n*S*u, den=v, sum=0n;
  for (let j=1n; j<2n*K; j+=2n) {
    sum += num/(j*den);
    num *= a;
    den *= b;
  }
  return sum;
}
const lower2=lower(1n,3n);
const composite=new Uint8Array(N+1);
const logs=new BigUint64Array(N+1);
let primes=0;
for(let p=2;p<=N;p++) {
  if(composite[p])continue;
  primes++;
  for(let j=p*p;j<=N;j+=p)composite[j]=1;
  const e=31-Math.clz32(p), power=2**e;
  assert(power<=p && p<2*power && e<=20);
  const a=BigInt(e)*lower2+lower(BigInt(p-power),BigInt(p+power));
  assert(0n<a && a<1n<<64n);
  logs[p]=a;
}
function stream() {
  let m=0, theta=0n, value=0n;
  return function prefix(n) {
    assert(m<=n && n<=N);
    while(m<n) {
      value += theta;
      theta += logs[++m];
    }
    return value;
  };
}
const prefix=stream();
const fourths=new Set(); for(let m=1;m<=32;m++)fourths.add(m**4);
let m5Fails=false;
let peak=0n, at=0, peak4=0n, at4=0;
for(let n=1;n<=N;n++){
  const x=BigInt(n);
  const t=prefix(n);
  if(n===625) {
    // At m=5 compare 8 log C(625) with 5^10 log(29/25).
    const upperLogC=t+(K+1n)*21n*x*x;
    m5Fails=(8n*upperLogC < 5n**10n*lower(4n,54n));
    assert(m5Fails,"comparison did not fail at m=5");
  }
  const d=S*x*x/2n-t;
  if(d<=0n)continue;
  const den=S*S*x*x*x;
  const upper=(d*d*1000000000n+den-1n)/den;
  if(upper>peak){peak=upper;at=n;}
  if(upper>peak4 && fourths.has(n)){peak4=upper;at4=n;}
}
assert(peak<921n*921n*1000n,"uniform 0.921 bound failed");
assert(peak4<917n*917n*1000n,"fourth-power 0.917 bound failed");
return {N,primes,m5Fails,upperScaled:String(peak),at,upperScaledFourth:String(peak4),at4};
}

// Run with a modern JavaScript runtime. Exact integers only.

function gcd(x,y) {
  while (y !== 0n) [x,y]=[y,x%y];
  return x;
}
function assertEqual(a,b,msg){ if(a!==b) throw new Error(msg); }
function productCheck() {
  const N=256, bad=new Uint8Array(N+1), primes=[];
  for (let p=2;p<=N;p++) {
    if (bad[p]) continue;
    primes.push(p);
    for(let i=p*p;i<=N;i+=p)bad[i]=1;
  }
  let primorial=1n, lcm=1n, primeProduct=1n, lcmProduct=1n;
  const cases=[];
  for(let n=1;n<=N;n++){
    primeProduct*=primorial;
    lcmProduct*=lcm;
    let direct=1n, powers=1n;
    for(const p of primes) {
      if(p>=n)break;
      direct*=BigInt(p)**BigInt(n-p);
      for(let pk=p;pk<n;pk*=p)powers*=BigInt(p)**BigInt(n-pk);
    }
    assertEqual(direct,primeProduct,"prime prefixes "+n);
    assertEqual(powers,lcmProduct,"power prefixes "+n);
    assertEqual(lcmProduct%primeProduct,0n,"divisibility "+n);
    for(let m=1n; m<=4n; m++) {
      if(m**4n!==BigInt(n))continue;
      const A=2n*m*m, t=m**10n;
      const lhs=(A+1n)**t, rhs=A**t*primeProduct;
      const works=b=>lhs<=rhs*b**(m**6n);
      let b=1n;while(!works(b)){b++;if(b>100n)throw new Error("comparison check");}
      assertEqual(works(b),true,"chosen b");
      if(b>1n)assertEqual(works(b-1n),false,"previous b");
      cases.push([Number(m),n,Number(b)]);
    }
    if(n>=2&&!bad[n])primorial*=BigInt(n);
    lcm=lcm/gcd(lcm,BigInt(n))*BigInt(n);
  }
  return {prefixChecks:N,columns:["m","N","least b at this m"],cases};
}

function validate(){
  const data=prefixCheck();
  const exact=productCheck();
  if (data.primes!==82025 || data.at!==613 || data.at4!==625) throw Error("prefix mismatch");
  assertEqual(exact.cases.map(row=>row[2]).join(","),"2,2,3,3","least bases");
  // For X >= 2^20 the only powers needed at the endpoint of the decreasing bound.
  const X=2n**20n;
  if (102n**3n<X || 16n**5n<X || 8n**7n<X) throw Error("root estimates");
  // Denominator 300*2^30 clears 2/3, 1/20, 7/50, 7/5 and all powers of 2.
  const d=300n*2n**30n;
  const numerator=2n*d/3n+d/20n+7n*d/(50n*32n)+16n*d/X+4n*d/(2n**30n)
        +7n*198n*d/(5n*1024n);
  if (1000n*numerator >=992n*d) throw Error("large-X constant");
  if (917n*3n*36n>=1000n*(3n*36n-8n) || 992n*3n*1024n>=1000n*(3n*1024n-8n))
    throw Error("cubic logarithm comparison");
  return {prefix:data,smallProducts:exact,tailConstantUnder:"0.992",result:"PASS"};
}
console.log(JSON.stringify(validate(),null,2));
