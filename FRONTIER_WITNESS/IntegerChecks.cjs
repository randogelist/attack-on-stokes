'use strict'
// FRONTIER_PRIME | Exact finite witness. No imports, search or floating-point tests.
// The companion note explains how the integer checks imply the Gram bounds.
// Each row gives the integer k in p = 1 + k*18480^2, then five witnesses
// in the order 2,3,5,7,11. All following proof checks use BigInt arithmetic.
const data = [
  [3296834n, 19n, 3n, 2n, 2n, 2n],
  [3442795n, 17n, 2n, 2n, 3n, 2n],
  [3595217n, 13n, 2n, 3n, 2n, 2n],
  [3754387n, 17n, 3n, 3n, 2n, 2n],
  [3920615n, 19n, 2n, 2n, 3n, 2n],
  [4094193n, 29n, 3n, 2n, 2n, 2n],
  [4275457n, 13n, 2n, 2n, 2n, 2n],
  [4464764n, 19n, 2n, 2n, 3n, 2n],
  [4662424n, 17n, 3n, 2n, 2n, 2n],
  [4868849n, 13n, 3n, 2n, 2n, 2n],
  [5084405n, 13n, 2n, 2n, 2n, 2n],
  [5309518n, 17n, 2n, 2n, 2n, 2n],
  [5544591n, 19n, 2n, 2n, 2n, 2n],
  [5790068n, 13n, 2n, 2n, 2n, 2n],
  [6046422n, 19n, 3n, 3n, 2n, 2n],
  [6314107n, 13n, 2n, 3n, 2n, 2n]
]
const factors = [2n,3n,5n,7n,11n]
const q = 18480n**2n, N = 16384n, d = 16n
function check(value, msg) { if (!value) throw new Error(msg) }
function gcd(a,b) { while (b !== 0n) [a,b]=[b,a%b]; return a<0n ? -a:a }
function pow(a,n,p) {
  let z=1n
  while(n>0n) {
    if(n%2n===1n) z=z*a%p
    a=(a*a)%p
    n/=2n
  }
  return z
}
check(q===2n**8n * (3n*5n*7n*11n)**2n, 'factorization')
check(BigInt(data.length)===d && N%d===0n,'dimension')
let count=0n, prev=1n
for(const [i,[k,...witness]] of data.entries()) {
  const j=BigInt(i), n=q*k, p=n+1n, e=50n*N+j*(N/d)
  check(p>prev && p<q*q && p%q===1n,'size or progression '+i)
  prev=p
  // Ordering by the exact fractional part of log_2 p.
  const power=p**N
  check((1n<<e)<power && power<=(1n<<(e+1n)),'cell '+i)
  // Every prime divisor s of p satisfies q | s-1. Thus p < q^2 proves primality.
  for(const [idx,l] of factors.entries()) {
    const a=witness[idx]
    check(pow(a,n,p)===1n && gcd(pow(a,n/l,p)-1n,p)===1n,'primality '+i)
  }
  let u=n
  while(u%2n===0n) u/=2n
  check(pow(2n,u,p)!==1n,'even order '+i)
  for(let m=2n;m<=1024n;m+=2n) {
    check(pow(2n,p,m*p+1n)!==1n,'successor '+i+' '+m)
    count++
  }
  console.log('j='+j+'  p='+p+'  k='+k)
}
check(count===8192n,'candidate count')
// log 2 > 56/81. The temporal separation exceeds 1/24.
check(56n*(N/d-1n)*24n>81n*N,'log spacing')
// b = pi*(d-1)/(2N) < a/c by pi < 22/7. exp(b) <= c/(c-a).
const a=22n*(d-1n), c=14n*N
check(2n*a<c,'positive lower bound')
check(1000n*(c-2n*a)**2n>997n*(c-a)**2n,'Fourier lower')
check(1000n*c*c<1003n*(c-a)**2n,'Fourier upper')
// Determinant lower bound is 1/(2^320 * 3^100) > 2^-479.
check(3n**100n<2n**159n,'jet determinant exponent')
console.log('PASS | 16 distinct prime roots, 8192 successor exclusions, all exact cell and rational bounds.')
