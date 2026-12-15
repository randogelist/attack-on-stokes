"use strict";

// Exact arithmetic supplement to RAMANUJAN_BKQRH_ZEUS_NSE_B-TIER.txt, §12.
// No packages, network access, files, floating-point zeta values or inputs.
// Number variables are bounded integer indices. All fractions use BigInt.
// Failure of an assertion stops execution before the completion message.

function check(condition, message) {
  if (!condition) throw new Error(message);
}
function gcd(a, b) {
  if (a < 0n) a = -a;
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}
function fraction(a, b = 1n) {
  check(b > 0n, "nonpositive denominator");
  const g = gcd(a, b);
  return [a / g, b / g];
}
function add([a,b], [c,d]) { return fraction(a*d+b*c, b*d); }
function multiply([a,b], [c,d]) { return fraction(a*c, b*d); }
function less([a,b], [c,d]) { return a*d < b*c; }
function opposite([a,b]) { return [-a,b]; }

const fac = [1n];
for (let i=1; i<=400; ++i) fac.push(fac[i-1]*BigInt(i));
function choose(n,k) { return fac[n]/(fac[k]*fac[n-k]); }
// Sum_{j=0}^n binom(n+1,j) B_j = 0 for n>=1. Odd terms above B_1 vanish.
const bern = [[1n,1n],[-1n,2n]];
for (let n=2; n<=386; n+=2) {
  let total = fraction(1n-BigInt(n),2n);
  for (let j=2; j<n; j+=2) {
    total = add(total, multiply([choose(n+1,j),1n],bern[j]));
  }
  bern[n] = multiply(total,[-1n,BigInt(n+1)]);
}
check(bern[2][0] === 1n && bern[2][1] === 6n &&
      bern[4][0] === -1n && bern[4][1] === 30n, "Bernoulli recurrence");

function enclosure(g, x, order) {
  let center = [0n,1n];
  for (let i=1n; i<x; ++i) center = add(center,[1n, i**BigInt(g)]);
  center = add(center,[1n,BigInt(g-1)*x**BigInt(g-1)]);
  center = add(center,[1n,2n*x**BigInt(g)]);
  let last;
  for (let j=2; j<=2*order; j+=2) {
    const multiplier = fraction(fac[g+j-2],fac[g-1]*fac[j]*x**BigInt(g+j-1));
    last = multiply(bern[j],multiplier);
    center = add(center,last);
  }
  const radius = last[0] < 0n ? opposite(last) : last;
  return {center, radius, lo:add(center,opposite(radius)), hi:add(center,radius)};
}

// Consecutive convergents bracketing the center. Containment of the entire
// interval and the determinant are checked independently below.
function neighbors([a,b], bound) {
  let left = [0n,1n], right = [1n,0n];
  while (b !== 0n) {
    const q = a/b;
    const next = [left[0]+q*right[0], left[1]+q*right[1]];
    [left,right] = [right,next];
    if (right[1] > bound) return less(left,right) ? [left,right] : [right,left];
    [a,b] = [b,a%b];
  }
  throw new Error("denominator bound not reached");
}

const limit = 10n**160n;
const expected = [176472n, 53218n, 285455n, 318138n];
const lowerBounds = [167n,126n,226n,251n];
for (let k=1; k<=4; ++k) {
  const g = 2*k+1;
  const first = enclosure(g,193n,193);
  const second = enclosure(g,211n,180);
  check(less(first.lo,second.hi) && less(second.lo,first.hi), "disjoint enclosures");
  const [low,high] = neighbors(first.center,limit);
  const [a,b] = low, [c,d] = high;
  check(b>0n && d>0n && b*c-a*d===1n && b+d>limit, "neighbor test");
  check(b+d > lowerBounds[k-1]*10n**158n, "rounded denominator bound");
  for (const interval of [first,second]) {
    check(less(low,interval.lo) && less(interval.hi,high), "enclosure failed");
    check(less(interval.radius,[1n,10n**350n]), "radius bound");
  }
  const scale = 193n**BigInt(3*k-1)*192n;
  const [num,den] = multiply([scale,1n],first.center);
  const t = num%den;
  const distance = [t < den-t ? t : den-t, den];
  const err = multiply([scale,1n],first.radius);
  check(less(err,distance) && less(err,[1n,10n**20n]), "phase gap");
  check(1000000n*distance[0]/den === expected[k-1], "phase check");
  console.log("zeta("+g+")  "+a+"/"+b+" < zeta < "+c+"/"+d);
  console.log("Any reduced denominator is at least "+(b+d));
}
console.log("PASS. Both enclosures and all four finite denominator exclusions verified.");
