// Replay the integer inequality FiniteWeights from M149Proof/Weights.lean.
// All sieve addresses are below 13 million. All weights are exact BigInts.
'use strict';
const assert = require('node:assert/strict');

const nMax = 255, qMax = 99, tMax = 2 * nMax * nMax;
const composite = new Uint8Array(qMax * tMax + 2);
for (let p = 2; p * p < composite.length; ++p) {
  if (composite[p]) continue;
  for (let k = p * p; k < composite.length; k += p) composite[k] = 1;
}

// At T, sum (a_j + extra) * (T - j) over j <= T with q*j+1 prime.
// The slope is the sum of coefficients. Its first moment is sum j*(a_j + extra).
function weights(q) {
  const values = new Map(), needed = new Set();
  for (let n = q + 1; n <= nMax; ++n) {
    needed.add(2 * n * n);
    needed.add(n * (n + q));
  }
  let slope = 0n, moment = 0n, count = 0n, indices = 0n;
  for (let j = 1; j <= tMax; ++j) {
    const p = q * j + 1;
    if (!composite[p]) {
      const a = BigInt((BigInt(p) ** 8n).toString(2).length - 1);
      slope += a;
      moment += BigInt(j) * a;
      count++;
      indices += BigInt(j);
    }
    if (needed.has(j)) {
      const lo = BigInt(j) * slope - moment;
      values.set(j, { lo, hi: lo + BigInt(j) * count - indices });
    }
  }
  assert.equal(values.size, needed.size);
  return values;
}

let total = 0, matched = 0, least, pair;
for (let q = 2; q <= qMax; ++q) {
  const w = weights(q);
  for (let n = q + 1; n <= nMax; ++n) {
    const gap = 4n * w.get(n * (n + q)).lo - w.get(2 * n * n).hi;
    assert.ok(gap >= 0n, 'failed at q=' + q + ', n=' + n);
    if (least === undefined || gap < least) {
      least = gap;
      pair = [q, n];
    }
    ++total;
    if ((q + n) % 2 === 0) ++matched;
  }
}
assert.equal(total, 20041);
assert.equal(matched, 9996);
console.log({ total, matched, least, pair });
