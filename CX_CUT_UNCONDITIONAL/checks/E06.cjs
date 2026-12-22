'use strict';
// Independent integer checks for the finite constants in the E06 proof.
const assert = require('node:assert/strict');
const slot = 2n * ((3n + (2n ** 2n) ** 2n) ** 2n + 1n);
assert.equal(slot, 724n);
assert.equal(29869n / slot, 41n);
assert(3n ** 4n * 30n ** 9n <= 49n ** 9n);
assert(13n * 41n ** 2n + 4n <= 22000n);
for (let k = 1n; k <= 41n; ++k) {
  assert(44000n * 49n ** k < (slot * k) ** 3n * 30n ** k, 'order ' + k);
}
assert(41n < 64n && 41n < 320n);
console.log('E06 integer checks passed for all 41 cofactors and both thresholds.');
