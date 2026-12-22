'use strict';
// Exact scalar inequalities used in the unrestricted E07 argument.
const assert = require('node:assert/strict');
assert(4n*400n*91n > 374n**2n);                         // angular quadratic
assert(8400n*169n*20n**2n <= 729n*883n**2n);           // near the leftmost point
assert(84n*(1n+86n*3n) <= 87n**2n*3n);               // complementary arc
assert(5n**12n >= 10440n * 2n**12n);                    // e^12 lower bound
assert(883n*100n <= 282n*314n);                         // 883/10 + 2π/10 ≤ 2π(71/5)
assert(13n*71n < 42n*22n);                              // exact filter budget
assert(16n*693147181n*2n**16n + (3n**10n-2n**16n)*10n**9n <= 11n*10n**9n*2n**16n);
assert(6n*693147180n >= 4n*10n**9n);
console.log('E07 scalar comparisons passed.');
