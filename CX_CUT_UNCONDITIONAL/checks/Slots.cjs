'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const text = fs.readFileSync(path.join(__dirname, '../CX_CUT_UNCONDITIONAL/Spine/Sparse.lean'), 'utf8');
const readSlots = JSON.parse(text.match(/def possibleSlots : List ℕ :=\s*(\[[0-9,\s]+\])/u)[1]);
const pair = (a,b) => a < b ? b*b+a : a*a+a+b;
const list = (xs) => xs.reduceRight((n,x)=>1+pair(x,n),0);
const slot = (order,c,b,l) => 2*(pair(order,pair(c,pair(b,l)))+1);
const N=29869, l0=list([0,0]), l1=list([0,0,0]);
assert.equal(l0,2); assert.equal(l1,5);
assert(2*((11*11+11)**2+1)>N);
assert(2*(l1**8+1)>N);
const js=[];
for (let c=3;c<=10;c++) for (const b of [0,1]) {
  const j=slot(0,c,b,l0);
  assert(j<=N);
  js.push(j);
}
js.sort((a,b)=>a-b);
assert.deepEqual(js,readSlots);
const xs=[];
for(let m=1;m<=N;m++) {
  const hits=js.filter(j=>m%j===0);
  assert(hits.length<=1);
  if(hits.length) xs.push([m,hits[0],m/hits[0]]);
}
assert.equal(xs.length,155);
assert.equal(xs[0][0],724);
assert.equal(Math.max(...xs.map(x=>x[2])),41);
assert(xs.every(([m,j,k])=>m===j*k && !(m%2)));
console.log('Possible slots:',js.join(', '));
console.log('Indices in the E06 range:',xs.length,'of',N);
console.log('At most one possible slot divides any such index. Largest cofactor: 41.');
console.log('All other indices:',N-xs.length);
console.log('m,j,k');
for (const x of xs) console.log(x.join(','));
for(let k=1n;k<=41n;++k) assert(16n*788n*5n**k < (724n*k)**3n*3n**k);
console.log('PASS  all 41 local integer comparisons');
