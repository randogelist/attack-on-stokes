'use strict';
// Finite tests for the PreFix bounded-input bridge. No Lean execution.
const assert = require('node:assert/strict');
function prime(p) {
  if (!Number.isInteger(p) || p < 2) return false;
  for (let d=2; d*d<=p; d++) if (p % d === 0) return false;
  return true;
}
function gate(read,p) {
  if (!prime(p)) return false;
  for (let m=1;m<p;m++) {
    const [u,v] = read(m);
    if(u % p && v % p) return true;
  }
  return false;
}
function marker(w,n) {
  let a = 1, k = parseInt('1'+w.slice(0,n),2);
  for (let j=2;j<=k;j++) {
    a *= j;
    if (a>=1000) break;
  }
  return a;
}
let tests=0, passed=0, seven=0, controls=0;
for(let i=0;i<256;i++){
  const w=i.toString(2).padStart(8,'0');
  // The omitted ninth and later depths are outside every tested window.
  const markers=new Set(Array.from({length:8},(_,j)=>marker(w,j+1)));
  const f=m=>[Number(markers.has(m)),1];
  for(let p=0;p<=61;p++){
    let reads=0;
    const clipped=m=>{assert(m>0&&m<p);reads++;return f(m);};
    const b=gate(clipped,p);
    const expected=prime(p) && marker(w,1)<p;
    assert.equal(b,expected);
    assert.equal(reads,prime(p)?Math.min(marker(w,1),p-1):0);
    tests++;passed+=Number(b);
    if (p===7) {assert(b);seven++;}
  }
}
for (const p of [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]){
  for (const [m,u,v,expect] of [[0,1,1,false],[p,1,1,false],[p+1,1,1,false],
        [p-1,1,1,true],[1,1,p,false],[1,p,1,false],[1,-1,1,true]]) {
    assert.equal(gate(j=>j===m?[u,v]:[0,1],p),expect);
    controls++;
  }
}
console.log('PreFix | clipped reads | '+tests+' cases | '+passed+' acceptances');
console.log('PreFix | p=7 | '+seven+' of 256 eight-bit prefixes accepted at degree 2 or 6');
console.log('PreFix | endpoint and rational-unit controls | '+controls+' passed');
console.log('Only finite inputs and test behavior were checked.');
