"use strict";
// Node.js, no dependencies. Finite necessary conditions for a least bad Collatz start.
// This script never classifies an infinite orbit as nonterminating.
const assert = require("node:assert/strict");
const K = 31, L = 16, W = 13;
const H = n => n % 2 ? (3*n+1)/2 : n/2;
for (let m=1; m<25; m++) {
  let x=m;
  for(let j=0; j<500 && x!==1; j++) x=H(x);
  assert.equal(x,1);
}
const p2=Array.from({length:54}, (_,j)=>2**j);
const p3=Array.from({length:32}, (_,j)=>Number(3n**BigInt(j)));
const bitCost=p3.map(v=>(BigInt(v)-1n).toString(2).length);
bitCost[0]=0;
const powers=Array.from({length:32}, (_,j)=>1.5**j);
const binary=new Array(K+1).fill(0);
// Parameters r and k are remaining allowed odd steps and remaining binary exponent.
// A witness needs 3^r <= 2^k at exit. Only double and the permitted odd inverse.
function smaller(m,y,k,r,l) {
  if(y<m && bitCost[r]<=k) return true;
  if(l===0 || k===0 || r===0) return false;
  const h=Math.min(l,k,r);
  // Even h successive odd inverses can only get as low as (y+1)(2/3)^h - 1.
  if(y+1>=(m+2)*powers[h]) return false;
  if(bitCost[r-h]>k-h) return false;
  if(y%3===2 && smaller(m,(2*y-1)/3,k-1,r-1,l-1)) return true;
  return smaller(m,2*y,k-1,r,l-1);
}
function visit(m,y,k,r) {
  // m is the least value >=25 in its binary class. For m+2^k t,
  // the endpoint is y+3^r t. Thus each retained witness lifts integrally.
  if(smaller(m,y,k,r,L)) return;
  binary[k]++;
  if(k===K) return;
  visit(m,H(y),k+1,r+y%2);
  const z=y+p3[r];
  visit(m+p2[k],H(z),k+1,r+z%2);
}
visit(25,25,0,0);
assert.equal(binary[20],15873);
assert.equal(binary[31],13208452);
function ternaryWitness(m,y,l,w,maxW) {
  if(y<m && p2[l]<=p3[w]) return true;
  if(w===maxW || p2[l+maxW-w]>p3[maxW]) return false;
  const h=maxW-w;
  if(y+1>=(m+2)*powers[h]) return false;
  if(y%3===2 && ternaryWitness(m,(2*y-1)/3,l+1,w+1,maxW)) return true;
  return ternaryWitness(m,2*y,l+1,w,maxW);
}
function countTernary(maxW) {
  let count=0;
  for(let m=1;m<=p3[maxW];m++) if(!ternaryWitness(m,m,0,0,maxW)) count++;
  return count;
}
assert.equal(countTernary(9),10538);
const tri=countTernary(W);
assert.equal(tri,850656);
const top=BigInt(binary[K])*BigInt(tri);
const bottom=(2n**BigInt(K))*(3n**BigInt(W));
console.log(JSON.stringify({K,L,W,binary,ternary:tri,denominator3:p3[W],
  possibleClasses:top.toString(),modulus:bottom.toString(),percent:100*Number(top)/Number(bottom)},null,2));
// The binary DFS uses at most 31 odd steps. Its forward endpoints are bounded
// by (2^31+25)*(3/2)^31 < 2^50. Products inside H stay below 2^52.
// Before doubling any inverse branch, the size test gives y < (m+2)*(3/2)^16.
// The ternary search has l<=21. The integer operations are exact.
// powers[h] is dyadic. For the size tests h<=16, (m+1)*3^h may exceed 2^53.
// Each size comparison uses m+2 in place of m+1, an extra margin >=1. The
// rounded threshold is <2^41, so the rounding error is <0.001.
