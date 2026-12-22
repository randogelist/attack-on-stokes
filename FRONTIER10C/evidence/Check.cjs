'use strict';
// FRONTIER10C. Run with Node.js. No network, external modules or input files.
// Exact finite checks. No evaluation of transcendental functions or infinite limits.
const assert = require('node:assert/strict');
const factorial = [1n];
function fact(n) {
  while (factorial.length <= n) {
    const k = factorial.length;
    factorial.push(factorial[k - 1] * BigInt(k));
  }
  return factorial[n];
}
const key = (prefix) => parseInt('1' + prefix, 2);
const L = (prefix) => fact(key(prefix));
const bin = (i,n) => i.toString(2).padStart(n, '0');
const M = n => fact(2 ** n);
const B = n => fact(2 ** n - 1);

let prefixes = 0, pairs = 0, dyadic = 0;
for (let n = 1; n <= 7; ++n) {
  const size = 2 ** n;
  assert.equal(M(n), BigInt(size)*B(n));
  for (let i = 0; i < size; ++i) {
    const a = bin(i,n), A = L(a);
    assert.equal(key(a), size+i);
    assert(M(n) <= A && A < M(n+1));
    for (const bit of [0,1]) {
      const next = a + bit;
      assert.equal(key(next),2*key(a)+bit);
      // First omitted exponent after removing the leading tail term.
      assert(L(next) >= BigInt(key(a)+1)*A);
    }
    ++prefixes;
    for (let j=i+1; j<size; ++j) {
      const b = bin(j,n), C = L(b);
      // Checks all integer multiples up to 2^n via the largest one.
      assert(C >= BigInt(key(a)+1)*A && C > BigInt(size)*A);
      // Cutting at A+1 instead of M_n reverses which first exponent is smaller.
      assert(A+1n <= C && C < L(a+'0'));
      ++pairs;
    }
  }
  // 0111... and 1000... have a common binary limit 1/2.
  const a = '0'+'1'.repeat(n-1), b = '1'+'0'.repeat(n-1);
  assert.equal(2*(key(a)+1),3*size);
  assert.equal(2*key(b),3*size);
  assert.equal(L(b), BigInt(3*size/2)*L(a));
  ++dyadic;
}
console.log('E01/E02 | prefix intervals and both child exponents at lengths 1..7 |',prefixes);
console.log('E03 | separated prefix pairs and cutoff reversals |',pairs);
console.log('E04 | dyadic boundary exponent identities only |',dyadic);

// Values in the free abelian group on four paths, largest coordinate first.
const vecs = [[]];
for (let i=0;i<4;i++) {
  const prior = vecs.splice(0);
  for (const d of [-2n,-1n,0n,1n,2n]) for (const v of prior) vecs.push([...v,d]);
}
function compare(a,b) {
  for (let j=a.length-1;j>=0;--j) if (a[j]!==b[j]) return a[j] > b[j] ? 1n : -1n;
  return 0n;
}
const plus = (a,b) => a.map((v,i)=>v+b[i]);
const dot = (a,b) => a.reduce((s,v,i)=>s+v*b[i],0n);
let laurent=0, sums=0;
for (const n of [3,4,5]) {
  const labels = ['000','001','010','011'].map(w=>w.padEnd(n,'0'));
  const e=labels.map(L), scores=vecs.map(v=>dot(v,e));
  for (let i=0; i<vecs.length; i++) {
    for (let j=i+1; j<vecs.length; j++) {
      const sign=compare(vecs[j],vecs[i]);
      assert(sign!==0n);
      // At t=1/2 the factor of two per unit of exponent cannot reverse this
      // comparison. The largest l1 difference between our two vectors is 16.
      assert((scores[j]-scores[i])*sign>16n);
      ++laurent;
    }
    const j = (17*i+31)%vecs.length;
    assert.equal(dot(plus(vecs[i],vecs[j]),e),scores[i]+scores[j]);
    ++sums;
  }
}
console.log('E05 | signed Laurent comparisons in [-2,2]^4 at three depths |',laurent);
console.log('E06 | valuation-vector addition on samples only |',sums);

// Sparse integer polynomials in a single variable. All exponents are BigInts.
const poly = (...terms) => new Map(terms);
function put(A,k,v) {
  v+=(A.get(k)??0n);
  if(v===0n) A.delete(k); else A.set(k,v);
}
function sum(...inputs) {
  const C=poly();
  for(const [a,P] of inputs) for(const [k,v] of P) put(C,k,a*v);
  return C;
}
function mul(A,B) {
  const C=poly();
  for(const [i,x] of A) for(const [j,y] of B) put(C,i+j,x*y);
  return C;
}
const one=poly([0n,1n]);
function powers(A,d) {
  const a=[one];
  for(let i=1;i<=d;i++) a.push(mul(a[i-1],A));
  return a;
}
const below = (A,b) => new Map([...A].filter(([i])=>i<b));
const theta = A => new Map([...A].filter(([i])=>i>0n).map(([i,v])=>[i,i*v]));
const shift = (A,d) => new Map([...A].map(([i,v])=>[i+d,v]));
function jet(bits,j=0n) {
  const A=poly();
  for(let n=1;n<=bits.length;n++) {
    const d=L(bits.slice(0,n));
    A.set(d,d**j);
  }
  return A;
}
// P_D(X,Y)=X^D-2YX^(D-1)+3Y^D-5
function expr(X,Y,d) {
  return sum([1n,X[d]],[-2n,mul(Y[1],X[d-1])],[3n,Y[d]],[-5n,one]);
}
function derivative(X,Y,d) {
  const D=BigInt(d);
  return sum([D,X[d-1]],d===1?[0n,one]:[-2n*(D-1n),mul(Y[1],X[d-2])]);
}
function evalScaled(P,b,N) {
  // b^N P(1/b) for deg P <= N
  let z=0n;
  for(const [i,a] of P) { assert(i<=N); z+=a*b**(N-i); }
  return z;
}
let truncations=0, boundary=0, denominators=0, derivatives=0;
for (const n of [2,3,4]) {
  const size=2**n, limit=M(n);
  for (const [prefixX,prefixY] of [['0000','1000'],['0111','1000'],['1010','1111']]) {
    const a=prefixX.slice(0,n), b=prefixY.slice(0,n);
    assert(L(a)<L(b));
    for (const j of [0n,1n,2n]) {
      const X=jet(a,j), Y=jet(b,1n);
      const fullX=powers(X,size-1), fullY=powers(Y,size-1);
      const preX=powers(below(X,limit),size-1), preY=powers(below(Y,limit),size-1);
      for(let d=1;d<size;d++) {
        const D=BigInt(d);
        const H=expr(fullX,fullY,d), T=expr(preX,preY,d);
        assert.deepEqual(below(H,limit),T);
        ++truncations;
        if(n<=3) {
          for(const base of [2n,3n,5n]) {
            const h=base**B(n);
            const x=evalScaled(preX[1],base,B(n)), y=evalScaled(preY[1],base,B(n));
            assert.equal(evalScaled(T,base,D*B(n)),x**D-2n*y*x**(D-1n)+3n*y**D-5n*h**D);
            ++denominators;
          }
        }
        // Below 2 L_a only one omitted X marker can occur. No Y marker can.
        assert(L(b)>=2n*L(a));
        const first=below(sum([1n,H],[-1n,T]),2n*L(a));
        const target=shift(sum([L(a)**j,derivative(preX,preY,d)]),L(a));
        assert.deepEqual(first,target);
        assert.deepEqual(theta(mul(X,Y)),sum([1n,mul(theta(X),Y)],[1n,mul(X,theta(Y))]));
        ++derivatives;
      }
    }
  }
  // Negative control. At degree D=2^n a prefix product can reach M_n.
  const top=poly([B(n),1n]);
  const power=powers(top,size)[size];
  assert.equal(power.get(limit),1n);
  assert.notDeepEqual(below(power,limit),power);
  ++boundary;
}
console.log('E07 | exact polynomial truncations |',truncations,'| strict-bound counterexamples |',boundary);
console.log('E08 | rational denominator clearings only |',denominators);
console.log('E09 | first variation modulo Z^(2 L) and Euler product comparisons |',derivatives);

function prime(p) {
  if (p<2n) return false;
  for(let d=2n;d*d<=p;d++) if (p%d===0n) return false;
  return true;
}
function witness(H,p) {
  if(!prime(p)) return null;
  for(let n=1n;n<p;n++) if((H.get(n)??0n)%p!==0n) return n;
  return null;
}
const G=jet('00'), J=jet('01'), K=jet('10');
const U=sum([1n,powers(G,3)[3]],[-1n,K]);
const V=sum([1n,powers(J,3)[3]],[-1n,K]);
const W=sum([1n,theta(G)],[-2n,G]);
const checks=[
  [U,23n,null],[U,29n,28n],[V,113n,null],[V,127n,124n],[W,29n,24n],
  [G,4n,null],[one,7n,null],[sum([7n,G]),7n,null],[K,5n,null],[sum([1n,G],[-1n,G]),7n,null]
];
assert.equal(U.get(28n),3n);
assert.equal(V.get(124n),3n);
assert.equal(W.get(24n),22n);
for(const [H,p,k] of checks) assert.equal(witness(H,p),k);
for(const w of ['00','01','10','11']) assert.equal(witness(jet(w),7n),w[0]==='0'?2n:6n);
// Rational control outside the supported algebra. It passes the identical
// coefficient check while Z^2 evaluated at 1/3 is rational.
assert.deepEqual(below(G,7n),poly([2n,1n]));
assert.equal(witness(poly([2n,1n]),7n),2n);
console.log('E10 | integer coefficient tests |',checks.length+4,'| rational imitation controls | 1');
console.log('Finite exact checks passed. No infinite conclusion or Lean verification is inferred.');
