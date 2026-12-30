// Exact finite prefix construction and exhaustive screen for coarse
// translations of a single switched digit fiber of the ternary seed.
// Scope: one common coarse translation per depth, not all spectral moves.
const d=4;
const grid=q=>Array.from({length:q**d},(_,n)=>Array.from({length:d},(_,i)=>Math.floor(n/q**i)%q));
const key=(a,q)=>a.reduce((s,v,i)=>s+v*q**i,0);
const A0=[[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],[2,2,2,2]];
const L0=[[0,0,0,0],[0,1,1,2],[1,0,2,2],[1,2,0,1],[2,2,1,0],[2,1,2,1]];
const G=grid(3),D=grid(2);
const plus=(a,b,q)=>a.map((x,i)=>(x+b[i])%q);
const forbidden=new Set(A0.flatMap(a=>A0.map(b=>key(a.map((x,i)=>(x-b[i]+3)%3),3))));
const allowed=G.map((_,i)=>i).filter(i=>!forbidden.has(i));
const add=(a,b)=>key(plus(G[a],G[b],3),3);
let best=[],nodes=0,counts={};
function dfs(seq,sums,start){
  nodes++; counts[seq.length]=(counts[seq.length]||0)+1;
  if(seq.length>best.length)best=seq.slice();
  for(let j=start;j<allowed.length;j++){
    const t=allowed[j], shifted=sums.map(s=>add(s,t));
    if(shifted.some(x=>forbidden.has(x)))continue;
    dfs([...seq,t],[...new Set([...sums,...shifted])],j);
  }
}
dfs([], [0], 0);
const child=(a,b)=>a.map((x,i)=>2*x+b[i]);
let q=3,A=A0,F=[],stages=[{q,retained:A.length,forbidden:0}];
for(const t0 of best.map(i=>G[i])){
  const t=t0.map(x=>x*(q/3));
  const blocked=new Set([...A,...F].map(a=>key(a,q)));
  if(A.some(a=>blocked.has(key(plus(a,t,q),q))))throw Error('switch not disjoint');
  const nextA=D.flatMap((b,j)=>A.map(a=>child(j===0?plus(a,t,q):a,b)));
  const nextF=F.flatMap(a=>D.map(b=>child(a,b))).concat(A.map(a=>child(a,D[0])));
  q*=2;
  const keys=new Set(nextA.map(a=>key(a,q)));
  if(keys.size!==nextA.length || nextF.some(a=>keys.has(key(a,q))))throw Error('persistent hole violated');
  A=nextA; F=nextF;
  stages.push({q,retained:A.length,forbidden:F.length,coarseMove:t0});
}
// Genuine spectrum coset-breaking finite move using a full tensor axis.
// Base grid in Z_6^4, product with Z_6. Choose different disjoint base
// spectra for y<3 and y>=3. Orthogonality follows by product character
// cancellation; no full 3Z_6^5 coset remains in the selected spectrum.
const L6=L0.flatMap(l=>D.map(u=>l.map((x,i)=>x+3*u[i])));
const L6shift=L6.map(l=>plus(l,[1,0,0,0],6));
const baseLkeys=new Set(L6.map(l=>key(l,6)));
if(L6shift.some(l=>baseLkeys.has(key(l,6))))throw Error('spectra not disjoint');
const L5=Array.from({length:6},(_,y)=>(y<3?L6:L6shift).map(l=>[...l,y])).flat();
const keys5=new Set(L5.map(a=>a.reduce((s,v,i)=>s+v*6**i,0)));
let fullCosets=0;
for(const a of L5){
  const b=a.slice(); b[4]=(b[4]+3)%6;
  if(keys5.has(b.reduce((s,v,i)=>s+v*6**i,0)))fullCosets++;
}
console.log(JSON.stringify({coarseTranslationSearch:{allowed:allowed.length,nodes,counts,maxDepth:best.length,best:best.map(i=>G[i])},stages,
  tensorSpectrum:{dimension:5,modulus:6,spectrumSize:L5.length,pairedAcrossExtraAxis:fullCosets}},null,2));
