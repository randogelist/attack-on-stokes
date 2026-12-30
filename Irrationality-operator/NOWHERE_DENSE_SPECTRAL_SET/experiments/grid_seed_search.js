// Exact arithmetic finite refinement screen of the Matolcsi 6-point seed.
// Run: node grid_seed_search.js
// This is a sample of 56 deletion sets, not an exhaustive search.
// Root-of-unity values represented in Z[zeta_6] with zeta_6^2=zeta_6-1.
const d=4,q=6,N=q**d;
const base=[[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],[2,2,2,2]];
const baseL=[[0,0,0,0],[0,1,1,2],[1,0,2,2],[1,2,0,1],[2,2,1,0],[2,1,2,1]];
const bits=Array.from({length:16},(_,i)=>Array.from({length:d},(_,j)=>(i>>j)&1));
const A=base.flatMap(a=>bits.map(b=>a.map((v,j)=>2*v+b[j])));
const L=baseL.flatMap(a=>bits.map(b=>a.map((v,j)=>v+3*b[j])));
const G=Array.from({length:N},(_,x)=>Array.from({length:d},(_,i)=>Math.floor(x/q**i)%q));
const enc=a=>a.reduce((s,v,i)=>s+v*q**i,0);
const re=[1,0,-1,-1,0,1], im=[0,1,1,0,-1,-1];
const table=G.map(f=>Int8Array.from(A.map(a=>a.reduce((s,v,j)=>s+v*f[j],0)%6)));
const F=table.map(row=>{let u=0,v=0;for(const z of row){u+=re[z];v+=im[z]}return [u,v]});
const parentPass=L.every((a,i)=>L.slice(0,i).every(b=>{const [u,v]=F[enc(a.map((x,j)=>(x-b[j]+q)%q))];return u===0&&v===0}));
let rng=12345; const rand=()=>{rng=(Math.imul(rng,1664525)+1013904223)|0;return (rng>>>0)/4294967296};
let samples=[];
for(let i=0;i<16;i++) samples.push(base.map((_,j)=>16*j+i));
for(let i=0;i<40;i++){let s=new Set();while(s.size<6)s.add(Math.floor(rand()*96));samples.push([...s]);}
let best=null,maxUB=0,minUB=999,passes=0;
for(let t=0;t<samples.length;t++){
 const deletion=samples[t],z=new Uint8Array(N);
 for(let f=1;f<N;f++){let [u,v]=F[f];for(let j of deletion){let a=table[f][j];u-=re[a];v-=im[a]}if(!u&&!v)z[f]=1}
 const vs=[];for(let i=1;i<N;i++)if(z[i])vs.push(i);
 const adj=(a,b)=>{if(a===b)return false;const x=G[a],y=G[b];return !!z[enc(x.map((v,j)=>(v-y[j]+q)%q))]};
 // Any spectrum can be shifted to contain zero. Other vertices
 // are Fourier zero differences, and must form a clique.
 // A proper coloring of the induced graph is an upper bound.
 const degree=vs.map(a=>[a,vs.reduce((s,b)=>s+(adj(a,b)?1:0),0)]).sort((a,b)=>b[1]-a[1]);
 const colors=[];for(const [a] of degree){let k=colors.findIndex(c=>c.every(b=>!adj(a,b)));if(k<0)colors.push([a]);else colors[k].push(a);}
 const ub=1+colors.length;
 maxUB=Math.max(maxUB,ub);minUB=Math.min(minUB,ub);if(ub>=90)passes++;
 if(!best||ub>best.ub)best={ub,z:vs.length,deletion,kind:t<16?"uniform":"random"};
}
console.log(JSON.stringify({parentSites:A.length,parentSpectrum:L.length,parentExactSpectral:parentPass,childSites:90,samples:samples.length,uniform:16,random:40,cliqueUpperBoundMin:minUB,cliqueUpperBoundMax:maxUB,notRuledOut:passes,best},null,2));
