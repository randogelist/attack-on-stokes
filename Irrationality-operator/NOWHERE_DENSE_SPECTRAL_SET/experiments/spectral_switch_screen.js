// Exact (integer cyclotomic) screening of finite spectrum switches.
// Matolcsi's six-point seed in Z_3^4; refine once at k=2.
// Not a search over all possible spectra or all refinement schedules.
const A = [[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],[2,2,2,2]];
const L = [[0,0,0,0],[0,1,1,2],[1,0,2,2],[1,2,0,1],[2,2,1,0],[2,1,2,1]];
const d = 4;
const grid = q => Array.from({length:q**d}, (_,n) =>
  Array.from({length:d}, (_,i) => Math.floor(n/q**i)%q));
const key = (a,q) => a.reduce((s,v,i) => s+v*q**i,0);
const dot = (a,b) => a.reduce((s,v,i) => s+v*b[i],0);
const diff = (a,b,q) => key(a.map((x,i)=>(x-b[i]+q)%q),q);
const G3=grid(3), G6=grid(6), D=grid(2);
const L6=L.flatMap(l=>D.map(u=>l.map((x,i)=>x+3*u[i])));
const L6set=new Set(L6.map(x=>key(x,6)));
const roots6=[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]];
const histogram={};
let minAll=96, minExamples=[];
for(const t of G3.slice(1)){
  // Change exactly one digit fiber by translation modulo 3.
  const A6=D.flatMap((b,j)=>A.map(a=>
    a.map((x,i)=>2*((x+(j===0?t[i]:0))%3)+b[i])));
  const zeros=G6.map(g=>{
    let x=0,y=0;
    for(const a of A6){const [s,t]=roots6[dot(g,a)%6];x+=s;y+=t}
    return x===0&&y===0;
  });
  if(!L6.every((a,i)=>L6.every((b,j)=>i===j||zeros[diff(a,b,6)])))
    throw Error('spectral check failed');
  let minimum=96;
  for(const z of G6){
    if(L6set.has(key(z,6)))continue;
    const conflicts=L6.reduce((s,b)=>s+(!zeros[diff(z,b,6)]),0);
    minimum=Math.min(minimum,conflicts);
  }
  histogram[minimum]=(histogram[minimum]||0)+1;
  if(minimum<minAll){minAll=minimum;minExamples=[]}
  if(minimum===minAll)minExamples.push(t);
}
// At q=3, enumerate all size-six spectra containing 0.
const zero3=G3.map(g=>{
  const c=[0,0,0];for(const a of A)c[dot(g,a)%3]++;
  return c[0]===c[1]&&c[1]===c[2];
});
const edge=(a,b)=>zero3[diff(a,b,3)];
const spectra=[];
function dfs(S,T){
  if(S.length===6){spectra.push(S.map(i=>G3[i]));return}
  while(S.length+T.length>=6){
    const i=T.shift();dfs([...S,i],T.filter(j=>edge(G3[i],G3[j])));
  }
}
dfs([0],G3.map((_,i)=>i).filter(i=>i>0&&edge(G3[0],G3[i])));
const Lkey=L.map(a=>key(a,3)).sort((a,b)=>a-b).join(',');
let paritySplitCandidates=0;
for(const S of spectra)for(const t of G3){
  const T=S.map(a=>a.map((x,i)=>(x+t[i])%3));
  if(T.map(a=>key(a,3)).sort((a,b)=>a-b).join(',')===Lkey)continue;
  for(let i=0;i<4;i++)
    if(L.every(l=>T.every(r=>l[i]===r[i]||edge(l,r))))
      paritySplitCandidates++;
}
console.log(JSON.stringify({singleFiberTranslations:80,allCertifiedFinitePairs:true,
  minimumConflictHistogram:histogram,minimumConflicts:minAll,minExamples,
  anchoredBaseSpectra:spectra.length,paritySplitCandidates},null,2));
