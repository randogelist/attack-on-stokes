// Exact Walsh defect-mask trades for the native binary mixed Paley seed.
// Every replacement has support equal to the deleted-row mask, and
// the added rows are tested for exact pairwise orthogonality.
const N=2048;
const A=[0,245,453,304,907,894,1814,2019,1581,1752,1115,1198,183,66,366,411,732,553,1464,1357,881,900,738,535],L=[0,1,2,4,8,16,32,64,128,256,512,1023,1112,1176,1224,1232,1240,1241,1242,1244,1272,1496,1752,1831];
const B=[245,304,907,894,2019,1752,1198,66,366,411,732,553,1464,1357,881,900,738,535,73,575,772,1042,1189,1495],M=[1,2,4,16,32,64,128,1112,1224,1232,1240,1241,1242,1244,1272,1496,1752,1831,247,1127,1135,1391,1647,1936];
function fwht(X){let v=new Int16Array(N);for(const x of X)v[x]=1;
  for(let h=1;h<N;h*=2)for(let i=0;i<N;i+=h*2)for(let j=i;j<i+h;j++){
    let a=v[j],b=v[j+h];v[j]=a+b;v[j+h]=a-b;}return v}
function pop(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);
  return (((x+(x>>>4))&0x0F0F0F0F)*0x01010101)>>>24}
const Z=x=>Uint8Array.from(fwht(x),(w,i)=>+(i!==0&&w===0));
function trades(X,allowed,forbidden=new Set(),maxSize=6){
  let group=new Map(),cnt={};const old=new Set(X);
  for(let x=0;x<N;x++){let mask=0;for(let i=0;i<24;i++)if(!allowed[x^X[i]])mask|=1<<i;
    let k=pop(mask);cnt[k]=(cnt[k]||0)+1;
    if(old.has(x)||forbidden.has(x)||k>maxSize||k===0)continue;
    if(!group.has(mask))group.set(mask,[]);group.get(mask).push(x);}
  let all=[];for(const [mask,C] of group){let k=pop(mask);if(C.length<k)continue;
    function dfs(S,T){if(S.length===k){all.push({mask,newSites:S,sites:X.filter((_,i)=>!(mask>>i&1)).concat(S)});return}
      while(S.length+T.length>=k){let a=T.shift();dfs([...S,a],T.filter(b=>allowed[a^b]));}}dfs([],C.slice());}
  return {cnt,all}}
function isSpectral(X,Y){const f=fwht(Y);return X.every((p,i)=>X.every((q,j)=>i===j||!f[p^q]))}
const ta=trades(A,Z(L)),tl=trades(L,Z(A));let nRect=0;
for(const y of tl.all){let z=Z(y.sites);for(const x of ta.all)if(x.sites.every((p,i)=>x.sites.every((q,j)=>i===j||z[p^q])))nRect++}
for(const X of [A,B])for(const Y of [L,M])if(!isSpectral(X,Y))throw Error("bad rectangle");
const stab=X=>Array.from({length:N},(_,i)=>i).filter(t=>X.every(a=>X.includes(a^t)));
function quad(X){let m=new Map();for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++){let v=X[i]^X[j];m.set(v,(m.get(v)||0)+1)}return [...m.values()].reduce((s,c)=>s+c*(c-1)/2,0)/3}
let seed=20261225;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)|0;return (seed>>>0)/4294967296}
// Global compatibility, not merely adjacent rectangles. Each spectrum
// must be orthogonal on every earlier carrier, including the new one.
let best=[],bestF=0;
for(let trial=0;trial<20;trial++){
  let a=B.slice(),l=M.slice(),path=[{a,l}],forbidden=new Set(),specForbidden=new Set(),zeros=Z(a);
  for(let stage=0;stage<100;stage++){
    let options=trades(a,Z(l),forbidden).all,next=null;
    for(let jj=0;jj<Math.min(30,options.length);jj++){
      let ii=Math.floor(rnd()*options.length),o=options.splice(ii,1)[0],c=o.sites,zc=Z(c),z=Uint8Array.from(zeros,(v,i)=>v&zc[i]);
      let spec=trades(l,z,specForbidden).all;
      if(spec.length){next={c,m:spec[Math.floor(rnd()*spec.length)].sites,z};break}
    }
    if(!next)break;
    for(const x of a)if(!next.c.includes(x))forbidden.add(x);
    for(const y of l)if(!next.m.includes(y))specForbidden.add(y);
    a=next.c;l=next.m;zeros=next.z;path.push({a,l});
  }
  if(path.length>best.length){best=path;bestF=forbidden.size;}
}
// Independently verify global compatibility and permanent deletions.
let erased=new Set();
for(let i=0;i<best.length;i++){
  if(i)for(const a of best[i-1].a)if(!best[i].a.includes(a))erased.add(a);
  if(best[i].a.some(a=>erased.has(a)))throw Error("reentry");
  for(let j=0;j<=i;j++)if(!isSpectral(best[j].a,best[i].l))throw Error("global spectrum failure");
}
console.log(JSON.stringify({defectA:ta.cnt,defectL:tl.cnt,tradesA:ta.all.length,tradesL:tl.all.length,compatible:nRect,
  stabilizers:[stab(A),stab(B),stab(L),stab(M)],quadruples:[quad(A),quad(B),quad(L),quad(M)],
  globalDepth:best.length-1,permanentDeletions:bestF,globalPath:best}));
