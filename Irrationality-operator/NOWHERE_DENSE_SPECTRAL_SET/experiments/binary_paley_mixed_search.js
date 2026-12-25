// Exact binary Paley--Hadamard mixed-slice search and verification.
// A Paley order-12 matrix over F_11 gives a rank-10 binary spectral
// pair. Translate the 12-point carrier disjointly and try signed
// paired-slice masks over the union. All Walsh tests are integer.
const p=11,N=12;
const squares=new Set(Array.from({length:p-1},(_,i)=>(i+1)**2%p));
const H=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>
  i===0||j===0?1:i===j?-1:squares.has((j-i+p)%p)?1:-1));
for(let i=0;i<N;i++)for(let j=0;j<N;j++)
  if(H[i].reduce((s,v,k)=>s+v*H[j][k],0)!==(i===j?N:0))throw Error("bad Paley H");
const cols=H[0].map((_,j)=>H.reduce((s,row,i)=>s|((row[j]===-1?1:0)<<i),0));
let basis=[],span=new Map([[0,0]]);
for(const c of cols){if(span.has(c))continue;const b=1<<basis.length;
  for(const [v,u] of [...span])span.set(v^c,u^b);basis.push(c);}
const d=basis.length,L=cols.map(c=>span.get(c)),A=H.map((_,i)=>basis.reduce((s,c,k)=>s|(((c>>i)&1)<<k),0));
const M=1<<d;
const par=v=>{v^=v>>>16;v^=v>>>8;v^=v>>>4;return (0x6996>>>(v&15))&1};
const F=Array.from({length:M},(_,v)=>A.reduce((s,a)=>s+(par(v&a)?-1:1),0));
const D=[...new Set(L.flatMap(l=>L.map(m=>l^m)))];
const Adiff=new Set(A.flatMap(a=>A.map(b=>a^b))),ts=Array.from({length:M},(_,i)=>i).filter(i=>!Adiff.has(i)),Lset=new Set(L);
const char=Array.from({length:M},(_,v)=>A.map(a=>par(v&a)?-1:1));
let seed=20261225;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)|0;return (seed>>>0)/4294967296}
function clique(T,edge,choose=[]){if(choose.length===12)return choose;
  for(let i=0;i<=T.length-(12-choose.length);i++){let v=T[i],R=clique(T.slice(i+1).filter(w=>edge(v,w)),edge,[...choose,v]);if(R)return R;}return null;}
let witness=null;
for(let trial=0;trial<20000;trial++){
  const t=ts[Math.floor(rnd()*ts.length)],mode=rnd()<0.5?1:-1;
  let signs;if(trial%3===0)signs=char[D[1+Math.floor(rnd()*(D.length-1))]];else signs=A.map(()=>rnd()<0.5?1:-1);
  const FS=char.map(row=>row.reduce((s,v,i)=>s+v*signs[i],0));
  const dz=v=> (par(v&t)?1-mode:1+mode)===0||FS[v]===0;
  if(D.every(dz))continue;
  const T=[];for(let l=0;l<M;l++)if(!Lset.has(l)&&L.every(l0=>dz(l^l0)))T.push(l);
  if(T.length<12)continue;
  const L1=clique(T,(a,b)=>{let v=a^b;return !!par(v&t)||F[v]===0});
  if(L1){witness={t,mode,signs,L1,trial};break;}
}
if(!witness)throw Error("no witness");
const w=witness,W=A.flatMap(a=>[a,a^w.t]),bits=A.flatMap((a,i)=>[w.signs[i]===1?0:1,w.signs[i]*w.mode===1?0:1]);
const S=W.map((a,i)=>a|(bits[i]<<d)),SL=[...L,...w.L1.map(l=>l|M)];
for(let i=0;i<SL.length;i++)for(let j=0;j<SL.length;j++){
  const v=SL[i]^SL[j],f=S.reduce((s,a)=>s+(par(a&v)?-1:1),0);
  if(f!==(i===j?S.length:0))throw Error("bad Walsh matrix");
}
let affine=0;for(let u=0;u<M;u++)for(let c=0;c<2;c++)if(W.every((a,i)=>(par(u&a)^c)===bits[i]))affine++;
const stabilizer=[];for(let t=1;t<2*M;t++)if(S.every(a=>S.includes(a^t)))stabilizer.push(t);
console.log(JSON.stringify({d,A,L,witness,W,S,SL,affine,stabilizer,slices:[bits.filter(x=>x===0).length,bits.filter(x=>x===1).length]}));
