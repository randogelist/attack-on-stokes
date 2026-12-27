// Exact parity-specific numerical certificate for the R8 Ban–Linial bound.
// This verifies the inequalities, NOT graph enumeration or Lean.
function cap(u,L){return Number(BigInt(u)*BigInt(2*u-1000)**BigInt(L-1)/1000n**BigInt(L))}
function floorM(N,d,u,L){let n0=Math.floor((N+1260-11*d)/20);return (3000-u)*N-(12000-2*u)*n0+(6500-u)*d-(6000-u)*(15*L-10)}
// exact margin in units 1/20000 using continuous (N+1260−11D)/20
function contM(N,d,u,L){return 20*((3000-u)*N+(6500-u)*d-(6000-u)*(15*L-10))-(12000-2*u)*(N+1260-11*d)}
let sets=[[6,1110,1117,1546,[[1110,1111,1539,10],[1112,1116,1540,10]]],[8,1090,1096,1544,[[1090,1091,1537,10],[1092,1095,1538,10]]],[10,1063,1075,1542,[[1063,1063,1625,9],[1064,1071,1535,10],[1072,1074,1536,10]]]];
let out=sets.map(([D,N0,N,U,segments])=>{
 let prev=N0;
 let checked=segments.map(([a,b,u,L])=>{
  if(a!==prev||cap(u,L)<b||3*L-1>a-2)throw Error("gap or radius");
  let min=Math.min(...Array.from({length:b-a+1},(_,i)=>floorM(a+i,D,u,L)));
  if(min<=0)throw Error("nonpositive margin");prev=b+1;
  return {a,b,u,L,cap:cap(u,L),min};
 });
 let cap9=cap(U,9),cap10=cap(U,10),cap11=cap(U,11),margin=contM(N,D,U,10),nextMargin=contM(cap10+1,D,U,11),nextIncrement=cap11-cap10;
 let slope=contM(N+1,D,U,10)-margin,loss=contM(N,D,U,10)-contM(N,D,U,11);
 // For L≥11, cap_L grows by factor >2 before flooring, so increments nondecreasing,
 // and the margin at each next interval start increases by ≥slope*nextIncrement-loss.
 if(prev!==N||N<=cap9||N>cap10||margin<=0||nextMargin<=0||slope*nextIncrement<=loss||2*U-1000<=2000||3*10-1>N-2||3*11-1>cap10-1)throw Error("tail conditions");
 return {D,N0,segments:checked,tail:{N,U,cap9,cap10,cap11,margin,nextMargin,nextIncrement,slope,loss}}
});
console.log(JSON.stringify(out));
// n even: N=n/2+1, D≥8 => n≥2178.
// n odd larger A: N=(n+3)/2, D≥6 => n≥2217;
// n odd smaller A: N=(n+1)/2, D≥10 => n≥2125.
// Both sides therefore handled for every even n≥2178 and odd n≥2217.
// In particular all n≥2216; remaining odd 17..2215 and even 18..2176.
