'use strict';
// Integer quarter-weight sandwich certificate check, R8 #43.
// Arrays map distinct auxiliary vertices to core vertices. All P-pair
// involutions swap same-pattern components positionwise. No Lean claim.
const P=(v,s,r,A,B)=>['P',v,s,r,A,B], U=(s,A)=>['U',s,A];
const repeat=(n,x)=>Array.from({length:n},()=>x);
const cases=[
{legs:[2,2,2,3],edges:[[0,1],[1,2],[0,3],[3,4],[0,5],[5,6],[0,7],[7,8],[8,9]],dir:[0,0,1,0,1,0,0,0,0],blocks:[P(0,'10',1,[2,1,2],[0,3,4]),P(0,'10',1,[2,1,2],[4,3,4]),U('1',[4,3]),...repeat(2,U('10',[6,5,6])),P(7,'11',1,[9,8,7],[1,0,3]),P(0,'11',2,[9,8,7],[1,0,5]),P(0,'11',2,[9,8,7],[7,0,5]),U('1',[9,8])]},
{legs:[2,3,3,3],edges:[[0,1],[1,2],[0,3],[3,4],[4,5],[0,6],[6,7],[7,8],[0,9],[9,10],[10,11]],dir:[0,0,0,0,0,0,0,0,1,0,0],blocks:[...repeat(2,P(1,'',0,[2],[0])),U('10',[2,1,2]),...repeat(4,P(0,'11',2,[5,4,3],[11,10,9])),P(6,'10',1,[8,7,8],[1,0,1]),P(6,'10',1,[8,7,8],[6,0,6]),U('10',[7,6,7])]},
{legs:[2,2,2,4],edges:[[0,1],[1,2],[0,3],[3,4],[0,5],[5,6],[0,7],[7,8],[8,9],[9,10]],dir:[0,1,1,0,1,1,0,0,0,0],blocks:[...repeat(4,P(0,'1',0,[1,2],[5,6])),...repeat(2,U('10',[0,3,4])),U('10',[4,3,4]),P(0,'11',2,[9,8,7],[7,0,3]),P(7,'11',2,[10,9,8],[8,7,0]),P(8,'',0,[9],[7]),P(9,'',0,[10],[8]),U('10',[10,9,10])]}
];
function verify({legs,edges,dir,blocks},M=4){
  const n=1+Math.max(...edges.flat()),V=Array(n).fill(0),E=Array(edges.length).fill(0);
  let direct=0,vee=0;
  function arc(x,y){for(let i=0;i<edges.length;i++){const [a,b]=edges[i],u=dir[i]?a:b,v=dir[i]?b:a;if(u===x&&v===y){E[i]++;return;}}throw Error('map not homo '+x+' '+y);}
  function comp(s,A){if(A.length!==s.length+1)throw Error('length');for(let x of A){if(!Number.isInteger(x)||x<0||x>=n)throw Error('vertex');V[x]++;}for(let j=0;j<s.length;j++)s[j]==='1'?arc(A[j],A[j+1]):arc(A[j+1],A[j]);if(s==='11')direct++;else if(s==='10')vee++;else if(!['','1','1100'].includes(s))throw Error('TAS shape');}
  const terminalDonors=[];
  for(let B of blocks){if(B[0]==='P'){let [,v,s,r,A,C]=B;comp(s,A);comp(s,C);arc(A[r],v);arc(v,C[r]);}else {let [,s,A]=B;comp(s,A);if(s==='1'&&A.some(x=>edges.filter(e=>e.includes(x)).length===1))terminalDonors.push(A);}}
  if(E.some(e=>e!==M)||V.some(v=>v>M)||direct<vee)throw Error('certificate');
  return{legs,E,V,direct,vee,terminalDonors};
}
const results=cases.map(x=>verify(x));
console.log(JSON.stringify(results));
