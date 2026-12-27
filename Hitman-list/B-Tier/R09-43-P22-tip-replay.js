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

// R9 mixed half-center and recursive V-tip replacement.
const h={legs:[3,5],root:3,edges:Array.from({length:8},(_,i)=>[i,i+1]),dir:[1,1,1,1,0,0,0,0],blocks:[P(2,'11',1,[0,1,2],[2,3,4]),P(3,'11',2,[0,1,2],[6,5,4]),U('10',[0,1,0]),P(3,'1',1,[1,2],[3,4]),P(5,'10',1,[7,6,7],[5,4,5]),P(6,'1',1,[8,7],[6,5]),P(7,'',0,[8],[6]),U('10',[8,7,8])]};
const local={legs:[4],edges:Array.from({length:5},(_,i)=>[i,i+1]),dir:[0,0,0,0,0],blocks:[P(1,'11',2,[4,3,2],[2,1,0]),P(3,'1100',1,[5,4,3,4,5],[3,2,1,2,3]),U('10',[5,4,5])]};
function check(o,edgeTarget,vertexMax){const n=1+Math.max(...o.edges.flat()),V=Array(n).fill(0),E=Array(o.edges.length).fill(0);let direct=0,vee=0;
function arc(x,y){let i=o.edges.findIndex(([a,b],j)=>o.dir[j]?a===x&&b===y:b===x&&a===y);if(i<0)throw Error('not homomorphism '+x+' '+y);E[i]++}
function comp(s,v){if(v.length!==s.length+1)throw Error('length');for(let x of v){if(x<0||x>=n||!Number.isInteger(x))throw Error('vertex');V[x]++}for(let j=0;j<s.length;j++)s[j]==='1'?arc(v[j],v[j+1]):arc(v[j+1],v[j]);if(s==='11')direct++;else if(s==='10')vee++;else if(!['','1','1100'].includes(s))throw Error('shape')}
for(let b of o.blocks){if(b[0]==='P'){let [,v,s,r,A,C]=b;comp(s,A);comp(s,C);arc(A[r],v);arc(v,C[r])}else comp(b[1],b[2])}
if(E.some((e,i)=>e!==edgeTarget[i])||V.some((v,i)=>v>vertexMax[i])||direct<vee)throw Error('invalid cover '+JSON.stringify({E,V,direct,vee}));return {E,V,direct,vee}}
function clone(o){return JSON.parse(JSON.stringify(o))}
function extend(o,tip,neighbor){let k=o.blocks.findIndex(b=>b[0]==='U'&&b[1]==='10'&&b[2].join(',')===[tip,neighbor,tip].join(','));if(k<0)throw Error('donor missing');o.blocks.splice(k,1);let n=Math.max(...o.edges.flat())+1,mp=[neighbor,tip,n,n+1,n+2,n+3],prev=tip;for(let j=2;j<=5;j++){o.edges.push([prev,mp[j]]);o.dir.push(0);prev=mp[j]}for(let b of local.blocks){if(b[0]==='P')o.blocks.push(P(mp[b[1]],b[2],b[3],b[4].map(x=>mp[x]),b[5].map(x=>mp[x])));else o.blocks.push(U(b[1],b[2].map(x=>mp[x])))}return [mp[5],mp[4]]}

// R9 supplementary terminal P_(2,2) donor replacement.
const h36={legs:[3,6],root:3,edges:Array.from({length:9},(_,i)=>[i,i+1]),dir:[1,1,1,1,0,0,0,0,0],blocks:[...repeat(2,U('1100',[9,8,7,8,9])),...repeat(2,P(6,'1',0,[7,6],[5,4])),...repeat(2,P(3,'1100',2,[0,1,2,1,0],[2,3,4,5,6]))]};
const h46={legs:[4,6],root:4,edges:Array.from({length:10},(_,i)=>[i,i+1]),dir:[1,1,1,0,0,0,0,0,0,0],blocks:[P(2,'10',1,[0,1,0],[2,3,2]),U('1100',[0,1,2,1,0]),P(5,'1100',1,[7,6,5,6,7],[5,4,3,2,1]),P(4,'1',1,[6,5],[4,3]),P(4,'',0,[5],[3]),P(7,'11',2,[10,9,8],[8,7,6]),P(8,'1',1,[10,9],[8,7]),U('1100',[10,9,8,9,10])]};
const loc2={legs:[4],edges:Array.from({length:6},(_,i)=>[i,i+1]),dir:[0,0,0,0,0,0],blocks:[P(1,'1',1,[3,2],[1,0]),P(2,'',0,[3],[1]),P(3,'11',2,[6,5,4],[4,3,2]),P(4,'1',1,[6,5],[4,3]),U('1100',[6,5,4,5,6])]};
function extend2(o,tip,nei,second){let k=o.blocks.findIndex(b=>b[0]==='U'&&b[1]==='1100'&&b[2].join(',')===[tip,nei,second,nei,tip].join(','));if(k<0)throw Error('P22 donor missing');o.blocks.splice(k,1);let n=Math.max(...o.edges.flat())+1,mp=[second,nei,tip,n,n+1,n+2,n+3],prev=tip;for(let j=3;j<=6;j++){o.edges.push([prev,mp[j]]);o.dir.push(0);prev=mp[j]}for(let b of loc2.blocks){if(b[0]==='P')o.blocks.push(P(mp[b[1]],b[2],b[3],b[4].map(x=>mp[x]),b[5].map(x=>mp[x])));else o.blocks.push(U(b[1],b[2].map(x=>mp[x])))}return [mp[6],mp[5],mp[4]]}
const loc=check(loc2,[2,2,4,4,4,4],[1,2,2,4,4,4,4]);if(loc.V.join(',')!=='1,2,2,4,4,4,4')throw Error('replacement exactness');console.log(JSON.stringify({local:loc}));
for(let [orig,donors] of [[h36,[[9,8,7]]],[h46,[[0,1,2],[10,9,8]]]]){let o=clone(orig),tips=donors.map(d=>d.slice());let base=check(o,Array(o.edges.length).fill(4),Array.from({length:o.edges.length+1},(_,i)=>i===orig.root?2:4));console.log(JSON.stringify({legs:orig.legs,base}));for(let rep=0;rep<3;rep++){tips=tips.map(t=>extend2(o,...t));let N=1+Math.max(...o.edges.flat()),cap=Array(N).fill(4);cap[orig.root]=2;let d=check(o,Array(o.edges.length).fill(4),cap);console.log(JSON.stringify({initial:orig.legs,rep:rep+1,edgeCount:o.edges.length,Vmax:Math.max(...d.V),root:d.V[orig.root],direct:d.direct,vee:d.vee}));}}
