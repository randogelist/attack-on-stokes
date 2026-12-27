'use strict';
// R11 #43 exact integer quarter-weight certificates and terminal extensions.
// Auxiliary paths carry orientation bits; paired components use same-pattern
// positionwise involution, incoming root -> core v -> outgoing root.
const P=(v,s,r,A,B)=>['P',v,s,r,A,B], U=(s,A)=>['U',s,A];
const rep=(n,x)=>Array.from({length:n},()=>x);
const path=(a,b,blocks)=>({legs:[a,b],root:a,edges:Array.from({length:a+b},(_,i)=>[i,i+1]),dir:Array(a+b).fill(1),blocks});
const locV=[P(1,'11',2,[4,3,2],[2,1,0]),P(3,'1100',1,[5,4,3,4,5],[3,2,1,2,3]),U('10',[5,4,5])];
const locP=[P(1,'1',1,[3,2],[1,0]),P(2,'',0,[3],[1]),P(3,'11',2,[6,5,4],[4,3,2]),P(4,'1',1,[6,5],[4,3]),U('1100',[6,5,4,5,6])];
const flip=s=>s.replace(/[01]/g,c=>c==='0'?'1':'0');
function check(o,edgeTarget,vertexTarget){
 const N=1+Math.max(...o.edges.flat()),V=Array(N).fill(0),E=Array(o.edges.length).fill(0);let direct=0,vee=0;
 function arc(x,y){const i=o.edges.findIndex(([a,b],j)=>o.dir[j]?a===x&&b===y:b===x&&a===y);if(i<0)throw Error('not hom '+x+' '+y);E[i]++}
 function comp(s,A){if(A.length!==s.length+1)throw Error('length');for(const x of A){if(!Number.isInteger(x)||x<0||x>=N)throw Error('vertex');V[x]++}for(let j=0;j<s.length;j++)s[j]==='1'?arc(A[j],A[j+1]):arc(A[j+1],A[j]);if(['11','00'].includes(s))direct++;else if(['01','10'].includes(s))vee++;else if(!['','1','0','1100','0011'].includes(s))throw Error('shape')}
 for(const b of o.blocks){if(b[0]==='P'){const [,v,s,r,A,B]=b;if(r<0||r>=A.length||r>=B.length)throw Error('root');comp(s,A);comp(s,B);arc(A[r],v);arc(v,B[r])}else comp(b[1],b[2]);}
 if(E.some((e,i)=>e!==edgeTarget[i])||V.some((v,i)=>v!==vertexTarget[i])||direct<vee)throw Error('invalid '+JSON.stringify({E,V,direct,vee}));
 return {E,V,direct,vee};
}

// R12 two-port certificate and finite chain examples (arbitrary gluing by port count addition).
const base={root:3,edges:Array.from({length:7},(_,i)=>[i,i+1]),dir:[1,1,1,1,0,0,0],blocks:[...rep(2,P(6,'1',0,[7,6],[5,4])),...rep(2,P(3,'1100',2,[0,1,2,1,0],[2,3,4,5,6]))]};
const results=[];
for(let hubs=1;hubs<=8;hubs++){
 const o={edges:[],dir:[],blocks:[]};let next=0,prevEnd=null,firstEnd=null,lastEnd=null;
 function append(rootId,endId){const mp=Array.from({length:8},(_,i)=>i===3&&rootId!==null?rootId:i===7&&endId!==null?endId:next++);o.edges.push(...base.edges.map(([a,b])=>[mp[a],mp[b]]));o.dir.push(...base.dir);for(const b of base.blocks){const [,v,s,r,A,B]=b;o.blocks.push(P(mp[v],s,r,A.map(x=>mp[x]),B.map(x=>mp[x])))}return {root:mp[3],end:mp[7]}}
 for(let j=0;j<hubs;j++){let a=append(null,prevEnd),b=append(a.root,null);if(j===0)firstEnd=a.end;prevEnd=b.end;lastEnd=b.end;}
 const d=check(o,Array(o.edges.length).fill(4),Array.from({length:next},(_,i)=>i===firstEnd||i===lastEnd?2:4));
 const deg=Array(next).fill(0);for(const [a,b] of o.edges){deg[a]++;deg[b]++}if(deg.filter(x=>x===4).length!==hubs||o.edges.length!==next-1)throw Error('tree/hub count');
 results.push({hubs,vertices:next,edges:o.edges.length,halfPorts:[firstEnd,lastEnd],direct:d.direct,vee:d.vee})
}
console.log(JSON.stringify({base:check(base,Array(7).fill(4),[4,4,4,2,4,4,4,2]),results}));
