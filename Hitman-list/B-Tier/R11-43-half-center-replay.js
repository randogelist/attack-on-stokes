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
function extend(o,kind,old,rev){
 const isV=kind==='V',pattern=isV?'10':'1100', donor=isV?[old[1],old[0],old[1]]:[old[2],old[1],old[0],old[1],old[2]], s=rev?flip(pattern):pattern;
 const k=o.blocks.findIndex(b=>b[0]==='U'&&b[1]===s&&b[2].join(',')===donor.join(','));if(k<0)throw Error('missing donor');
 o.blocks.splice(k,1);const n=1+Math.max(...o.edges.flat()),mp=[...old,n,n+1,n+2,n+3];let prev=old[old.length-1];
 for(let i=old.length;i<mp.length;i++){o.edges.push([prev,mp[i]]);o.dir.push(rev?1:0);prev=mp[i];}
 for(const b of isV?locV:locP){if(b[0]==='P'){const [,v,t,r,A,B]=b;o.blocks.push(P(mp[v],rev?flip(t):t,r,(rev?B:A).map(x=>mp[x]),(rev?A:B).map(x=>mp[x])))}else o.blocks.push(U(rev?flip(b[1]):b[1],b[2].map(x=>mp[x])))}
 return isV?mp.slice(-2):mp.slice(-3);
}
const h15=path(1,5,[...rep(2,P(2,'1',1,[0,1],[2,3])),...rep(2,P(1,'',0,[0],[2])),...rep(2,P(4,'1',0,[3,4],[5,6])),...rep(2,U('11',[4,5,6]))]);
const h18=path(1,8,[...rep(2,P(2,'1',1,[0,1],[2,3])),...rep(2,P(1,'',0,[0],[2])),...rep(2,P(4,'1',1,[6,5],[4,3])),...rep(2,P(6,'1',0,[7,6],[5,4])),...rep(2,U('1100',[9,8,7,8,9]))]);h18.dir=[1,1,1,0,0,0,0,0,0];
const h34=path(3,4,[P(5,'1',1,[7,6],[3,4]),P(6,'',0,[7],[5]),U('10',[7,6,7]),...rep(2,P(3,'11',2,[0,1,2],[6,5,4])),P(3,'1',1,[1,2],[5,4]),P(1,'1',0,[0,1],[2,3])]);h34.dir=[1,1,1,1,0,0,0];
function doubleTerminal(o){o.blocks=o.blocks.filter(b=>!(b[0]==='U'&&b[1]==='11'&&b[2].join(',')==='4,5,6'));let mp=[4,5,6,7,8,9,10];for(let i=3;i<mp.length;i++){o.edges.push([mp[i-1],mp[i]]);o.dir.push(1)}for(let b of locP){if(b[0]==='P'){const [,v,t,r,A,B]=b;o.blocks.push(P(mp[v],flip(t),r,B.map(x=>mp[x]),A.map(x=>mp[x])))}else o.blocks.push(U(flip(b[1]),b[2].map(x=>mp[x])))}return mp.slice(-3)}
let results=[];for(let orig of [h15,h18,h34]){let o=JSON.parse(JSON.stringify(orig)),ds=null;for(let step=0;step<=3;step++){let N=1+Math.max(...o.edges.flat());let d=check(o,Array(o.edges.length).fill(4),Array.from({length:N},(_,i)=>i===o.root?2:(orig===h34&&i===0?3:orig===h15&&step>0&&i===4?3:4)));results.push({legs:orig.legs,step,edges:o.edges.length,V:d.V,direct:d.direct,vee:d.vee});if(orig===h15){if(step===0)ds=doubleTerminal(o);else ds=extend(o,'P',ds,true)}else if(orig===h18){if(step===0)ds=[7,8,9];ds=extend(o,'P',ds,false)}else{if(step===0)ds=[6,7];ds=extend(o,'V',ds,false)}}}
console.log(JSON.stringify(results));
