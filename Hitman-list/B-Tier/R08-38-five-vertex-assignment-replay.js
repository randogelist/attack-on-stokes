'use strict';
// Exact finite assignment lemma for the saturated K3,3 neighborhood.
// Missing label 5 means no missing X vertex. Check each tuple and all
// bijections. Not a graph-enumeration proof or Lean kernel result.
let perms=[];
function perm(a,r){if(!r.length){perms.push(a);return;}for(let i=0;i<r.length;i++)perm([...a,r[i]],r.filter((_,j)=>i!==j));}
perm([],[0,1,2,3,4]);
let tested=0,bad=0;
for(let code=0;code<6**5;code++){
  let x=code,m=[];for(let i=0;i<5;i++){m.push(x%6);x=Math.floor(x/6);}
  if([0,1,2,3,4].some(j=>m.filter(z=>z===j).length>3))continue;
  if(!m.includes(5)&&new Set(m).size<3)continue;
  tested++;
  if(!perms.some(p=>{for(let i=0;i<5;i++){if(m[p[i]]===i)return false;for(let j=0;j<i;j++)if(m[p[i]]===j&&m[p[j]]===i)return false;}return true;}))bad++;
}
if(tested!==7446||bad!==0)throw Error('assignment lemma failed');
console.log(JSON.stringify({tested,bad}));
