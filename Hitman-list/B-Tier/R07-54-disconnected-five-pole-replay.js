// R07 #54: disconnected five-pole donor and exact target matching lift.
// Six boundary signatures, every edge double covered. Node JS, no dependencies.
// Donor: K4 minus edge (0,1), plus isolated 4. Boundary [0,1,4,4,4].
const DE=[[0,2],[0,3],[1,2],[1,3],[2,3]], DB=[0,1,4,4,4];
function matchings(n,E,B){
 const out=[];
 for(let m=0;m<(1<<B.length);m++){
  let used=0,ok=true;
  for(let j=0;j<B.length;j++)if(m&(1<<j)){let b=1<<B[j];if(used&b){ok=false;break}used|=b}
  if(!ok)continue;
  function go(u,e){if(u===(1<<n)-1){out.push({m,e});return}
   let v=0;while(u&(1<<v))v++;
   E.forEach(([a,b],j)=>{if(a!==v&&b!==v)return;let w=a===v?b:a;
    if(!(u&(1<<w)))go(u|(1<<v)|(1<<w),e|(1<<j))})
  }go(used,0)
 }
 return out
}
function signatures(n,E,B){
 let ms=matchings(n,E,B),cnt=new Uint8Array(E.length+B.length),out=new Set(),sel=[];
 function dfs(start){
  if(sel.length===6){if(cnt.every(x=>x===2))out.add(sel.map(i=>ms[i].m).sort((a,b)=>a-b).join(","));return}
  for(let i=start;i<ms.length;i++){
   let bits=ms[i].e|(ms[i].m<<E.length);
   if(cnt.some((v,j)=>v===2&&!!(bits&(1<<j))))continue;
   for(let j=0;j<cnt.length;j++)if(bits&(1<<j))cnt[j]++;
   sel.push(i);dfs(i);sel.pop();
   for(let j=0;j<cnt.length;j++)if(bits&(1<<j))cnt[j]--;
  }
 }dfs(0);return {individual:ms.length,sigs:[...out]}
}
const targetE=[[0,1],[1,2],[2,3],[3,4],[4,5],[5,0],[6,0],[6,3]],targetB=[1,2,4,5,6];
const p=[0,2,1,3,4],donor=signatures(5,DE,DB);
const perm=m=>p.reduce((x,v,i)=>x|((m>>i&1)<<v),0);
const required=new Set(donor.sigs.map(s=>s.split(",").map(Number).map(perm).sort((a,b)=>a-b).join(",")));
const certs=[
[[2,2,13,13,16,16],[145,145,68,68,42,42]],
[[2,2,8,13,16,21],[145,145,74,68,42,36]],
[[2,2,8,8,21,21],[145,145,74,74,36,36]],
[[2,7,8,13,16,16],[145,160,74,68,21,42]],
[[2,7,8,8,16,21],[145,160,74,74,21,36]],
[[7,7,8,8,16,16],[160,160,74,74,21,21]]
];
if(donor.individual!==9||required.size!==6)throw Error("unexpected donor enumeration");
for(const [m,i] of certs){
 if(!required.delete(m.join(",")))throw Error("unexpected or repeated signature");
 const cnt=Array(13).fill(0);
 for(let t=0;t<6;t++){
  let d=Array(7).fill(0);
  targetE.forEach(([v,w],j)=>{if(i[t]&(1<<j)){d[v]++;d[w]++;cnt[j]++}});
  targetB.forEach((v,j)=>{if(m[t]&(1<<j)){d[v]++;cnt[8+j]++}});
  if(d.some(x=>x!==1))throw Error("invalid matching");
 }
 if(cnt.some(x=>x!==2))throw Error("invalid doubled edge count");
}
if(required.size)throw Error("missing target certificates");
console.log({donorMatchings:donor.individual,donorSignatures:donor.sigs.length,verifiedTargetLifts:certs.length});
