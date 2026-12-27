// Exact R13 F5 C2 finite replay; not Lean proof.
'use strict';
const F=31,pc=Array.from({length:32},(_,m)=>m.toString(2).replaceAll('0','').length);
const rot=(m,d)=>((m<<d)|(m>>(5-d)))&F;
const N=Array.from({length:32},(_,a)=>Array.from({length:32},(_,d)=>{let r=0;for(let i=0;i<5;i++)if(a>>i&1)r|=rot(d,i);return r}));
const sub=Array.from({length:32},(_,a)=>{let arr=[];for(let b=a;;b=(b-1)&a){arr.push(b);if(!b)break}return arr.sort((a,b)=>pc[b]-pc[a])});
const cyc=k=>Array.from({length:32},(_,m)=>sub[m].filter(a=>!(a&rot(a,k))));
const minrot=a=>Math.min(...Array.from({length:5},(_,i)=>rot(a,i)));
let A=cyc(1),stats=[];
for(let c of [1,2]){let B=cyc(c);for(let de of A[F])if(B[F].includes(de)&&de===minrot(de)){
let two=Array.from({length:32},(_,d)=>Array.from({length:32},(_,e)=>{let v=0;for(let a of A[d])for(let b of B[e&~N[a][de]])v=Math.max(v,pc[a]+pc[b]);return v}));
function high(ids,ies,ms,lim){let k=ids.length;function rec(t,a,d,e,n){let ub=n+two[d][e];for(let j=t;j<k;j++)ub+=pc[a[j]];if(ub<lim)return false;if(t===k)return n+two[d][e]>=lim;for(let s of sub[a[t]]){let b=a.slice();for(let j=t+1;j<k;j++)b[j]&=~N[s][ms[t][j]];if(rec(t+1,b,d&~N[s][ids[t]],e&~N[s][ies[t]],n+pc[s]))return true}return false}return rec(0,Array(k).fill(F),F,F,0)}
let cand=[];for(let id of A[F])for(let ie of B[F]){if(id?minrot(id)!==id:minrot(ie)!==ie)continue;if(N[id][de]&ie)continue;if(pc[id]+pc[ie]>4)continue;if(high([id],[ie],[[0]],8))continue;cand.push([id,ie])}cand.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
let mat=Array.from({length:cand.length},()=>Array.from({length:cand.length},()=>[]));for(let a=0;a<cand.length;a++)for(let b=a;b<cand.length;b++){let [id,ie]=cand[a],[jd,je]=cand[b];for(let ab=1;ab<32;ab++){if(N[ab][jd]&id||N[ab][je]&ie)continue;if(!high([id,jd],[ie,je],[[0,ab],[]],8))mat[a][b].push(ab)}}
let counts=[0,0,0,0,0],full=0,types=[],ids=[],ies=[],ms=Array.from({length:5},()=>Array(5).fill(0)),deg=Array(5).fill(0),cache=new Map();
function check(k){for(let u=0;u<(1<<k);u++){let js=[];for(let i=0;i<k;i++)if(u>>i&1)js.push(i);if(js.length<2)continue;js.push(k);let len=js.length,lim=len<=2?8:len<=4?9:10,a=js.map(j=>ids[j]),e=js.map(j=>ies[j]),m=js.map((j,t)=>js.map((l,s)=>s>t?ms[j][l]:0));let key=len<=3?a.join(',')+';'+e.join(',')+';'+m.flat().join(',')+';'+lim:null;let bad=key&&cache.has(key)?cache.get(key):high(a,e,m,lim);if(key&&!cache.has(key))cache.set(key,bad);if(bad)return false}return true}
function choose(k,start,sd,se){if(k===5){full++;return}for(let a=start;a<cand.length;a++){let [id,ie]=cand[a];let d2=sd+pc[id],e2=se+pc[ie];if(d2>7-pc[de]||e2>7-pc[de])continue;types[k]=a;ids[k]=id;ies[k]=ie;deg[k]=pc[id]+pc[ie];function rec(i){if(i===k){if(!check(k))return;counts[k]++;choose(k+1,a,d2,e2);return}for(let d of mat[types[i]][a]){let q=pc[d];if(deg[i]+q+(4-k)>8||deg[k]+q+(3-i)>8)continue;let ok=true;for(let j=0;j<i;j++)if(N[ms[j][i]][d]&ms[j][k]){ok=false;break}if(!ok)continue;ms[i][k]=d;deg[i]+=q;deg[k]+=q;rec(i+1);deg[i]-=q;deg[k]-=q;ms[i][k]=0}}rec(0)}}
choose(0,0,0,0);stats.push([c,de,cand.length,counts,full]);}}
const expected=[[1,5,12,[12,264,2145,553,0],0],[1,1,16,[16,324,2212,318,0],0],[1,0,24,[24,378,1040,0,0],0],[2,1,15,[15,457,2706,25,0],0],[2,0,24,[24,608,3580,50,0],0]];if(JSON.stringify(stats)!==JSON.stringify(expected))throw Error('replay mismatch');console.log(JSON.stringify(stats));
