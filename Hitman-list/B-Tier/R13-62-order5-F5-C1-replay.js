// Exact R13 F5 C1 restricted finite replay; not Lean proof.
const F=31,pc=Array.from({length:32},(_,m)=>m.toString(2).replaceAll('0','').length),rot=(m,d)=>((m<<d)|(m>>(5-d)))&F;
const N=Array.from({length:32},(_,a)=>Array.from({length:32},(_,d)=>{let r=0;for(let i=0;i<5;i++)if(a>>i&1)r|=rot(d,i);return r}));
const sub=Array.from({length:32},(_,a)=>{let arr=[];for(let b=a;;b=(b-1)&a){arr.push(b);if(!b)break}return arr});
const ca=sub.map(a=>Math.max(...a.filter(b=>!(b&rot(b,1))).map(b=>pc[b]))),mat={};
for(let id of [0,1,5])for(let jd of [0,1,5]){let cand=[];for(let ab=1;ab<32;ab++){if(N[ab][jd]&id)continue;let alpha=0;for(let a of sub[F])for(let b of sub[F&~N[a][ab]])alpha=Math.max(alpha,pc[a]+pc[b]+ca[F&~(N[a][id]|N[b][jd])]);if(alpha<=7)cand.push(ab);}mat[[id,jd]]=cand}
const ram=t=>t>=9?4:t>=6?3:t>=3?2:t>=1?1:0,cache=new Map();
function high(ids,ms,lim){let k=ids.length,key=ids.join(',')+';'+ms.flat().join(',')+';'+lim;if(cache.has(key))return cache.get(key);function rec(t,a,d,n){let ub=n+ca[d];for(let j=t;j<k;j++)ub+=pc[a[j]];if(ub<lim)return false;if(t===k)return n+ca[d]>=lim;for(let s of sub[a[t]]){let b=a.slice();for(let j=t+1;j<k;j++)b[j]&=~N[s][ms[t][j]];if(rec(t+1,b,d&~N[s][ids[t]],n+pc[s]))return true}return false}let r=rec(0,Array(k).fill(F),F,0);if(k<=3)cache.set(key,r);return r}
let stats=[];for(let b of [[0,1,1,1,1,1]]){let counts=[0,0,0,0,0,0],full=0;
for(let mask=0;mask<729;mask++){let v=mask;let ids=Array.from({length:6},()=>{let a=[0,1,5][v%3];v=Math.floor(v/3);return a});if(ids.reduce((s,x)=>s+pc[x],0)>7)continue;if(ids.some((v,i)=>i>0&&b[i]===b[i-1]&&v<ids[i-1]))continue;let ms=Array.from({length:6},()=>Array(6).fill(0)),deg=ids.map(x=>pc[x]);
function check(k){for(let u=0;u<(1<<k);u++){let js=[];for(let i=0;i<k;i++)if(u>>i&1)js.push(i);if(js.length<2)continue;js.push(k);let bs=js.reduce((s,j)=>s+b[j],0),lim=10-Math.max(ram(5-bs),...b.filter((_,i)=>!js.includes(i))),a=js.map(j=>ids[j]),m=js.map((j,t)=>js.map((l,s)=>s>t?ms[j][l]:0));if(high(a,m,lim))return false}return true}
function rec(k,i){if(k===6){full++;return}if(i===k){if(!check(k))return;counts[k]++;rec(k+1,0);return}for(let d of mat[[ids[i],ids[k]]]){let c=pc[d];if(deg[i]+c+(5-k)>9-b[i] ||deg[k]+c+(4-i)>9-b[k])continue;let ok=true;for(let j=0;j<i;j++)if(N[ms[j][i]][d]&ms[j][k]){ok=false;break}if(!ok)continue;ms[i][k]=d;deg[i]+=c;deg[k]+=c;rec(k,i+1);deg[i]-=c;deg[k]-=c;ms[i][k]=0}}
rec(1,0)}stats.push([b,counts,full]);}console.log(JSON.stringify(stats));

