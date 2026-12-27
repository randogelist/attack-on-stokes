'use strict';
// R10 #62 order-5 symmetry, F10 and exactly two internal C5 orbits.
// Label cycles D,E and independent orbits I. All edge masks encode
// directed difference from earlier to later orbit. DFS gives exact
// independence test on induced union of selected orbit sets.
const F=31,pc=Array.from({length:32},(_,m)=>m.toString(2).replaceAll('0','').length);
const rot=(m,d)=>((m<<d)|(m>>(5-d)))&F;
const N=Array.from({length:32},(_,a)=>Array.from({length:32},(_,d)=>{let r=0;for(let i=0;i<5;i++)if(a>>i&1)r|=rot(d,i);return r}));
const sub=Array.from({length:32},(_,a)=>{let arr=[];for(let b=a;;b=(b-1)&a){arr.push(b);if(!b)break}return arr});
const cyc=k=>Array.from({length:32},(_,m)=>sub[m].filter(a=>!(a&rot(a,k))));
let A=cyc(1);
function hasAlpha(ids,ies,ij,de,B,lim){let k=ids.length;function dfs(t,masks,d,e,n){if(t===k){for(let a of A[d])for(let b of B[e&~N[a][de]])if(n+pc[a]+pc[b]>=lim)return true;return false}for(let a of sub[masks[t]]){let b=masks.slice();for(let j=t+1;j<k;j++)b[j]&=~N[a][ij[t][j]];if(dfs(t+1,b,d&~N[a][ids[t]],e&~N[a][ies[t]],n+pc[a]))return true}return false}return dfs(0,Array(k).fill(F),F,F,0)}
let stats=[];
for(let c of [1,2]){let B=cyc(c);for(let de of A[F])if(B[F].includes(de)){let cand=[];for(let id of A[F])if(id&1)for(let ie of B[F])if(ie&&!(N[id][de]&ie)&&!hasAlpha([id],[ie],[[]],de,B,6))cand.push([id,ie]);let pairs=[];for(let a=0;a<cand.length;a++)for(let b=0;b<cand.length;b++)for(let ab=1;ab<32;ab++){let [id,ie]=cand[a],[jd,je]=cand[b];if(N[ab][jd]&id||N[ab][je]&ie)continue;if(!hasAlpha([id,jd],[ie,je],[[0,ab],[]],de,B,7))pairs.push([a,b,ab]);}
let count3=0,pass3=0;for(let [a,b,ab] of pairs)for(let [a1,t,at] of pairs)if(a1===a)for(let [b1,t1,bt] of pairs)if(b1===b&&t1===t&&!(N[ab][bt]&at)){count3++;let ids=[a,b,t].map(i=>cand[i][0]),ies=[a,b,t].map(i=>cand[i][1]);if(!hasAlpha(ids,ies,[[0,ab,at],[0,0,bt],[]],de,B,8))pass3++;}
stats.push([c,de,cand.length,pairs.length,count3,pass3]);}}
const expected=[[1,20,0,0,0,0],[1,18,0,0,0,0],[1,16,0,0,0,0],[1,10,0,0,0,0],[1,9,0,0,0,0],[1,8,0,0,0,0],[1,5,0,0,0,0],[1,4,0,0,0,0],[1,2,0,0,0,0],[1,1,0,0,0,0],[1,0,0,0,0,0],[2,16,8,0,0,0],[2,8,8,0,0,0],[2,4,8,0,0,0],[2,2,8,0,0,0],[2,1,8,0,0,0],[2,0,10,80,480,0]];
if(JSON.stringify(stats)!==JSON.stringify(expected))throw Error('replay mismatch');
console.log(JSON.stringify(stats));
