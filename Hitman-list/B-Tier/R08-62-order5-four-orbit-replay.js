'use strict';
// R8 order5, 15 fixed vertices and all five moved orbits independent.
// Requires R7 graph restrictions and exact q5 triple bound.
const M=31,pc=new Uint8Array(32),n=Array.from({length:32},()=>new Uint8Array(32));
for(let m=1;m<=31;m++)pc[m]=1+pc[m&(m-1)];
for(let d=0;d<=31;d++)for(let m=1;m<=31;m++){let low=m&-m,t=31-Math.clz32(low);n[d][m]=n[d][m^low]|(((d<<t)|(d>>(5-t)))&31)}
const edges4=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],idx4=(i,j)=>edges4.findIndex(([a,b])=>a===i&&b===j),D=[],ds=[],possible=new Set();let num=0;
function alphaAtLeast(k){for(let A=0;A<=31;A++){let bAvail=M^n[D[0]][A],c0=n[D[1]][A],d0=n[D[2]][A],aa=pc[A];for(let B=bAvail;;B=(B-1)&bAvail){let cAvail=M^(c0|n[D[3]][B]),d1=d0|n[D[4]][B],bb=aa+pc[B];for(let C=cAvail;;C=(C-1)&cAvail){if(bb+pc[C]+5-pc[d1|n[D[5]][C]]>=k)return true;if(!C)break;}if(!B)break;}}return false}
function triangle(e){for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<4;k++){let a=idx4(i,j),b=idx4(i,k),c=idx4(j,k);if(a<=e&&b<=e&&c<=e&&(n[D[c]][D[a]]&D[b]))return true}return false}
function rec4(e){if(e===6){num++;return !alphaAtLeast(7)}for(let d=1;d<=31;d++){if(pc[d]!==ds[e]||(e<3&&!(d&1)))continue;D[e]=d;if(!triangle(e)&&rec4(e+1))return true}return false}
function gen(e){if(e===6){let deg=[0,0,0,0];for(let i=0;i<6;i++)for(let v of edges4[i])deg[v]+=ds[i];if(deg.some(x=>x>6)||deg.filter(x=>x>5).length>2)return;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<4;k++){let z=ds[idx4(i,j)]+ds[idx4(i,k)]+ds[idx4(j,k)];if(z<4||z>6)return}if(rec4(0))possible.add(ds.join(','));return;}for(let d=1;d<=4;d++){ds[e]=d;gen(e+1)}}gen(0);
if(possible.size!==72||num!==3288)throw Error('4orbits');
const ep=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)ep.push([i,j]);const ind=(i,j)=>ep.findIndex(([a,b])=>a===i&&b===j),d5=[],deg=Array(5).fill(0);let outs=[],counts=[];
for(let nb2=0;nb2<=2;nb2++){let cap=Array.from({length:5},(_,i)=>i<nb2?7:6);let count=0,all=0;function rec(k){if(k===10){all++;for(let u=nb2;u<5;u++){let arr=ep.flatMap(([i,j],e)=>i===u||j===u?[]:[d5[e]]);if(!possible.has(arr.join(',')))return;}count++;outs.push(d5.slice());return;}let [i,j]=ep[k];for(let z=1;z<=4;z++){if(deg[i]+z+(4-ep.slice(0,k+1).filter(e=>e.includes(i)).length)>cap[i]||deg[j]+z+(4-ep.slice(0,k+1).filter(e=>e.includes(j)).length)>cap[j])continue;d5[k]=z;let ok=true;for(let u=0;u<5;u++)for(let v=u+1;v<5;v++)for(let w=v+1;w<5;w++){let a=ind(u,v),b=ind(u,w),c=ind(v,w);if(a<=k&&b<=k&&c<=k){let s=d5[a]+d5[b]+d5[c];if(s<4||s>6)ok=false}}if(ok){deg[i]+=z;deg[j]+=z;rec(k+1);deg[i]-=z;deg[j]-=z}}}rec(0);if(all!==[32,44,75][nb2]||count!==[0,0,2][nb2])throw Error('5orbits');counts.push({nb2,all,count});}
if(outs.map(x=>x.join(',')).join(';')!=='3,1,1,1,1,1,1,2,2,2;4,1,1,1,1,1,1,2,2,2')throw Error('residual pattern');
let dstar=[2,2,1,2,1,1],cc=0;function last(e){if(e===6){cc++;if(!alphaAtLeast(8))throw Error('residual');return}for(let d=1;d<=31;d++){if(pc[d]!==dstar[e]||(e<3&&!(d&1)))continue;D[e]=d;if(!triangle(e))last(e+1)}}last(0);
if(cc!==56)throw Error('residual count');
console.log(JSON.stringify({fourPatterns:possible.size,fourConfigs:num,counts,outs,residualConfigs:cc,allAlphaAtLeast8:true}));
