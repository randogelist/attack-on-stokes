'use strict';
// Exact ternary moved-orbit circulant certificate, q=7.
// Independently translate B,C to normalize 0 in D_AB,D_AC.
// Any empty difference set gives the corresponding two independent orbits,
// so enumerate only nonempty. If |D_AB|+|D_AC|>=8, triangle unavoidable
// by Cauchy-Davenport for nonempty D_BC.
let pc=new Uint8Array(128),rot=Array.from({length:7},()=>new Uint8Array(128));
for(let m=0;m<128;m++){pc[m]=(m?1+pc[m&(m-1)]:0);for(let t=0;t<7;t++)rot[t][m]=((m<<t)|(m>>(7-t)))&127;}
let neigh=Array.from({length:128},()=>new Uint8Array(128));
for(let d=1;d<128;d++)for(let m=1;m<128;m++){let low=m&-m,t=31-Math.clz32(low);neigh[d][m]=neigh[d][m^low]|rot[t][d]}
let cnt=0,counts=[0,0,0];
for(let d1=1;d1<128;d1+=2)for(let d2=1;d2<128;d2+=2){
 if(pc[d1]+pc[d2]>=8)continue;
 for(let d3=1;d3<128;d3++){
  if(neigh[d3][d1]&d2)continue;
  cnt++;let max=7;
  outer:for(let A=0;A<128;A++){
   let aa=pc[A],avail=127^neigh[d1][A],C0=neigh[d2][A];
   for(let B=avail;;B=(B-1)&avail){
    let v=aa+pc[B]+7-pc[C0|neigh[d3][B]];
    if(v>max){max=v;if(max>=9)break outer;}if(!B)break;
   }
  }
  counts[max>=9?2:max-7]++;
 }
}
if(cnt!==2902||counts.join(',')!=='0,2536,366')throw Error('unexpected enumeration');
console.log(JSON.stringify({cnt,counts}));
