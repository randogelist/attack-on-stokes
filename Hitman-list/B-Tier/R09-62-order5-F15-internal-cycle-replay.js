'use strict';
const q=5,F=31,pc=Array.from({length:32},(_,m)=>m.toString(2).replaceAll('0','').length);
const rot=(m,d)=>((m<<d)|(m>>(q-d)))&F;
const N=Array.from({length:32},(_,a)=>Array.from({length:32},(_,d)=>{let r=0;for(let i=0;i<q;i++)if(a>>i&1)r|=rot(d,i);return r}));
const sub=Array.from({length:32},(_,a)=>{let arr=[];for(let b=a;;b=(b-1)&a){arr.push(b);if(!b)break}return arr});
function alpha3(ab,ac,bc){let best=0;for(let a=0;a<32;a++)for(let b of sub[F^N[a][ab]])best=Math.max(best,pc[a]+pc[b]+pc[F^(N[a][ac]|N[b][bc])]);return best}
const cyc=Array.from({length:32},(_,m)=>sub[m].reduce((r,a)=>a&rot(a,1)?r:Math.max(r,pc[a]),0));const D=Array.from({length:31},(_,i)=>i+1).filter(d=>!(d&rot(d,1)));
let triTotal=0,tri6=0,total=0,fail=[],hist={};
function alpha4(ab,ac,bc,ad,bd,cd){let best=0;for(let a=0;a<32;a++)for(let b of sub[F^N[a][ab]])for(let c of sub[F^(N[a][ac]|N[b][bc])]){let n=pc[a]+pc[b]+pc[c]+cyc[F^(N[a][ad]|N[b][bd]|N[c][cd])];if(n>best)best=n;if(best>=7)return best}return best}
for(let ab=1;ab<32;ab+=2)for(let ac=1;ac<32;ac+=2)for(let bc=1;bc<32;bc++){if(N[ab][bc]&ac)continue;triTotal++;if(alpha3(ab,ac,bc)>=7)continue;tri6++;for(let ad of D)if(ad&1)for(let bd of D)if(!(N[ab][bd]&ad))for(let cd of D)if(!(N[ac][cd]&ad)&&!(N[bc][cd]&bd)){total++;let h=alpha4(ab,ac,bc,ad,bd,cd);hist[h]=(hist[h]||0)+1;if(h<7)fail.push([ab,ac,bc,ad,bd,cd,h]);}}
let counts=[0,0,0,0],res=[];
for(let [ab,ac,bc,ad,bd,cd] of fail)for(let ae=1;ae<32;ae+=2)for(let be=1;be<32;be++){if(N[ab][be]&ae)continue;for(let ce=1;ce<32;ce++){if((N[ac][ce]&ae)||(N[bc][ce]&be))continue;for(let ed of D){if((N[ae][ed]&ad)||(N[be][ed]&bd)||(N[ce][ed]&cd))continue;counts[0]++;if(alpha4(ab,ae,be,ad,bd,ed)>=7)continue;counts[1]++;if(alpha4(ac,ae,ce,ad,cd,ed)>=7)continue;counts[2]++;if(alpha4(bc,be,ce,bd,cd,ed)>=7)continue;counts[3]++;res.push([ab,ac,bc,ad,bd,cd,ae,be,ce,ed]);}}}
if(triTotal!==171||tri6!==157||total!==3520||fail.length!==120||counts.join()!=='6584,254,0,0'||res.length)throw Error('finite replay mismatch');
console.log(JSON.stringify({D,triTotal,tri6,total,hist,failN:fail.length,counts,resN:res.length}));
