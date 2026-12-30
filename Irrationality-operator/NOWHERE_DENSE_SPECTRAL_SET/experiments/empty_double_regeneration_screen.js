// Exact restricted second-step reserve screen. No floating point arithmetic.
const A=[0,1,305,304,895,894,1814,1815,1753,1752,1199,1198,67,66,366,367,732,733,1464,1465,901,900,738,739], L=[0,1,2,5,8,17,33,65,129,256,512,1022,1112,1176,1224,1233,1241,1240,1243,1244,1272,1497,1753,1831], M=[2048,2049,2050,2053,2056,2065,2081,2113,2177,2304,2560,3070,3160,3224,3272,3281,3289,3288,3291,3292,3320,3545,3801,3879];
const parity=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1};
const W=Array.from({length:4096},(_,n)=>A.reduce((s,a)=>s+(parity(a&n)?-1:1),0));
const diff=new Set(A.flatMap(a=>A.map(b=>a^b)));
const valid=Array.from({length:4096},(_,i)=>i).filter(w=>!diff.has(w&2047));
const count=Array.from({length:12},()=>new Uint16Array(4096));
const axisCompatible=Array(12).fill(0);
for(let f=0;f<4096;f++)for(let h=0;h<2;h++){
 if((h?M:L).includes(f))continue;
 let bad=0,active=[];
 for(let s=0;s<2;s++)for(let l of (s?M:L)){
  const delta=f^l;if(!W[delta])continue;
  if(delta&1)throw Error("axis invariance failed");
  const v0=2*(h^s),last=(delta>>11)&1;
  if(v0===2&&last)continue;
  bad|=v0===2?4095:(last?4094:delta);
  active.push(delta);
 }
 if(bad===4095)continue;
 for(let j=0;j<12;j++)if(!(bad&(1<<j)))axisCompatible[j]++;
 for(let w of valid)if(active.every(d=>parity(d&w))){
  for(let j=0;j<12;j++)if(!(bad&(1<<j)))count[j][w]++;
 }
}
const maxima=count.map(c=>Math.max(...c));
console.log(JSON.stringify({axisCompatible,validEvenTranslations:valid.length,maxima}));
if(maxima.some(x=>x!==0))throw Error("unexpected surviving candidate");
