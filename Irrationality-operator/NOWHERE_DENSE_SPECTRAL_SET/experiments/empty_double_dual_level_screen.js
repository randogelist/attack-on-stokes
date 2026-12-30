// Exact interpolation sign-level screen, no floating-point arithmetic.
const A=[0,1,305,304,895,894,1814,1815,1753,1752,1199,1198,67,66,366,367,732,733,1464,1465,901,900,738,739], U=[0,1,2,5,8,17,33,65,129,256,512,1022,1112,1176,1224,1233,1241,1240,1243,1244,1272,1497,1753,1831], N=2048;
function fw(a){for(let k=1;k<N;k*=2)for(let i=0;i<N;i+=2*k)for(let j=i;j<i+k;j++){let x=a[j],y=a[j+k];a[j]=x+y;a[j+k]=x-y}return a;}
let a=new Int32Array(N);A.forEach(x=>a[x]++);const WA=fw(a);
let hist={},minHist={};
for(let v=0;v<N;v++)if(!U.includes(v)){
 let c=new Int32Array(N);U.forEach(u=>c[v^u]=WA[v^u]);fw(c);
 const n=Array.from(c).filter(x=>x===-24).length;
 hist[n]=(hist[n]??0)+1;let min=Math.min(...c);minHist[min]=(minHist[min]??0)+1;
}
console.log(JSON.stringify({hist,minHist}));if(Object.keys(hist).some(k=>k!=="0"))throw Error("negative unit level not empty");

let l=new Int32Array(N);U.forEach(x=>l[x]++);const WU=fw(l);
let bad=0;
for(let x=0;x<N;x++){
 let v=0,sum=0;
 for(let a of A){let z=x^a;if(WU[z]%8)throw Error("Walsh divisibility failed");const c=WU[z]/8;sum+=c;if(c&1)v^=z;}
 if(v!==0||sum!==3)bad++;
}
if(bad)throw Error("compact modular certificate failed");
console.log(JSON.stringify({modularCertificate:true,testedWords:N}));
