// Replay of the algebraic modular interpolation seed data.
// Exact integer arithmetic; diagnostic exhaustive scan is optional,
// not part of the mathematical proof. Run: node axis_modular_algebraic.js
const A=[0,1,305,304,895,894,1814,1815,1753,1752,1199,1198,67,66,366,367,732,733,1464,1465,901,900,738,739];
const U=[0,1,2,5,8,17,33,65,129,256,512,1022,1112,1176,1224,1233,1241,1240,1243,1244,1272,1497,1753,1831];
const B=[1,2,5,8,17,33,65,129,256,512,1112];
const masks=[0,10130838,12647664,11098470,1036080,9803370,5659050,5858982,6658710,3981564,15926256,13373388,13578300,15977484,4144320,10839450,11184810,3161916,6968922,259020,16577280,9857622,5876058,6727014];
const idx=[1,2,3,4,5,6,7,8,9,10,12];
const bit=(x,j)=>(x>>j)&1;
const sign=(u,z)=>{let x=u&z,p=1;while(x){p=-p;x&=x-1;}return p};
function check(h,label){if(!h)throw Error(label)}
for(let j=0;j<11;j++){
 check(U.reduce((s,u)=>s+bit(u,j),0)%4===0,"column four");
 check(U[idx[j]]===B[j],"basis index");
 for(let k=0;k<11;k++){
   check(U.reduce((s,u)=>s+bit(u,j)*bit(u,k),0)%2===0,"column inner product");
   check(B.reduce((s,b,l)=>s+bit(B[j],l)*bit(b,k),0)%2===(j===k?1:0),"B^2");
 }
}
const maskSign=(u,i)=>bit(masks[u],i)?-1:1;
for(let u=0;u<24;u++)for(let i=0;i<24;i++)check(maskSign(u,i)===sign(U[u],A[i]),"mask sign");
for(let u=0;u<24;u++)for(let v=0;v<24;v++)
 check(A.reduce((s,_,i)=>s+maskSign(u,i)*maskSign(v,i),0)===(u===v?24:0),"orthogonality");
console.log("Small donor certificate passed: 11 columns, 121 column pairs, 121 basis entries, 576 mask entries, 576 orthogonality rows.");
// Optional independent check of the consequence across all x.
const W=Array.from({length:2048},(_,z)=>U.reduce((s,u)=>s+sign(u,z),0));
for(let x=0;x<2048;x++){
 const c=A.map(a=>W[x^a]);
 check(c.every(w=>w%8===0),"Walsh divisibility");
 check(c.reduce((s,w)=>s+w,0)===24,"normalized sum");
 for(const b of B)check(A.reduce((s,a,i)=>s+c[i]*sign(b,x^a),0)===24,"adjoint");
 for(let j=0;j<11;j++)check(A.reduce((s,a,i)=>s+c[i]*bit(x^a,j),0)%16===0,"weighted moment");
}
console.log("Diagnostic: all 2048 Walsh/adjoint/moment checks passed.");
