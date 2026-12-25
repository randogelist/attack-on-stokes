// Exact seed and limited search for the empty/double congruence template.
const A=[0,1,305,304,895,894,1814,1815,1753,1752,1199,1198,67,66,366,367,732,733,1464,1465,901,900,738,739],L=[0,1,2,5,8,17,33,65,129,256,512,1022,1112,1176,1224,1233,1241,1240,1243,1244,1272,1497,1753,1831],M=[2048,2049,2050,2053,2056,2065,2081,2113,2177,2304,2560,3070,3160,3224,3272,3281,3289,3288,3291,3292,3320,3545,3801,3879],Y=[0,2048,1,2049,305,2353,304,2352,895,2943,894,2942,1814,3862,1815,3863,1753,3801,1752,3800,1199,3247,1198,3246,67,2115,66,2114,366,2414,367,2415,732,2780,733,2781,1464,3512,1465,3513,901,2949,900,2948,738,2786,739,2787];
const d=12,N=1<<d,X=[];
function fwht(X,N){let a=new Int16Array(N);for(const x of X)a[x]=1;
 for(let h=1;h<N;h*=2)for(let i=0;i<N;i+=2*h)for(let j=i;j<i+h;j++){
  let p=a[j],q=a[j+h];a[j]=p+q;a[j+h]=p-q}return a}
const f=fwht(X,N),g=fwht(Y,N),b=fwht(A,N);
let checks=0;
for(let l of [...L,...M])for(let m of [...L,...M])if((l^m)&1){
 checks++;if(f[l^m]||g[l^m]||b[l^m])throw Error("axis zero failure")}
for(let S of [L,M])for(let l of S)for(let m of S)if(l!==m&&!(1&(l^m))){
 checks++;if(f[l^m]+g[l^m]||b[l^m])throw Error("within sum failure")}
for(let l of L)for(let m of M)if(!(1&(l^m))){
 checks++;if(f[l^m]-g[l^m])throw Error("cross difference failure")}
if(A.some(a=>A.includes(a^2048)))throw Error("reserve overlap");
const baseA=[0,1,305,304,895,894,1814,1815,1753,1752,1199,1198,67,66,366,367,732,733,1464,1465,901,900,738,739],baseL=[[0,1,2,5,8,17,33,65,129,256,512,1022,1112,1176,1224,1233,1241,1240,1243,1244,1272,1497,1753,1831],[0,1,2,5,17,33,65,129,1022,1112,1224,1233,1241,1243,1272,1497,1753,1831,780,840,844,1428,1684,1948],[0,1,2,8,65,129,256,512,1022,1112,1176,1224,1241,1240,1244,1272,1497,1753,63,963,969,1801,1821,1849],[0,2,5,8,17,33,256,512,1022,1112,1176,1224,1233,1240,1243,1244,1272,1831,449,705,961,1817,1881,1945],[1,2,5,8,17,33,65,129,512,1224,1233,1241,1240,1243,1244,1497,1753,1831,574,606,670,1336,1734,1990],[0,1,5,8,17,33,65,129,512,1022,1112,1233,1241,1243,1272,1497,1753,1831,86,340,1418,1422,1438,1486]];
const N0=2048,ff=fwht(baseA,N0);
const par=v=>{v^=v>>>16;v^=v>>>8;v^=v>>>4;return (0x6996>>>(v&15))&1};
const Adiff=new Set(baseA.flatMap(a=>baseA.map(b=>a^b)));
const ts=Array.from({length:N0},(_,i)=>i).filter(i=>!Adiff.has(i)&&!(i&1));let candidateCount=0,maxCandidates=0;
for(let S of baseL){const old=new Set(S),conflicts=Array.from({length:N0},(_,m)=>S.map(l=>m^l).filter(x=>ff[x]!==0));
 for(let t of ts){let count=0;for(let m=0;m<N0;m++)if(!old.has(m)&&conflicts[m].every(x=>par(t&x)))count++;
  maxCandidates=Math.max(maxCandidates,count);if(count>=24)candidateCount++;}}
console.log(JSON.stringify({dimension:d,baseline:A.length,empty:X.length,double:Y.length,checks,
  reserve:2048,screenedEvenTranslations:ts.length*baseL.length,candidateCount,maxCandidates}));
