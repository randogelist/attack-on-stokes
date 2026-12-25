// Exact axis-compatible spectrum family in the literal Paley rectangle.
// These six spectra were selected by a compatibility clique search
// among 91 shared six-site trade spectra, with axis 245.
const A=[0,245,453,304,907,894,1814,2019,1581,1752,1115,1198,183,66,366,411,732,553,1464,1357,881,900,738,535], B=[245,304,907,894,2019,1752,1198,66,366,411,732,553,1464,1357,881,900,738,535,73,575,772,1042,1189,1495];
const spectra=[[0,1,2,4,8,16,32,64,128,256,512,1023,1112,1176,1224,1232,1240,1241,1242,1244,1272,1496,1752,1831],[0,1,2,4,16,32,64,128,1023,1112,1224,1232,1240,1242,1272,1496,1752,1831,781,841,844,1429,1685,1949],[0,1,2,8,64,128,256,512,1023,1112,1176,1224,1240,1241,1244,1272,1496,1752,62,963,969,1801,1821,1849],[0,2,4,8,16,32,256,512,1023,1112,1176,1224,1232,1241,1242,1244,1272,1831,449,705,961,1816,1881,1945],[1,2,4,8,16,32,64,128,512,1224,1232,1240,1241,1242,1244,1496,1752,1831,575,607,671,1336,1735,1991],[0,1,4,8,16,32,64,128,512,1023,1112,1232,1240,1242,1272,1496,1752,1831,87,341,1419,1422,1439,1487]];
const w=245,N=2048;
function fwht(X){let v=new Int16Array(N);for(const x of X)v[x]=1;
  for(let h=1;h<N;h*=2)for(let i=0;i<N;i+=h*2)for(let j=i;j<i+h;j++){
    let a=v[j],b=v[j+h];v[j]=a+b;v[j+h]=a-b;}return v}
const par=v=>{v^=v>>>16;v^=v>>>8;v^=v>>>4;return (0x6996>>>(v&15))&1};
const T=x=>(x&~1)|par(x&w), U=a=>(a&1)?a^(w^1):a;
const AA=[A.map(U),B.map(U)],LL=spectra.map(S=>S.map(T));
const FW=AA.map(fwht),V=new Set(),E=new Set();
for(let s=0;s<6;s++)for(let t=0;t<6;t++)for(let l of LL[s])for(let m of LL[t]){
 const v=l^m;
 if((s===t&&l!==m)||(v&1)){
   V.add(v);if(FW.some(f=>f[v]!==0))throw Error("bad zero difference");
 }
 if(s!==t&&!(v&1)){
   E.add(v);if(FW[0][v]!==FW[1][v])throw Error("bad common cross coefficient");
 }
}
const intersection=LL[0].filter(x=>LL.every(Y=>Y.includes(x)));
if(intersection.length)throw Error("nonempty intersection");
console.log(JSON.stringify({w,AA,LL,zeroDifferences:V.size,equalCrossDifferences:E.size,
  intersection,zeroMask:[...V].reduce((a,b)=>a|(1n<<BigInt(b)),0n).toString(),
  equalMask:[...E].reduce((a,b)=>a|(1n<<BigInt(b)),0n).toString()}));
