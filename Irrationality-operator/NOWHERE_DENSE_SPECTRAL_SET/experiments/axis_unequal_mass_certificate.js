// Same-dimensional unequal-size binary coarse fibers for a q=4 lift.
// L and M are disjoint spectra (M=L XOR 97). X and Y are a Boolean
// split of A union (A XOR 8); each contains full coordinate-0 pairs.
// Integer zero/sum/difference conditions are exactly the ones used
// in the paired high/low digit Fourier factorization.
const X=[894,895,886,887,732,733,724,725,1464,1465,1456,1457,900,901,908,909],Y=[0,1,8,9,304,305,312,313,1814,1815,1822,1823,1752,1753,1744,1745,1198,1199,1190,1191,66,67,74,75,366,367,358,359,738,739,746,747],L=[0,1,2,5,8,17,33,65,129,256,512,1022,1112,1176,1224,1233,1241,1240,1243,1244,1272,1497,1753,1831],M=[97,96,99,100,105,112,64,32,224,353,609,927,1081,1273,1193,1200,1208,1209,1210,1213,1177,1464,1720,1862];
const N=2048;function fwht(X){let a=new Int16Array(N);for(const x of X)a[x]=1;
 for(let h=1;h<N;h*=2)for(let i=0;i<N;i+=2*h)for(let j=i;j<i+h;j++){
  let p=a[j],q=a[j+h];a[j]=p+q;a[j+h]=p-q}return a}
const f=fwht(X),g=fwht(Y);
const zero=new Set(),sum=new Set(),diff=new Set();let rows={zero:0,sum:0,diff:0};
for(let l of [...L,...M])for(let m of [...L,...M])if((l^m)&1){
 const d=l^m;zero.add(d);rows.zero++;if(f[d]||g[d])throw Error('unequal axis zero failed')}
for(let S of [L,M])for(let l of S)for(let m of S)if(l!==m&&!(1&(l^m))){
 const d=l^m;sum.add(d);rows.sum++;if(f[d]+g[d]!==0)throw Error('within sum failed')}
for(let l of L)for(let m of M)if(!(1&(l^m))){
 const d=l^m;diff.add(d);rows.diff++;if(f[d]-g[d]!==0)throw Error('cross difference failed')}
if(L.some(l=>M.includes(l)))throw Error('non-disjoint spectra');
if(X.length!==16||Y.length!==32||new Set([...X,...Y]).size!==48)throw Error('bad mass');
const mask=S=>[...S].reduce((a,b)=>a|(1n<<BigInt(b)),0n).toString();
console.log(JSON.stringify({X,Y,L,M,rows,zeroDifferences:zero.size,sumDifferences:sum.size,diffDifferences:diff.size,
 zeroMask:mask(zero),sumMask:mask(sum),diffMask:mask(diff)}));
