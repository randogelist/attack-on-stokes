'use strict';
// node wx22-pair-replay.js 8000
// Orthogonality: z divides |x*phi(y)-y*phi(x)|, so largest radical has no input cutoff.
// Outputs exact counts. Integers and products used in arithmetic are < 2^53.
function run(N) {
  if(!Number.isInteger(N)||N<2||N>8000) throw Error('N out of range');
  const L=N*N, spf=new Uint16Array(L+1), sf=new Uint8Array(N+1), phi=new Uint32Array(N+1), list=[];
  for(let p=2;p*p<=L;p++) if(!spf[p]) for(let d=p*p;d<=L;d+=p) if(!spf[d]) spf[d]=p;
  for(let n=2;n<=N;n++) {
    const p=spf[n]||n,j=n/p;
    if(j===1){phi[n]=p-1;sf[n]=1;}
    else if(sf[j]&&j%p){phi[n]=phi[j]*(p-1);sf[n]=1;}
    if(sf[n])list.push(n);
  }
  function gcd(a,b){while(b){let r=a%b;a=b;b=r;}return a;}
  function sq(n){let r=Math.floor(Math.sqrt(n));while(r*r>n)--r;while((r+1)*(r+1)<=n)++r;return r*r===n;}
  let pairs=0,divisors=0,admissible=0,aboveOldCBound=0,oneSquare=0,twoSquares=0,threeSquares=0,maxZ=0,checksum=0;
  const hits=[], primes=new Uint32Array(10), zs=new Uint32Array(1024), fzs=new Uint32Array(1024);
  for(let xi=0;xi<list.length;xi++){const x=list[xi],fx=phi[x];for(let yi=xi+1;yi<list.length;yi++){
    const y=list[yi],fy=phi[y];if(gcd(x,y)!==1)continue;
    pairs++;
    const c=x*fy-y*fx,D=Math.abs(c);
    if(!D)throw Error('distinct totient ratios expected');
    if(D<=y)continue;
    let n=D,k=0;
    while(n>1){let p=spf[n]||n;primes[k++]=p;do{n/=p;}while(n%p===0);}
    let end=1;zs[0]=fzs[0]=1;
    for(let i=0;i<k;i++){let p=primes[i];for(let j=0;j<end;j++){zs[end+j]=p*zs[j];fzs[end+j]=(p-1)*fzs[j];}end*=2;}
    for(let i=1;i<end;i++){
      const z=zs[i];if(z<=y)continue;
      divisors++;checksum=(checksum+z)%1000000007;
      if(gcd(z,x*y)!==1)continue;
      admissible++;if(z>maxZ)maxZ=z;
      const fz=fzs[i],a=y*fz-z*fy,b=z*fx-x*fz,aa=Math.abs(a),bb=Math.abs(b),cc=D;
      if(!a||!b)throw Error('nonzero minors expected');
      const u=gcd(aa,gcd(bb,cc)),A=x*(aa/u),B=y*(bb/u),C=z*(cc/u);
      if(Math.max(A,B,C)>64000000000000)aboveOldCBound++;
      if(!sq(C))continue;
      oneSquare++;
      if(!sq(B))continue;
      twoSquares++;
      if(!sq(A))continue;
      threeSquares++;hits.push({x,y,z,A,B,C});
    }
  }}
  return {N,pairs,divisors,admissible,aboveOldCBound,oneSquare,twoSquares,threeSquares,maxZ,checksum,hits};
}

console.log(JSON.stringify(run(Number(process.argv[2]||8000)),null,2));
