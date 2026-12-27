// R9 #03 exact grid upper bound. No Lean compilation or hash.
// For an interval [i/1000,(i+1)/1000], t²(10t−c−t²)^d/d^d
// is bounded by the endpoint square times the maximal parabola power.
function scan(c,d){
 let bestNum=0n,bestI=-1;
 const den=1000000n**BigInt(d+1)*BigInt(d)**BigInt(d);
 for(let i=0;i<10000;i++){
  const dist= i>=5000?i-5000:i+1<=5000?5000-i-1:0;
  let b=BigInt((25-c)*1000000-dist*dist);
  if(b<0n)continue;
  const num=BigInt(i+1)**2n*b**BigInt(d);
  if(num>bestNum){bestNum=num;bestI=i;}
 }
 return {c,d,bestI,numerator:bestNum.toString(),denominator:den.toString(),floor:(bestNum/den).toString(),strictlyBelow56065:bestNum<56065n*den};
}
console.log(JSON.stringify([scan(3,5),scan(4,6)]));
