'use strict';
// Exact integer comparisons for the analytic bounds. Independent of the trace check.
const check = require('node:assert/strict');
const pow = (b, k) => BigInt(b) ** BigInt(k);
// [sum_0^n x^i/i!, tail upper bound] with a common denominator for x = a/b > 0.
function expBox(a,b,n=40) {
  a=BigInt(a); b=BigInt(b);
  let num=1n, den=1n, term=1n;
  for(let i=1n;i<=BigInt(n);i++){
    term*=a; num=num*b*i+term; den*=b*i;
  }
  const u=b*BigInt(n+1)-a; check(u>0n);
  return [num*u,num*u+term*a,den*u];
}
function above(a,b,c,d=1){
  const [lo,,q]=expBox(a,b);
  check(lo*BigInt(d)>q*BigInt(c));
}
function below(a,b,c,d=1){
  const [,hi,q]=expBox(a,b);
  check(hi*BigInt(d)<q*BigInt(c));
}
below(2,3,2); above(7,10,2); above(11,10,3); below(9,2,100);
above(5,1,100); above(1,2,13,8); below(1,2,5,3);
above(67,25,130,9); above(14,5,16); above(12,1,100000);
above(28,1,10000); above(13,1,10000); above(1,1,5,2);
// The average bound is less than 9/20 for a >= 13.
// sqrt(pi)/4 < 89/200, using pi < 22/7. sqrt(a)e^(-a)/2 < 1/200.
check(22n*200n**2n < 7n*16n*89n**2n);
check(9n**2n*42n < 20n**2n*3n**2n);
check(9n**2n*165n*100n < 20n**2n*8n*21n**2n);
// Bound both parts of the filtered angular integral with pi > 3 or pi > 3.14.
function part(D,piA,piB,c,d){
  check(pow(169*10*piB*d,2)*84n < pow(42*3*piA*c,2)*BigInt(84-D));
}
part(12,3,1,49,10); check(174n*10n<4096n);
part(3,314,100,437,100); check(174n*4n*100n<3n*100000n);
check(374n**2n<4n*400n*91n);
check(169*43<42*174);
// Rounding and prime estimates.
check(pow(3,4)<pow(2,9)); check(pow(3,4)*pow(5,9)>pow(8,9));
check(22* (67*3+25)*10 < 133*5*25*3); // (22/5)(67/25+1/3)<133/10
check(22*(14*3+5)<14*5*5*3); // (22/5)(14/5+1/3)<14
let worst=0n,scale=10n**9n,where=0;
for(let m=1;m<=115;m++){
  const h=Math.floor(m/2);
  const c=m<100?55n:37n;
  const u=c*pow(7,m)+3n*pow(6,m)+84n*BigInt(h)*pow(7,h)*pow(6,m-h);
  const v=1280n*pow(m,3)*pow(6,m);
  check(u<v);
  const ratio=(u*scale+v-1n)/v;
  if(ratio>worst){worst=ratio;where=m;}
}
console.log('PASS  divisor budgets 1..115; largest ratio at m='+where+' <= '+worst+'/'+scale);
for(let k=1;k<=144;k++){
  const c=k<100?3860n:k<=130?133n:140n;
  const bound=B=>check(c*pow(7,k)<10n*1024n*B*pow(k,3)*pow(6,k));
  if(k<=130) bound(3n);
  bound(21n);
}
console.log('PASS  all monic orders 1..130 and cubic orders 1..144');
console.log('PASS  auxiliary rational inequalities and exponential enclosures');
for(let K=1;K<=102;K++){
  const r=K<=96?64n:320n;
  check(39n*15n*pow(15,K)<4n*r*pow(290*K,3)*pow(11,K));
}
console.log('PASS  registry difference budgets through m=28129 and m=29869');
