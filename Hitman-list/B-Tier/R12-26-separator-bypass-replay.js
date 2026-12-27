// R12 Erdős128 separator bypass exact boundary checks.
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
function Q(a,b=1n){a=BigInt(a);b=BigInt(b);let g=gcd(a,b);return[a/g,b/g]}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>mul(a,Q(b[1],b[0])),lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
function f(q,s){let t=div(s,sub(Q(1),s));return mul(add(mul(sub(Q(1),t),q),mul(t,Q(1,4))),add(sub(Q(1,2),s),mul(s,s)))}
for(let [q,num] of [[Q(23,1000),103],[Q(27,1024),86],[Q(1,50),116]]){
let z=f(q,Q(num,1000));if(!lt(z,Q(1,50)))throw Error('threshold');
// for s<=bound, A(s) increasing and m(s)=.5-s+s^2 decreasing;
// derivative >=(.25-q)*m(bound)-A(bound)>0.
let b=Q(num,1000),t=div(b,sub(Q(1),b));let A=add(mul(sub(Q(1),t),q),mul(t,Q(1,4))),m=add(sub(Q(1,2),b),mul(b,b)),der=sub(mul(sub(Q(1,4),q),m),A);if(!lt(Q(0),der))throw Error('monotonicity');
console.log(JSON.stringify({q:q.map(String),num,value:z.map(String),next:f(q,Q(num+1,1000)).map(String),derLower:der.map(String)}));}
