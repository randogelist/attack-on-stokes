// R13 #26 one-giant separator bypass exact endpoint checks.
const rat=(a,b=1n)=>[BigInt(a),BigInt(b)], add=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]],neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>[a[0]*b[0],a[1]*b[1]],sq=a=>mul(a,a);
function gcd(a,b){return b?gcd(b,a%b):a<0n?-a:a}
function reduce(a){let g=gcd(a[0],a[1]);return[a[0]/g,a[1]/g]}
function cost(q,b){return reduce(add(mul(q,sq(sub(rat(1),mul(rat(2),b)))),mul(rat(1,4),sq(b))))}
const tests=[[rat(23,1000),rat(39,1000),rat(23,100)],[rat(27,1024),rat(85,1000),rat(212,1000)],[rat(1,50),rat(0),rat(8,33)]];
for(let [q,l,u] of tests){let vals=[cost(q,l),cost(q,u)];for(let a of vals)if(50n*a[0]>a[1])throw Error('endpoint');console.log({q:q.map(String),bounds:[l.map(String),u.map(String)],values:vals.map(x=>x.map(String))});}