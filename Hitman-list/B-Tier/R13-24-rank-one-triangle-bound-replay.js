// R13 #24 Neumann series bound at maximum weight 1/12.
const Pn=1n,Pd=12n,Cn=19n,Cd=24n;
const Q=(a,b=1n)=>[BigInt(a),BigInt(b)],add=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]],neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>[a[0]*b[0],a[1]*b[1]],div=(a,b)=>mul(a,[b[1],b[0]]);
function gcd(a,b){return b?gcd(b,a%b):a<0n?-a:a}
let P=Q(Pn,Pd),C=Q(Cn,Cd),p2=mul(P,P),p3=mul(p2,P),g2=mul(add(Q(2),mul(Q(6),P)),p2),tail=div(mul(mul(Q(14),add(Q(19),mul(Q(20),P))),p3),sub(Q(1),C)),bound=sub(sub(sub(Q(1),P),g2),tail);let g=gcd(...bound);bound=bound.map(x=>x/g);if(bound[0]<=0n)throw Error('nonpositive');console.log(bound.map(String));