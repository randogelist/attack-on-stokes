// Exact log-series signs in R8 #84 bin entropy bound.
let gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
let R=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);let g=gcd(n,d);return [n/g,d/g]};
let add=(x,y)=>R(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
let mul=(x,y)=>R(x[0]*y[0],x[1]*y[1]),inv=x=>R(x[1],x[0]);
let sub=(x,y)=>add(x,R(-y[0],y[1])),lt=(x,y)=>x[0]*y[1]<y[0]*x[1];
let L=R(35527773,100000000),U=R(35527774,100000000),a=R(963,2000);
function logbounds(x){
 let z=mul(sub(x,R(1)),inv(add(x,R(1)))),z2=mul(z,z),p=z,s=R(0);
 for(let j=0;j<=20;j++){s=add(s,mul(R(2,2*j+1),p));p=mul(p,z2)}
 let tail=mul(mul(R(2,43),p),inv(sub(R(1),z2)));
 return [s,add(s,tail)]
}
let [_,up]=logbounds(add(R(1),inv(L))),[lo]=logbounds(inv(a));
let M=add(sub(U,R(1)),mul(a,up)),mass=mul(a,add(R(1),lo));
let result={rootbounds:lt(add(mul(L,L),L),a)&&lt(a,add(mul(U,U),U)),negative:lt(M,R(-6,100000)),positive:lt(add(R(5,6),R(7,100000)),mass)};
console.log(JSON.stringify(result));
if(!Object.values(result).every(Boolean))throw Error("unexpected sign");
