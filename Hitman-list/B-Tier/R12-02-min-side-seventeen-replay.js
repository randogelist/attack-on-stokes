// R12 #02: exact rational paired-core min-side-13 through 17 receiver.
// Generic k>=2 controlled in closed form; only exception squares and later k1 charges here.
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]};
const plus=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
const sub=(a,b)=>plus(a,Q(-b[0],b[1]));
const div=(a,b)=>mul(a,Q(b[1],b[0]));
const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
const min=(a,b)=>lt(a,b)?a:b,max=(a,b)=>lt(a,b)?b:a;
const pow=(a,k)=>Q(a[0]**BigInt(k),a[1]**BigInt(k));
const falling=(n,d)=>{let r=1n;for(let i=0;i<d;i++)r*=BigInt(n-i);return r};
const choose=(n,k)=>k>n?0n:falling(n,k)/falling(k,k);
const w=(R,j)=>Q((2n**BigInt(2*j-1))-1n,2n**BigInt(2*j-2)*falling(R,2*j-2));
const sum=(a)=>a.reduce(plus,Q(0));
const C=[0,0,8n,24n],K=[0,0,1n,8n];for(let j=4;j<=20;j++){C[j]=2n*C[j-1]*BigInt(2*j-3);K[j]=C[j]*falling(j-1,j-1)/BigInt(2*j);}
const ab={3:[60840,40291],4:[62841,39624],5:[64613,39181],6:[66208,38862],7:[67648,38622],8:[68964,38434],9:[70180,38282],10:[71313,38156],11:[72363,38051],12:[73354,37961]};
for(let j=13;j<=20;j++) ab[j]=ab[12];
for(let j=3;j<=20;j++)for(let k=1;k<=j;k++){let [a,b]=ab[j];if(BigInt(a+b*k)**BigInt(k)<falling(k,k)*100000n**BigInt(k))throw Error('slope');}
const f=(j,x)=>pow(plus(Q(ab[j][0],100000),mul(Q(ab[j][1],100000*j),x)),j);
for(let m of [13,14,15,16,17]){let R=2*m-2,E=m*m,T=BigInt(m*(m-1)/2);
 let M=1000000000;for(let i=0;i<=m;i++)for(let j=0;j<=m-i;j++)for(let k=0;k<=m-i-j;k++){let v=[i,j,k,m-i-j-k];let L=720*v.reduce((s,n)=>s+Number(choose(n,3)),0)-48*v.reduce((s,n)=>s+Number(choose(n,2))*(m-n),0)+80*(v[0]*v[1]*v[2]+v[0]*v[1]*v[3]+v[0]*v[2]*v[3]+v[1]*v[2]*v[3]);M=Math.min(M,L);}
 console.log('M',m,M);
 const pair=(S,j)=>mul(Q(BigInt(C[j])*choose(m-2,j-2)**2n*falling(j-2,j-2),2n*choose(j,2)),plus(mul(Q(m-2,2*m),S),Q(1,2)));
 const br=(a,b,j)=>{const l=max(Q(0),plus(sub(a,Q(E)),Q(j*j))),h=min(b,Q(j*j)),z=mul(Q(j*j,E),b);if(lt(z,l)||lt(h,z)||!lt(l,h))throw Error('secant');return mul(div(Q(BigInt(C[j])*choose(m,j)**2n,2),a),div(plus(mul(sub(h,z),f(j,l)),mul(sub(z,l),f(j,h))),sub(h,l)))};
 let mx=sum([mul(Q(m-1),w(R,2)),...Array.from({length:m-2},(_,i)=>mul(pair(Q(1),i+3),w(R,i+3)))]),arg='S<=1';if(!lt(mx,Q(1)))throw Error(arg);
 for(let i=100;i<100*E;i++){const a=Q(i,100),b=Q(i+1,100),u=max(Q(3,2),sub(mul(a,Q(2,m)),Q(m))),lb=mul(Q(4),mul(u,sub(u,Q(3))));const bterm=lt(lb,Q(0))?mul(min(Q(m-1),div(mul(Q(-T),lb),mul(Q(2),a))),w(R,2)):div(mul(Q(-T),lb),mul(Q(2*R*(R-1)),b));
 const total=sum([bterm,...Array.from({length:m-2},(_,k)=>{let j=k+3,c=min(pair(b,j),br(a,b,j));if(j===3)c=min(c,max(Q(0),div(plus(Q(-BigInt(M)*choose(m,3)),mul(Q(480n*choose(m-1,2)**2n),sub(Q(E),a))),mul(Q(2),a))));return mul(c,w(R,j))})]);if(!lt(total,Q(1)))throw Error('interval '+m+':'+i);if(lt(mx,total)){mx=total;arg=i;}}
 console.log('max',m,arg,mx.map(String).join('/'));for(let R1 of [R+1,R+2]){let v=Math.floor(R1/2),x=sum([mul(Q(m-1),w(R1,2)),...Array.from({length:m-2},(_,i)=>{let j=i+3;return mul(Q(BigInt(K[j])*choose(m-1,j-1)*choose(v,j-1)),w(R1,j))})]);if(!lt(x,Q(1)))throw Error('k1 later');console.log('later',R1,x.map(String).join('/'));}
}
