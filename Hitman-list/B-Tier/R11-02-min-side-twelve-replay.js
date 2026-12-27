// R11 #02: exact rational paired-core min-side-eight through twelve receiver.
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
const C=[0,0,8,24,240,3360,60480,1330560,34594560,1037836800,35286451200,1340885145600n,56317176115200n],K=[0,0,1,8,180,8064,604800,68428800,10897286400,2324754432000,640237370572800,221172909834240000n,93666727314800640000n];
const ab={3:[60840,40291],4:[62841,39624],5:[64613,39181],6:[66208,38862],7:[67648,38622],8:[68964,38434],9:[70180,38282],10:[71313,38156],11:[72363,38051],12:[73354,37961]};
for(let j=3;j<=12;j++)for(let k=1;k<=j;k++){let [a,b]=ab[j];if(BigInt(a+b*k)**BigInt(k)<falling(k,k)*100000n**BigInt(k))throw Error('slope');}
const f=(j,x)=>pow(plus(Q(ab[j][0],100000),mul(Q(ab[j][1],100000*j),x)),j);
for(let m of [8,9,10,11,12]){let R=2*m-2,E=m*m,T=BigInt(m*(m-1)/2);
 const pair=(S,j)=>mul(Q(BigInt(C[j])*choose(m-2,j-2)**2n*falling(j-2,j-2),2n*choose(j,2)),plus(mul(Q(m-2,2*m),S),Q(1,2)));
 const br=(a,b,j)=>{const l=max(Q(0),plus(sub(a,Q(E)),Q(j*j))),h=min(b,Q(j*j)),z=mul(Q(j*j,E),b);if(lt(z,l)||lt(h,z)||!lt(l,h))throw Error('secant');return mul(div(Q(BigInt(C[j])*choose(m,j)**2n,2),a),div(plus(mul(sub(h,z),f(j,l)),mul(sub(z,l),f(j,h))),sub(h,l)))};
 let mx=sum([mul(Q(m-1),w(R,2)),...Array.from({length:m-2},(_,i)=>mul(pair(Q(1),i+3),w(R,i+3)))]),arg='S<=1';if(!lt(mx,Q(1)))throw Error(arg);
 for(let i=100;i<100*E;i++){const a=Q(i,100),b=Q(i+1,100),u=max(Q(3,2),sub(mul(a,Q(2,m)),Q(m))),lb=mul(Q(4),mul(u,sub(u,Q(3))));const bterm=lt(lb,Q(0))?mul(min(Q(m-1),div(mul(Q(-T),lb),mul(Q(2),a))),w(R,2)):div(mul(Q(-T),lb),mul(Q(2*R*(R-1)),b));
 const total=sum([bterm,...Array.from({length:m-2},(_,k)=>{let j=k+3,c=min(pair(b,j),br(a,b,j));if(j===3)c=min(c,div(plus(Q(48n*choose(m,3)**2n),mul(Q(480n*choose(m-1,2)**2n),sub(Q(E),a))),mul(Q(2),a)));return mul(c,w(R,j))})]);if(!lt(total,Q(1)))throw Error('interval '+m+':'+i);if(lt(mx,total)){mx=total;arg=i;}}
 console.log('max',m,arg,mx.map(String).join('/'));for(let R1 of [R+1,R+2]){let v=Math.floor(R1/2),x=sum([mul(Q(m-1),w(R1,2)),...Array.from({length:m-2},(_,i)=>{let j=i+3;return mul(Q(BigInt(K[j])*choose(m-1,j-1)*choose(v,j-1)),w(R1,j))})]);if(!lt(x,Q(1)))throw Error('k1 later');console.log('later',R1,x.map(String).join('/'));}
}
for(let v=1;v<=12;v++){let x=Q(0);for(let j=2;j<=Math.min(v+1,12);j++)x=plus(x,Q(2n*BigInt(K[j])*choose(v,j-1)**2n,falling(2*v,2*j-2)));let y=sub(mul(Q(4,7),x),Q(8n*BigInt(v*v-v),7n*falling(2*v,2)));if(!lt(y,Q(1)))throw Error('generic');console.log('Q',v,x.map(String).join('/'),y.map(String).join('/'));}
function partitions(n,max=n,pre=[],acc=[]){if(n===0){acc.push(pre);return acc}for(let i=Math.min(n,max);i>=1;i--)partitions(n-i,i,[...pre,i],acc);return acc;}
for(let k of [4,5,6,7,8,9,10,11,12]){
 let minval=Math.min(...partitions(k).map(p=>p.reduce((a,x,i)=>a*Array.from({length:x},(_,j)=>1+2*(j-i)).reduce((x,y)=>x*y,1),1)));
 if(minval!==({4:-15,5:-105,6:-945,7:-10395,8:-135135,9:-2027025,10:-34459425,11:-654729075,12:-13749310575})[k])throw Error("content");
}
