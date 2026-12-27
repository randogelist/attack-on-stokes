// Exact degree histogram pruning, order 10, paper computation only.
const Q=10000n,TARGET=56065n, pow=(a,b)=>a**BigInt(b);
let total=0,first=0,second=0,minM=101,maxM=0,minR=1001,maxR=0,lower=[];
function check(row){
 total++; if(row[0]===row[9])return;
 let M=row.reduce((a,b)=>a+b,0),R=row.reduce((a,b)=>a+b*b,0);
 let m=BigInt(M),r=BigInt(R);
 if(pow(m,9)<=TARGET*pow(9n,9))return;
 let l=m*Q/9n,h=m*Q,C=TARGET*pow(8n,8)*pow(Q,9);
 while(h-l>1n){let z=(h+l)/2n;if(z*pow(m*Q-z,8)>C)l=z;else h=z}
 let U=h; if(r*Q>10n*U)return;
 first++;
 let S=(r-m)/2n,a=S/45n,b=S%45n,trace=r+2n*((45n-b)*a*a+b*(a+1n)*(a+1n));
 let num=z=>(m*m-trace)*Q*Q-2n*m*Q*z+2n*z*z+10000n;
 let B=num(r*Q/10n);let B2=num(U);if(B2>B)B=B2;
 if(B<=0n||U*pow(B,4)<=TARGET*Q*pow(56n*Q*Q,4))return;
 second++;minM=Math.min(minM,M);maxM=Math.max(maxM,M);minR=Math.min(minR,R);maxR=Math.max(maxR,R);if(M===36)lower.push(row.join(','));
}
function walk(row,d){if(row.length===10){check(row);return}for(let i=d;i<=10;i++)walk([...row,i],i)}
walk([],1); const result={total,first,second,minM,maxM,minR,maxR,lower};
console.log(JSON.stringify(result));
