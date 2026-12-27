'use strict';
// Abstract coherent red successor h. R10 #56: direction-flip receiver,
// comparing direct mixed successor with base all-reverse first return.
function cycles(p){let c=0,seen=new Uint8Array(p.length);for(let i=0;i<p.length;i++)if(!seen[i]){c++;for(let j=i;!seen[j];j=p[j])seen[j]=1;}return c;}
function check(w,k,mask){const n=w.length,by=Array.from({length:k},()=>[]);w.forEach((v,i)=>by[v].push(i));const base=Array(n),direct=Array(n),rho=Array.from({length:n},(_,i)=>i);
for(let t=0;t<k;t++){const a=by[t],m=a.length,fw=(mask>>t)&1;for(let j=0;j<m;j++){let i=a[j];base[i]=(a[(j+m-1)%m]+1)%n;direct[i]=(a[(j+(fw?1:m-1))%m]+1)%n;if(fw)rho[i]=a[(j+2)%m];}}
for(let i=0;i<n;i++)if(base[rho[i]]!==direct[i])throw Error('factorization');
const A=rho.map((v,i)=>v!==i?i:-1).filter(i=>i>=0),idx=new Int32Array(n).fill(-1);A.forEach((i,j)=>idx[i]=j);
let c0=0,seen=new Uint8Array(n);for(let i=0;i<n;i++)if(!seen[i]){let miss=true;for(let j=i;!seen[j];j=base[j]){seen[j]=1;if(idx[j]>=0)miss=false;}if(miss)c0++;}
const R=A.map(i=>{let j=base[i];while(idx[j]<0)j=base[j];return idx[j];});
const p=A.map(i=>R[idx[rho[i]]]);const actual=cycles(direct),pred=c0+cycles(p);if(actual!==pred)throw Error(JSON.stringify({w,mask,actual,pred}));return actual;
}
const totals=[];let total=0,special3=0;
for(const [k,maxN] of [[2,11],[3,8],[4,7]]){let count=0;for(let n=k;n<=maxN;n++){for(let q=0;q<k**n;q++){let v=q,mask=0,w=[];for(let j=0;j<n;j++){let t=v%k;v=Math.floor(v/k);w.push(t);mask|=1<<t;}if(mask!==(1<<k)-1)continue;for(let s=0;s<(1<<k);s++){let c=check(w,k,s);if(k===3&&s===0&&n%2===1&&w.every((v,i)=>v!==w[(i+1)%n])){special3++;if(c!==1)throw Error('all-reverse parity subclass failure');}count++;}}}totals.push({k,count});total+=count;}
console.log(JSON.stringify({total,totals,special3,mismatches:0}));
