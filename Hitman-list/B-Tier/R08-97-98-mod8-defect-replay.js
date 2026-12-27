// Exact finite sanity replay of R8 mod-8 squarefree divisor-defect detectors.
// Full algebraic proof in R08-90-99.txt. Enumeration is not a prime-infinitude result.
let C=100000,spf=new Int32Array(C+5);
for(let i=2;i<spf.length;i++)if(!spf[i]){
 spf[i]=i;if(i*i<spf.length)for(let j=i*i;j<spf.length;j+=i)if(!spf[j])spf[j]=i
}
function f(n){let out=[];while(n>1){let p=spf[n];if(!p)throw Error("bad n");n/=p;if(n%p===0)return null;out.push(p)}return out}
function dm8(fs){let sigma=1,phi=1,n=1;for(let p of fs){sigma=sigma*((p+1)%8)%8;phi=phi*((p-1)%8)%8;n=n*(p%8)%8;}return (sigma+phi-2*(n+1)+32)%8}
let ans={cousinRows:0,cousinPrimePairs:0,cousinDefectZero:0,quadRows:0,primeQuads:0,quadDefectZero:0,failures:0};
for(let m=5;m<=C;m+=2){
 let a=f(m-2),b=f(m+2);if(!a||!b)continue;
 ans.cousinRows++;let target=a.length===1&&b.length===1,pred=dm8([...a,...b])===0;
 if(target)ans.cousinPrimePairs++;if(pred)ans.cousinDefectZero++;if(target!==pred)ans.failures++;
}
for(let m=15;m<=C;m+=30){
 let a=f(m-2),b=f(m+2),c=f(m-4),d=f(m+4);if(!a||!b||!c||!d)continue;
 ans.quadRows++;let target=[a,b,c,d].every(x=>x.length===1),pred=dm8([...a,...b])===0&&dm8([...c,...d])===0;
 if(target)ans.primeQuads++;if(pred)ans.quadDefectZero++;if(target!==pred)ans.failures++;
}
console.log(JSON.stringify(ans));
if(ans.cousinRows!==32250||ans.cousinPrimePairs!==1216||ans.cousinDefectZero!==1216||ans.quadRows!==2696||ans.primeQuads!==37||ans.quadDefectZero!==37||ans.failures)throw Error("unexpected replay");
