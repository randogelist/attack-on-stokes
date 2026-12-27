// R10 Erdős563 nested pool coefficients, exact rational margin checks.
const t=[287,18,21,29,33,32,28,30,28,29,20,27].map(BigInt);
const ds=[1358,1399,1447,1510,1574,1631,1677,1723,1760,1795,1822].map(BigInt);
const us=[337,328,316,300,283,266,250,234,219,204,192].map(BigInt);
let R=2000000000n+2000n*(1000n-t[0])**2n, D=0n,s=1000n;const P=[];
for(let j=0;j<t.length;j++){s-=t[j];D+=3n*t[j]*s*s;P.push(D);if(j>0)R-=(2000n-ds[j-1])*(2n*t[j]*s+t[j]*t[j]);}
D+=s**3n;const ZN=2n*D*2000000000n**2n,ZD=3000000000n*R*R;
if(ZN*1000n<=252n*ZD)throw Error('threshold');
const margins=[];
for(let j=0;j<ds.length;j++){
const k=2000n-ds[j],u=us[j], CN=8n*u*u*(1000n-u)*1000000000n,CD=(k*1000000n+(4000n-k)*u*u)**2n;
const margin=CN*ZD*(D-P[j])-CD*ZN*D;if(margin<=0n)throw Error('failed nested '+j);
margins.push(margin.toString());
}
console.log(JSON.stringify({R:R.toString(),D:D.toString(),P:P.map(String),z:Number(ZN)/Number(ZD),margins}));
