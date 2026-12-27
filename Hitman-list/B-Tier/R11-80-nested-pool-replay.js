// Exact finite R11 replay; not Lean proof.
// R11 Erdős563 nested pool coefficients, exact rational margin checks.
const t=[279,8,7,8,8,7,7,6,7,6,8,8,7,7,8,8,7,7,8,8,7,7,6,7,7,7,6,6,7,6,7,7,6,7,7,7,6,6,7,6,7,7,7,6,6,7,6,7,6,6,7,7,6,7,6,6,6,7,7,6,8,6,7,6,7].map(BigInt),ds=[1340,1360,1377,1396,1414,1430,1446,1459,1475,1487,1504,1521,1535,1549,1564,1579,1592,1605,1619,1633,1645,1657,1667,1678,1689,1700,1709,1718,1728,1737,1747,1756,1764,1773,1782,1791,1798,1805,1813,1820,1828,1835,1843,1849,1855,1861,1867,1873,1879,1884,1890,1895,1900,1905,1910,1914,1918,1923,1927,1931,1936,1939,1943,1946].map(BigInt),us=[341,337,333,329,324,321,317,313,309,306,302,297,294,290,286,281,277,274,269,265,261,257,254,250,246,242,239,236,232,229,225,221,218,214,210,206,203,200,196,193,189,185,181,178,174,171,168,164,160,157,154,150,147,143,140,137,134,130,127,123,119,116,113,110].map(BigInt);
let R=2000000000n+2000n*(1000n-t[0])**2n, D=0n,s=1000n;const P=[];
if(t.length!==ds.length+1||ds.length!==us.length)throw Error('length mismatch')
for(let j=0;j<t.length;j++){s-=t[j];D+=3n*t[j]*s*s;P.push(D);if(j>0)R-=(2000n-ds[j-1])*(2n*t[j]*s+t[j]*t[j]);}
D+=s**3n;const ZN=2n*D*2000000000n**2n,ZD=3000000000n*R*R;
if(ZN*1000n<=256n*ZD)throw Error('threshold');
let min=null,idx=-1;
for(let j=0;j<ds.length;j++){
const k=2000n-ds[j],u=us[j], CN=8n*u*u*(1000n-u)*1000000000n,CD=(k*1000000n+(4000n-k)*u*u)**2n;
const margin=CN*ZD*(D-P[j])-CD*ZN*D;if(margin<=0n)throw Error('failed nested '+j);
if(min===null||margin<min){min=margin;idx=j}
}
console.log(JSON.stringify({R:R.toString(),D:D.toString(),s:s.toString(),z:Number(ZN)/Number(ZD),min:min.toString(),idx}));
