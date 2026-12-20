"use strict";
// Fixed-point lower bounds for the 26 fourth powers. All comparisons use integers.
function checkPrefix(scale) {
  const N=31**4;
  const composite=new Uint8Array(N+1);
  let first=0n, second=0n;
  const rows=[];
  let m=6, c5=1n;
  for(let n=1;n<=N;n++){
    if(n===m**4){
      const k=BigInt(m),x=BigInt(n);
      const total=x*first-second;
      const lhs=693147n*total;
      const rhs=BigInt(scale)*1000n*(500n*k**8n-917n*k**6n);
      rows.push({m,first:String(first),second:String(second),
        weight:String(total),slack:String(lhs-rhs),ok:lhs>=rhs});
      m++;
    }
    if(n<2||composite[n])continue;
    for(let i=n*n;i<=N;i+=n)composite[i]=1;
    const p=BigInt(n);
    const wt=BigInt((p**BigInt(scale)).toString(2).length-1);
    first+=wt;second+=p*wt;
    if(n<625)c5*=p**(625n-p);
  }
  return {scale,rows,belowCap:c5<2n**261110n,baseCheck:2n**214n * 25n**1000n < 29n**1000n,exponentCheck:8n*261110n*1000n<214n*5n**10n};
}

// Evaluate the second, gcd-based filter from the optional Lean module.
// Integer residues are bounded by p before conversion to Number.
function compareMoments(rows) {
  let fac=1n, i=0, x=0n, y=0n;
  for (let p=2; p<31**4; p++) {
    if (p<=962) fac *= BigInt(p-1);
    let a=p, b=Number(fac % BigInt(p));
    while (b!==0) [a,b]=[b,a%b];
    if (a===1) {
      const w=BigInt((BigInt(p)**128n).toString(2).length-1);
      x+=w;
      y+=w*BigInt(p);
    }
    if (p+1===rows[i].m**4) {
      if (x!==BigInt(rows[i].first) || y!==BigInt(rows[i].second))
        throw new Error("Moment mismatch at m="+rows[i].m);
      i++;
    }
  }
  if (i!==26) throw new Error("Missing row");
  return i;
}

function verifySharp() {
  const r = checkPrefix(128);
  if (r.rows.length !== 26 ||
      !r.rows.every((row,i) => row.m === i+6 && row.ok && BigInt(row.slack) >= 0n) ||
      !r.belowCap || !r.baseCheck || !r.exponentCheck) {
    throw new Error("Failed a prefix or m=5 comparison");
  }
  // Common denominator for the discrete upper bound at m=32.
  const d = 3000n * 2n**30n;
  const num = 2n*d/3n + d/20n + 3n*d/(20n*32n) + 16n*d/2n**20n +
    4n*d/2n**30n + 7n*198n*d/(5n*1024n);
  if (1000n*num >= 993n*d ||
      993n*(3n*1024n) >= 1000n*(3n*1024n-8n) ||
      917n*(3n*36n) >= 1000n*(3n*36n-8n)) {
    throw new Error("Insufficient margin in the logarithmic comparison");
  }
  return {...r, matchedGcdRows:compareMoments(r.rows), tailAt32: String(num)+"/"+String(d), status:"PASS"};
}
console.log(JSON.stringify(verifySharp(), null, 2));
