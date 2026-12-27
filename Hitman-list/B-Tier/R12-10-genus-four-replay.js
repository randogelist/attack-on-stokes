// R12 #10 exact resultant certificate for P_q and P_q'.
// Each entry of the 11x11 Sylvester matrix has q-degree <=6;
// degree <=66, so 67 distinct exact evaluations prove polynomial identity.
function res(q){q=BigInt(q);let P=[(-6n*q**3n-3n)**2n-81n*q**3n-3n*(q**3n-1n),2n*(-6n*q**3n-3n)*(-6n*q*q)-108n*q*q,36n*q**4n-36n*q,2n*(-6n*q**3n-3n),-12n*q*q,0n,1n].reverse();let B=P.slice(0,6).map((a,i)=>a*BigInt(6-i));let n=11,M=Array.from({length:n},()=>Array(n).fill(0n));for(let i=0;i<5;i++)for(let j=0;j<7;j++)M[i][i+j]=P[j];for(let i=0;i<6;i++)for(let j=0;j<6;j++)M[5+i][i+j]=B[j];let prev=1n,sgn=1n;for(let i=0;i<n-1;i++){let k=i;while(k<n&&M[k][i]==0n)k++;if(k==n)return 0n;if(k!=i){[M[k],M[i]]=[M[i],M[k]];sgn=-sgn}for(let a=i+1;a<n;a++)for(let b=i+1;b<n;b++){let z=M[a][b]*M[i][i]-M[a][i]*M[i][b];if(z%prev)throw Error('Bareiss division');M[a][b]=z/prev}prev=M[i][i];for(let a=i+1;a<n;a++)M[a][i]=0n}return sgn*M[n-1][n-1]}
function rhs(q){let u=BigInt(q)**3n;return 20155392n*(u-1n)**2n*(9n-193266n*u+54489n*u**2n-10860n*u**3n+976n*u**4n-64n*u**5n)}
for(let q=0;q<=66;q++)if(res(q)!==rhs(q))throw Error('mismatch '+q);
console.log({evaluations:67,res7:String(res(7))});
