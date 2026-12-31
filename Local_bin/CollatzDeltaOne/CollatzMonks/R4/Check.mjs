// Exact lower weights. The offset b stores the accumulated exponent.
const unit=100000n
const w=Array.from({length:73},(_,b)=>{
  if(2**b<=729)return 0
  let l=0n,h=unit+1n
  while(h-l>1n){
    const t=(l+h)/2n
    if(t**5n*2n**BigInt(3*b)<=unit**5n*729n**3n)l=t
    else h=t
  }
  return Number(l)
})
let v=[w.map(()=>0),w,w]
for(let j=1;j<=6;j++){
 const h=v.length
 v=Array.from({length:h*3},(_,x)=>Array.from({length:12*(6-j)+1},(_,b)=>{
  let t=0
  if(x%3)for(let a=x%3==1?2:1;a<=12;a+=2)t+=v[((2**a*x-1)/3)%h][b+a]
  if(!Number.isSafeInteger(t))throw Error("integer overflow")
  return t
 }))
}
const z=v.map(a=>a[0]),m=Math.min(...z.filter((a,i)=>i%3))
if(m<=Number(unit))throw Error("lower bound failed")
console.log({classes:z.filter((a,i)=>i%3).length, min:m, residue:z.indexOf(m), unit:Number(unit)})

// Validate the affine branch expressions directly from the Lean source.
// For i=9t+r and child s*t+u check coefficients and constant terms.
import { readFileSync } from 'node:fs'
const src=readFileSync(new URL('./Spine/Branch.lean',import.meta.url),'utf8')
const rows=[...src.matchAll(/refine ⟨(\d+)\*\(i\/9\)\+(\d+), (\d+)\*\(i\/9\)\+(\d+), \?_⟩/g)]
if(rows.length!==6)throw Error('wrong row count')
for(const [idx,row] of rows.entries()){
 const r=[0,2,3,5,6,8][idx], [a,b,c,d]=row.slice(1).map(Number)
 if(!(a<=c&&b<d&&c<=198&&d<22*(r+1)))throw Error('size')
 for(const [s,u] of [[a,b],[c,d]]){
  const q=s/6
  if(![1,2,4,8,16,32].includes(q)||3*s!==18*q||3*u+2!==q*(2*r+1)||
    (2*u+1)%3===0||s%3!==0)throw Error('edge')
 }
}
if(22**2>=2**9)throw Error('growth exponent')
console.log('All 12 affine edges checked for arbitrary quotients.')
