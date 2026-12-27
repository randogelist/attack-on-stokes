// R11 Sheehan: exact reverse-word orbit verification only, not chord realization.
const word='habhbchcdhahd', n=word.length;
const pos={};for(let i=0;i<n;i++)(pos[word[i]]??=[]).push(i);
if([...word].some((x,i)=>x===word[(i+1)%n]))throw Error('adjacent duplicate');
const sigma=Array(n);for(let idx of Object.values(pos))for(let j=0;j<idx.length;j++)sigma[idx[j]]=idx[(j+idx.length-1)%idx.length];
const pi=sigma.map(i=>(i+1)%n);let orbit=[],seen=new Set();for(let x=0;!seen.has(x);x=pi[x]){seen.add(x);orbit.push(x)}
if(orbit.length!==n)throw Error('not Hamilton monodromy');
const result={word,counts:Object.fromEntries(Object.entries(pos).map(([k,v])=>[k,v.length])),pi,orbit};console.log(JSON.stringify(result));
