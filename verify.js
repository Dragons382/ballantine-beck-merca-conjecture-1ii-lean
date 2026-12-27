#!/usr/bin/env node
// Exact integer certificate. Run: node verify.js
const N=242060;
function* parts(n,min=1,a=[]){if(n===0){yield a;return}for(let i=min;i<=n;i++)yield* parts(n-i,i,a.concat(i))}
function key(a){const t=[];for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)for(let k=j+1;k<a.length;k++)t.push(a[i]*a[j]*a[k]);t.sort((x,y)=>x-y);return [t.join(","),t.every(x=>x%2===1),t.every((x,i)=>i===0||t[i-1]!==x)]}
function* oddFixed(n,k,lo=1,a=[],ones=0){if(k===0){if(n===0)yield a;return}for(let i=lo;i<=Math.floor(n/k);i+=2){if(i===1&&ones>=2)continue;yield* oddFixed(n-i,k-1,i,a.concat(i),ones+(i===1?1:0))}}
for(let n=21;n<=38;n++){let O=new Set,D=new Set;for(const a of parts(n)){const [s,o,d]=key(a);if(o)O.add(s);if(d)D.add(s)}if(O.size<D.size)throw Error("Failure at n="+n);console.log(n,O.size,D.size)}
const b=Array(101).fill(0);b[0]=1;for(let j=1;j<=100;j++)if(![1,2,3,4,6].includes(j))for(let i=100;i>=j;i--)b[i]+=b[i-j];
let smallMin=Infinity;for(let n=39;n<=100;n++){let L=n%2?0:Math.floor((n+2)/4)-1;for(const k of [3,6,27]){if((n-k)%2)continue;let seen=new Set,count=0;for(const a of oddFixed(n,k)){count++;seen.add(key(a)[0])}L+=count-seen.size}let delta=b[n-16]-L;smallMin=Math.min(smallMin,delta);if(delta<0)throw Error("Failure at n="+n)}console.log("39..100 PASS, min slack",smallMin);
const p=Array(N+1).fill(0n);p[0]=1n;
const pent=[];for(let k=1;k*(3*k-1)/2<=N;k++){pent.push([k*(3*k-1)/2,k%2===1]);pent.push([k*(3*k+1)/2,k%2===1]);}
for(let n=1;n<=N;n++){let s=0n;for(const [j,pos] of pent){if(j>n)break;s=pos?s+p[n-j]:s-p[n-j]}p[n]=s}
console.log("ordinary partitions computed");
const Q=Array(N+1).fill(0n);for(let n=0;n<=N;n++){let s=p[n];for(const [j,pos] of pent){if(2*j>n)break;s=pos?s-p[n-2*j]:s+p[n-2*j]}Q[n]=s}
for(const d of [1,2,3,4,6])for(let n=d;n<=N;n++)Q[n]-=Q[n-d];
console.log("allowed distinct partitions computed");
const L=Array(N+1).fill(0n),R=Array((N>>1)+1).fill(0n);R[0]=1n;const E=[1,2,3,6,27,486];for(let t=0;t<=486;t++){if(t>0)for(let i=t;i<R.length;i++)R[i]+=R[i-t];for(let j=0;j<=2;j++){let k=t+j;if(!E.includes(k))continue;const a=3*t+j;for(let n=a;n<=N;n+=2)L[n]+=R[(n-a)/2]}}
let min=null,minn=0;for(let n=101;n<=N;n++){let d=Q[n-16]-L[n];if(d<0n)throw Error("Failure at n="+n);if(min===null||d<min){min=d;minn=n}}
console.log("101.."+N+" PASS",N-100,"cases; min slack",min.toString(),"at",minn);
console.log("FINITE VERIFICATION PASSED — the proved injection covers the remaining infinite tail");
