// Run with node check.mjs. Integer checks of the local certificates, independent of the scaling theorem.
import assert from 'node:assert/strict';
const cycle = [[0,1],[1,2],[2,3],[3,0]];
const ladder = [...Array.from({length:4},(_,i)=>[i,i+4]), ...[0,1,2,4,5,6].map(i=>[i,i+1])];
const examples = [
  [cycle, 0, [0,1,1,1], [0,1,0,1], [0,1], 6],
  [[...cycle,[2,4]], 0, [0,2,3,2,3], [0,1,2,1,0], [1,0], 8],
  [ladder, 0, [0,6,9,10,4,7,9,10], [0,2,2,1,1,2,1,1], [2,1], 10],
  [ladder, 1, [2,0,3,4,3,3,4,4], [1,0,1,1,1,2,2,0], [1,2], 11]
];
for (const [edges,root,w,h,pair,closed2] of examples) {
  const adj=w.map(()=>[]);
  for (const [x,y] of edges) {adj[x].push(y);adj[y].push(x);}
  const nr=w.map((_,i)=>i).filter(i=>i!==root);
  for(const x of nr) {
    assert.equal(h[x],adj[x].reduce((s,y)=>s+w[x]-w[y],0));
    assert(h[x]>=0 && h[x]<adj[x].length);
  }
  for(let mask=1;mask<(1<<nr.length);mask++) {
    const S=nr.filter((x,i)=>mask&(1<<i));
    assert(S.some(x=>h[x]>=adj[x].filter(y=>S.includes(y)).length));
  }
  const internal=edges.length-adj[root].length;
  const mass=h.reduce((a,b)=>a+b,0);
  assert.deepEqual([mass-internal,nr.reduce((s,x)=>s+adj[x].length-1-h[x],0)],pair);
  assert.equal(4*nr.length-2*internal-adj[root].length,closed2);
  console.log('root',root,'heights',h.join(' '),'surplus, deficit',pair,'subsets checked',(1<<nr.length)-1);
}
