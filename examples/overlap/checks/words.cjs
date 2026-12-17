// Exhaust the displayed count settings and check the actual binary words.
const assert = require('node:assert/strict');
const {example, choose, width, rank, unrank, options} = require('../codes.js');
const number = bits => bits ? parseInt(bits, 2) : 0;
let tested = 0;
for (let n = 1; n <= 32; n++) {
  for (let r = 0; r <= n; r++) {
    const count = choose(n, r);
    if (n <= 12) {
      for (let i = 0; i < count; i++) {
        const rows = unrank(n, r, i);
        assert.equal(rank(rows), i);
        assert.equal(new Set(rows).size, r);
        assert.ok(rows.every(x => x >= 0 && x < n));
      }
    }
    assert.throws(() => unrank(n, r, count), RangeError);
    for (let s = 0; s <= n; s++) {
      const o = options(n, r, s);
      assert.equal(o.size, 1 + Math.min(r, s, n-r, n-s));
      assert.equal(o.joint, Math.ceil(Math.log2(o.size)));
      for (let k = o.low; k <= o.high; k++) {
        const w = example(n, r, s, k, (k+3) % n);
        assert.equal(w.both.length, k);
        assert.equal(new Set([...w.a, ...w.b]).size, r+s-k);
        assert.equal(number(w.joint)+o.low, k);
        assert.equal(w.joint.length, o.joint);
        assert.equal(w.left.length, o.left);
        assert.equal(w.right.length, o.right);
        if (o.size === 1) {
          assert.equal(w.left+w.right+w.joint, "");
        } else {
          assert.deepEqual(unrank(n,r,number(w.left)), w.a);
          assert.deepEqual(unrank(n,s,number(w.right)), w.b);
        }
        tested++;
      }
    }
  }
}
assert.equal(choose(17, 8), 24310);
assert.equal(width(choose(17, 8)), 15);
console.log(tested+" count settings passed. All subsets through 12 rows round-trip.");
