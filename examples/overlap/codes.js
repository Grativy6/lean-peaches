// Fixed-width messages for at most 32 rows. Every intermediate product in
// choose() stays below 32 * C(32,16), well within exact integer arithmetic.
const OverlapCodes = (() => {
  function choose(n, r) {
    if (r > n || r < 0) return 0;
    let count = 1;
    for (let i = 1; i <= Math.min(r, n - r); i++) count = count * (n - i + 1) / i;
    return count;
  }

  function width(count) {
    let b = 0;
    while (2 ** b < count) b++;
    return b;
  }

  function word(index, size) {
    const b = width(size);
    return b === 0 ? "" : index.toString(2).padStart(b, "0");
  }

  // Enumerate sets by their largest differing row (colex order).
  // rows is an increasing list of zero-based positions.
  function rank(rows) {
    return rows.reduce((sum, row, i) => sum + choose(row, i + 1), 0);
  }

  function unrank(n, r, index) {
    if (index < 0 || index >= choose(n, r)) throw new RangeError("Unused code");
    const rows = [];
    for (let j = n - 1; r > 0; j--) {
      const cost = choose(j, r);
      if (cost <= index) {
        rows.push(j);
        index -= cost;
        r--;
      }
    }
    return rows.reverse();
  }

  function options(n, r, s) {
    const low = Math.max(0, r + s - n), high = Math.min(r, s);
    const size = high - low + 1;
    return {low, high, size, joint: width(size),
      left: size === 1 ? 0 : width(choose(n, r)),
      right: size === 1 ? 0 : width(choose(n, s))};
  }

  function example(n, r, s, k, shift) {
    const {low, high, size} = options(n, r, s);
    if (k < low || k > high) throw new RangeError("Unreachable overlap");
    // The second list takes k of the first r rows and s-k of the remaining rows.
    const block = (start, length) =>
      Array.from({length}, (_, i) => (start + i + shift) % n).sort((a, b) => a - b);
    const a = block(0, r), b = block(r - k, s);
    return {a, b, both: a.filter(x => b.includes(x)), joint: word(k - low, size),
      left: size === 1 ? "" : word(rank(a), choose(n, r)),
      right: size === 1 ? "" : word(rank(b), choose(n, s))};
  }

  return {choose, width, rank, unrank, options, example};
})();
if (typeof module !== "undefined") module.exports = OverlapCodes;
