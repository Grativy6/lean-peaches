#include "lift.hpp"
using S = set<V>;
using Capt = array<int, 5>;
V add(V p, V q, int s = 1) {
  for (int j = 0; j < 5; j++)
    p[j] = mod(p[j] + s * q[j]);
  return p;
}
V mul(V p, int k) {
  for (int &z : p)
    z = mod(z * k);
  return p;
}
bool impose(Lin &s, V x, V y, int r) {
  auto v = dot(x, y);
  v[8] = mod(v[8] - r);
  return s.push(v) && s.restrict7();
}
V X{0, 0, 0, 1, 0}, Y{0, 0, 0, 0, 1};
bool close(Lin &s, V v) {
  for (int i = 0; i < 3; i++) {
    Row r{};
    r[i] = v[3];
    r[i + 3] = v[4];
    r[8] = v[i];
    if (!s.push(r) || !s.restrict7())
      return false;
  }
  return impose(s, v, X, 0) && impose(s, v, Y, 0);
}
vector<V> known;
int F, T, O, L;
long long cnt[8]{};
long long nOct = 0, nT = 0;
bool tet(Lin s, const vector<V> &pts, vector<V> &cur, int start) {
  if (cur.size() == 4) {
    ++nT;
    V sum{};
    for (auto x : cur)
      sum = add(sum, x);
    if (!close(s, sum))
      return false;
    cerr << "success rank " << s.n << endl;
    return true;
  }
  for (int i = start; i + 4 - cur.size() <= pts.size(); i++) {
    V v = pts[i];
    Lin r = s;
    if (!impose(r, v, v, T))
      continue;
    bool ok = true;
    for (auto x : cur)
      if (!impose(r, x, v, mod(-T * inv[3]))) {
        ok = false;
        break;
      }
    if (!ok)
      continue;
    cur.push_back(v);
    if (tet(r, pts, cur, i + 1))
      return true;
    cur.pop_back();
  }
  return false;
}
int tests(Lin s, const vector<V> &B, V rel) {
  if (!close(s, rel))
    return 0;
  vector<V> pool = B;
  if (rel[3] || rel[4]) {
    int k = rel[3] ? 3 : 4;
    S z;
    for (auto &v : pool) {
      v = add(v, rel, mod(-v[k]));
      z.insert(v);
    }
    pool.assign(z.begin(), z.end());
  }
  S bag(pool.begin(), pool.end());
  int n = 0;
  vector<V> candidates;
  for (auto a : pool) {
    V neg = mul(a, -1);
    if (!bag.count(neg) || a >= neg)
      continue;
    Lin t = s;
    if (!impose(t, a, a, O))
      continue;
    ++n;
    candidates.push_back(a);
  }
  if (n < 3)
    return 1;
  bool oct = false;
  for (int i = 2; i < n; i++) {
    V a = candidates[i];
    Lin u = s;
    if (!impose(u, a, a, O))
      continue;
    for (int j = 1; j < i; j++) {
      auto b = candidates[j];
      Lin p = u;
      if (!impose(p, b, b, O) || !impose(p, a, b, 0))
        continue;
      for (int k = 0; k < j; k++) {
        auto c = candidates[k];
        Lin r = p;
        if (!impose(r, c, c, O) || !impose(r, a, c, 0) || !impose(r, b, c, 0))
          continue;
        oct = true;
        nOct++;
        vector<V> tt;
        for (auto d : pool) {
          Lin m = r;
          if (impose(m, d, d, T))
            tt.push_back(d);
        }
        vector<V> cur;
        if (tt.size() >= 4 && tet(r, tt, cur, 0))
          return 3;
      }
    }
  }
  return oct ? 2 : 1;
}
void check(V H, V a, V b, V c, V d, int id, int m) {
  vector<V> arrows{a, b, c, d};
  Lin start{};
  if (!impose(start, X, X, L))
    return;
  for (auto v : arrows)
    if (!impose(start, v, v, L))
      return;
  S pool;
  for (int i = 0; i < 16; i++) {
    V offset{};
    for (int j = 0; j < 4; j++)
      if (i >> j & 1)
        offset = add(offset, arrows[j], 2);
    for (auto y : known)
      pool.insert(add(y, offset));
  }
  vector<V> pts(pool.begin(), pool.end());
  S cond{{}};
  for (auto x : pts)
    for (auto y : pts) {
      V v = add(x, y);
      if (!v[3] && !v[4])
        continue;
      v = mul(v, inv[v[3] ? v[3] : v[4]]);
      cond.insert(v);
    }
  int best = 0;
  cnt[5] += cond.size();
  for (auto v : cond) {
    int result = tests(start, pts, v);
    best = max(best, result);
    cnt[result]++;
    if (result == 3) {
      cout << id << " " << m << " ";
      for (auto q : v)
        cout << q << " ";
      cout << endl;
    }
  }
  cerr << id << " " << m << " " << cond.size() << " " << best << endl;
}
int main(int argc, char **argv) {
  assert(argc == 2);
  P = atoi(argv[1]);
  assert(P > 10000 && P < 11000);
  inv[1] = 1;
  for (int i = 2; i < P; i++)
    inv[i] = P - P / i * inv[P % i] % P;
  int phi = 1;
  while (phi < P && mod(phi * phi - phi - 1))
    phi++;
  assert(phi < P);
  T = mod(6 * (2 - phi));
  O = mod(8 * (2 - phi));
  L = mod(3 - phi);
  int p = phi - 1;
  V cols[6]{};
  for (int i = 0; i < 6; i++)
    cols[i][(i / 2 + 1) % 3] = 1, cols[i][(i / 2 + 2) % 3] = i % 2 ? p : P - p;
  for (int i = 0; i < 64; i++) {
    V v{};
    for (int j = 0; j < 6; j++)
      v = add(v, cols[j], i >> j & 1 ? 1 : -1);
    known.push_back(v);
  }
  set<int> picked;
  for (int j = 0; j < 64; j++) {
    V h = mul(known[j], inv[2]), n = mul(h, -1);
    int sq = dot(h, h)[8];
    if (!picked.insert(sq).second)
      continue;
    // Two disjoint pairs.
    check(h, X, add(h, X, -1), Y, add(n, Y, -1), j, 0);
    // Intersection of size one with two arms of sizes one and two.
    check(h, X, add(h, X, -1), Y, add(add(n, X, -1), Y, -1), j, 1);
    // Intersection of size two with two arms of size one.
    check(h, X, Y, add(h, add(X, Y), -1), add(n, add(X, Y), -1), j, 2);
    // One pair contained in the other subset.
    check(h, X, add(h, X, -1), Y, add(mul(n, 2), Y, -1), j, 3);
  }
  assert(picked.size() == 4);
  cerr << nOct << " octs " << nT << " ts\n";
  for (auto t : cnt)
    cerr << t << " ";
  cerr << endl;
}
