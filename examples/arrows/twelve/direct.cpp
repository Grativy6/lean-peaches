// Secondary pass. Same parameter and interval code; no sign-pair compression,
// no inheritance of graph edges, and a separate recursive clique test.
#define INSTRUMENTS
#include "ranges.cpp"
struct Raw {
  long long tested = 0, cut[4]{};
  int high = 0;
  Position v[64];
  uint64_t neighbours[64];
  bool has(int need, uint64_t s) {
    if (need == 1)
      return s != 0;
    while (__builtin_popcountll(s) >= need) {
      int j = __builtin_ctzll(s);
      s = s & (s - 1);
      if (has(need - 1, s & neighbours[j]))
        return true;
    }
    return false;
  }
  bool check(Cloud &g, const List &src, List &dst, bool t) {
    int n = 0, r = t ? diagram.rt : diagram.ro;
    for (int i = 0; i < src.n; i++) {
      int k = src.p[i], j = k / 64;
      if (possible((diagram.old[k % 64] + g.offset[j]).sq(), r, g.error[j]))
        dst.p[n++] = k;
    }
    dst.n = n;
    if (n < (t ? 4 : 6))
      return false;
    if (n > 39)
      return true;
    for (int i = 0; i < n; i++) {
      int k = dst.p[i], j = k / 64;
      v[i] = {diagram.old[k % 64] + g.offset[j], j, false};
      neighbours[i] = 0;
    }
    uint64_t hit = 0;
    for (int i = 0; i < n; i++)
      for (int j = i + 1; j < n; j++) {
        int a = v[i].m, b = v[j].m;
        I d = (v[i].u - v[j].u).sq(), s = (v[i].u + v[j].u).sq();
        int plus = g.delta(a, b, 1);
        if (!t && possible(s, 0, plus))
          hit |= (1ULL << i) | (1ULL << j);
        if (possible(d, diagram.edge2, g.delta(a, b, -1)) &&
            possible(s, t ? diagram.ro : diagram.edge2, plus))
          neighbours[i] |= 1ULL << j;
      }
    if (!t && __builtin_popcountll(hit) < 6)
      return false;
    return has(t ? 4 : 3, t ? (1ULL << n) - 1 : hit);
  }
  void go(Cell c, int depth, List &pt, List &po) {
    tested++;
    high = max(high, depth);
    Motion v;
    if (!diagram.motion(c, v)) {
      cut[0]++;
      return;
    }
    Cloud g;
    g.make(v);
    List t, o;
    if (!check(g, pt, t, true)) {
      cut[1]++;
      return;
    }
    if (!check(g, po, o, false)) {
      cut[2]++;
      return;
    }
    int best = -1;
    for (int i = 3; i >= 0; i--) {
      if (c.p[i] >= N / 2)
        continue;
      if (best < 0 ||
          diagram.angles[i].a[c.p[i]].e > diagram.angles[best].a[c.p[best]].e)
        best = i;
    }
    if (best < 0) {
#pragma omp critical
      cerr << "Unresolved row " << depth << endl;
      abort();
    }
    cut[3]++;
    c.p[best] *= 2;
    go(c, depth + 1, t, o);
    c.p[best]++;
    go(c, depth + 1, t, o);
  }
};
int main(int argc, char **argv) {
  assert(argc == 3);
  int start = atoi(argv[1]), end = atoi(argv[2]);
  assert(1 <= start && start <= end && end <= 32);
  for (int row = start; row <= end; row++) {
    auto now = chrono::steady_clock::now();
    diagram.q = 0;
    diagram.begin(row);
    // Independently collect every mask directly from the raw five rows.
    int count = 0;
    for (int i = 0; i < 32; i++) {
      int v[4]{};
      for (int j = 0; j < 5; j++)
        if ((i >> j) & 1)
          for (int k = 0; k < 4; k++)
            v[k] += diagram.arrows[j][k];
      if (!(v[1] || v[2] || v[3])) {
        assert(v[0] % 4 == 0);
        continue;
      }
      copy(v, v + 4, diagram.coef[count++]);
    }
    diagram.q = count;
    List all{};
    for (int i = 0; i < 64 * count; i++)
      all.p[all.n++] = i;
    long long seen = 0, logs[4]{};
    int high = 0;
#pragma omp parallel reduction(+ : seen, logs) reduction(max : high)
    {
      Raw test{};
#pragma omp for schedule(dynamic, 2)
      for (int j = 0; j < 4096; j++) {
        Cell c;
        for (int i = 0; i < 4; i++)
          c.p[3 - i] = 8 + ((j >> (3 * i)) & 7);
        test.go(c, 12, all, all);
      }
      seen += test.tested;
      high = max(high, test.high);
      for (int j = 0; j < 4; j++)
        logs[j] += test.cut[j];
    }
    assert(seen == 4096 + 2 * logs[3] &&
           seen == accumulate(logs, logs + 4, 0LL));
    cout << row << " " << count << " " << seen << " " << high << " " << logs[0]
         << " " << logs[1] << " " << logs[2] << " 0 "
         << chrono::duration<double>(chrono::steady_clock::now() - now).count()
         << endl;
  }
}
