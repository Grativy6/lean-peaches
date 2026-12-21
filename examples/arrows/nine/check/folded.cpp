#include "lift.hpp"
struct Folded {
  int A[9][9];
};
Folded groups[4];
struct System {
  int id, h[9], fixed, neg;

  Analyze prob{};
  Lin base{};
  bool read(const array<int, 10> &v, int phi) {
    id = v[0];
    auto &a = groups[id].A;
    int d[9]{};
    fixed = neg = 0;
    for (int i = 0; i < 9; i++) {
      h[i] = v[i + 1];
      for (int j = 0; j < 9; j++)
        d[j] += a[i][j] * h[i];
      if (abs(h[i]) == 2) {
        fixed |= 1 << i;
        if (h[i] < 0)
          neg |= 1 << i;
      }
    }
    int z = 6;
    while (!d[z])
      z++;
    assert(z <= 8);
    int t = inv[mod(d[z])];
    for (int i = 0; i < 9; i++) {
      int f = mod(a[i][z] * t);
      V &b = prob.a[i];
      int r = 3;
      for (int j = 0; j < 3; j++)
        b[j] = mod(mod(a[i][j] - d[j] * f) +
                   mod(a[i][j + 3] - d[j + 3] * f) * phi);
      for (int j = 6; j < 9; j++)
        if (j != z)
          b[r++] = mod(mod(a[i][j] - d[j] * f) * inv[2]);
      auto s = dot(b, b);
      s[7] = mod(s[7] - 1);
      if (!base.push(s) || !base.restrict7())
        return false;
    }
    return true;
  }
  bool more(Lin &s) {
    int oi[256];
    iota(oi, oi + 256, 0);
    return prob.screen(s, oi, 256);
  }
  int tris = 0, sol[4]{};
  bool addt(Lin &s, int cnt, int mask) {
    int u = min(mask, 511 - mask);
    Row v = prob.nr[u];
    v[8] = mod(v[8] - prob.ta);
    if (!s.push(v) || !s.restrict7())
      return false;
    for (int i = 0; i < cnt; i++) {
      int a = min(sol[i], 511 - sol[i]);
      if (a == u)
        return false;
      Row w = dot(prob.p[a], prob.p[u]);
      int norm = prob.ta * inv[3] % P;
      w[8] = mod(w[8] + ((sol[i] ^ mask) & 256 ? -norm : norm));
      if (!s.push(w) || !s.restrict7())
        return false;
    }
    return true;
  }
  bool visit(Lin &base, int cnt, int sum[9], int required, int chosen,
             int lower) {
    int bits = 511 ^ required;
    int bound = 4 - cnt;
    for (int x = 0;; x = (x - bits) & bits) {
      int mask = x | chosen;
      if (mask >= lower) {
        Lin s = base;
        if (addt(s, cnt, mask)) {
          sol[cnt] = mask;
          if (cnt == 2) {
            int rest = 0;
            for (int j = 0; j < 9; j++)
              if (sum[j] - (mask >> j & 1))
                rest |= 1 << j;
            if (rest > mask && addt(s, 3, rest)) {
              sol[3] = rest;
              ++tris;
              if (more(s))
                return true;
            }
          } else {
            int next[9], must = 0, sub = 0;
            for (int j = 0; j < 9; j++) {
              int t = next[j] = sum[j] - (mask >> j & 1);
              if (!t || t == bound - 1)
                must |= 1 << j;
              if (t == bound - 1)
                sub |= 1 << j;
            }
            if (visit(s, cnt + 1, next, must, sub, mask + 1))
              return true;
          }
        }
      }
      if (x == bits)
        break;
    }
    return false;
  }
  bool test(int phi) {
    prob.init(phi, 256, 2, 2, true);
    int sum[9];
    for (int j = 0; j < 9; j++)
      sum[j] = 2 - h[j];
    return visit(base, 0, sum, fixed, neg, 0);
  }
};
int main(int argc, char **argv) {
  P = atoi(argv[1]);
  assert(P > 10 && P < 11000);
  int phi = 0;
  while (phi < P && mod(phi * phi - phi - 1))
    phi++;
  assert(phi < P);
  inv[1] = 1;
  for (int i = 2; i < P; i++)
    inv[i] = P - P / i * inv[P % i] % P;
  int id;
  ifstream data("splits");
  string line;
  while (getline(data, line)) {
    istringstream r(line);
    r >> id;
    for (auto &v : groups[id].A)
      for (int &x : v)
        r >> x;
    assert(r);
  }
  vector<array<int, 10>> work;
  array<int, 10> e;
  while (cin >> e[0]) {
    for (int i = 1; i < 10; i++)
      cin >> e[i];
    assert(cin);
    work.push_back(e);
  }
  int raw[8]{}, pass[8]{}, tri[8]{};

#pragma omp parallel for schedule(dynamic, 10) reduction(+ : raw, pass, tri)
  for (auto entry : work) {
    System t{};
    if (!t.read(entry, phi))
      continue;
    int q = t.base.n;
    ++raw[q];
    if (t.test(phi)) {
      ++pass[q];
#pragma omp critical
      {
        cout << q;
        for (int i : entry)
          cout << " " << i;
        for (auto a : t.sol)
          cout << " " << a;
        cout << endl;
      }
    }
    tri[q] += t.tris;
  }
  for (int i = 0; i < 8; i++)
    cerr << i << ": " << raw[i] << " " << tri[i] << " " << pass[i] << endl;
}
