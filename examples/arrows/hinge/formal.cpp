#include <bits/stdc++.h>
using namespace std;
#ifndef PRIME
#define PRIME 10009
#endif
const int P = PRIME;
static_assert(P >= 10009 && P <= 11000);
int mod(int x) { return (x % P + P) % P; }
int inv[P], ph, L, R, T;
using Vec = array<int, 5>;
using row = array<int, 8>;
Vec add(Vec x, Vec y, int c = 1) {
  for (int i = 0; i < 5; i++)
    x[i] = mod(x[i] + c * y[i]);
  return x;
}
Vec scale(Vec x, int d) {
  for (auto &k : x)
    k = mod(k * d);
  return x;
}
row ip(Vec x, Vec y, int r = 0) {
  row a{};
  for (int j = 0; j < 3; j++) {
    a[j] = mod(x[j] * y[3] + x[3] * y[j]);
    a[j + 3] = mod(x[j] * y[4] + x[4] * y[j]);
    a[7] += x[j] * y[j];
  }
  a[6] = mod(x[3] * y[4] + x[4] * y[3]);
  a[7] = mod(a[7] - r + (x[3] * y[3] % P + x[4] * y[4] % P) * L);
  return a;
}
struct Sys {
  int k = 0, piv[7];
  row eq[7];
  bool push(row a) {
    for (int j = 0; j < k; j++) {
      int b = a[piv[j]];
      if (!b)
        continue;
      for (int i = 0; i < 8; i++)
        a[i] = mod(a[i] - eq[j][i] * b);
    }
    for (int i = 0; i < 8; i++)
      if (a[i]) {
        if (i == 7 || k == 6)
          return false;
        int z = inv[a[i]];
        for (int &x : a)
          x = x * z % P;
        piv[k] = i;
        eq[k++] = a;
        break;
      }
    return true;
  }
  bool test() const {
    if (k < 6)
      return true;
    int a[8][2]{}, d = 0, m = 0;
    for (int j = 0; j < k; j++)
      m |= 1 << piv[j];
    if (m & 128)
      return true;
    for (int i = 0; i < 8; i++)
      if (!(m & (1 << i)))
        a[i][d++] = 1;
    for (int j = k - 1; j >= 0; j--)
      for (int t = 0; t < 2; t++) {
        int z = 0;
        for (int i = 0; i < 8; i++)
          z += eq[j][i] * a[i][t];
        a[piv[j]][t] = mod(-z);
      }
    int w[3][3]{};
    for (int i = 0; i < 2; i++)
      for (int j = 0; j < 2; j++) {
        for (int l = 0; l < 3; l++) {
          w[0][i + j] += a[l][i] * a[l][j];
          w[1][i + j] += a[l + 3][i] * a[l + 3][j];
          w[2][i + j] += a[l][i] * a[l + 3][j];
        }
        w[2][i + j] -= a[6][i] * a[7][j];
        for (int l = 0; l < 2; l++)
          w[l][i + j] -= L * a[7][i] * a[7][j];
      }
    int r = -1, v = -1;
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 3; j++) {
        w[i][j] = mod(w[i][j]);
        if (r < 0 && w[i][j]) {
          r = i;
          v = j;
        }
      }
    if (r < 0)
      return true;
    for (int i = r + 1; i < 3; i++)
      for (int j = 0; j < 3; j++)
        if ((w[r][v] * w[i][j] - w[i][v] * w[r][j]) % P)
          return false;
    return true;
  }
  bool good(row a) { return push(a) && test(); }
};
vector<Vec> H;
using AA = array<Vec, 5>;
vector<AA> dataa;
void init() {
  for (int i = 1; i < P; i++)
    inv[i] = i == 1 ? 1 : P - (P / i) * inv[P % i] % P;
  for (ph = 1; ph < P; ph++)
    if (!mod(ph * ph - ph - 1))
      break;
  assert(ph < P);
  L = mod(3 - ph);
  R = mod(4 - 2 * ph);
  T = mod(R * 3 * inv[4]);
  for (int i = 0; i < 64; i++) {
    Vec v{};
    for (int j = 0; j < 6; j++) {
      int s = (i >> j & 1) ? 1 : -1;
      v[(j / 2 + 1) % 3] += s;
      v[(j / 2 + 2) % 3] += s * (j % 2 ? 1 : -1) * (ph - 1);
    }
    H.push_back(scale(v, inv[2]));
  }
  int t, d;
  while (cin >> t >> d) {
    AA a;
    for (Vec &v : a) {
      int x[8];
      for (int &u : x)
        cin >> u;
      for (int j = 0; j < 3; j++)
        v[j] = mod(x[j] + x[j + 3] * ph);
      v[3] = mod(x[6]);
      v[4] = mod(x[7]);
      v = scale(v, inv[d]);
    }
    assert(cin);
    dataa.push_back(a);
  }
}
vector<Vec> blocks(AA a) {
  vector<Vec> b(1);
  for (Vec v : a) {
    int n = b.size();
    for (int i = 0; i < n; i++)
      b.push_back(add(b[i], v));
  }
  return b;
}
using stats = array<long long, 12>;
bool tree(Sys s, const vector<Vec> &pts, Vec *H, int k, int start) {
  if (k == 4)
    return true;
  for (int i = start; i <= int(pts.size()) - (4 - k); i++) {
    Sys y = s;
    Vec v = pts[i];
    if (!y.good(ip(v, v, T)))
      continue;
    bool ok = true;
    for (int j = 0; j < k; j++)
      if (!y.good(ip(H[j], v, mod(-T * inv[3])))) {
        ok = false;
        break;
      }
    if (ok) {
      H[k] = v;
      if (tree(y, pts, H, k + 1, i + 1))
        return true;
    }
  }
  return false;
}
bool formal(const AA &a, stats &s, int id) {
  Sys u{};
  for (auto x : a)
    if (!u.good(ip(x, x, L)))
      return false;
  s[u.k]++;
  auto base = blocks(a);
  set<Vec> X;
  for (Vec v : base)
    for (Vec h : H)
      X.insert(add(v, h));
  vector<Vec> lines;
  for (Vec x : X) {
    Vec n = scale(x, -1);
    if (n <= x || !X.count(n))
      continue;
    Sys y = u;
    if (y.good(ip(x, x, R)))
      lines.push_back(x);
  }
  int m = lines.size();
#ifdef DIAMETER
  int fixed=partition(lines.begin(),lines.end(),[](const Vec& v){return !v[3]&&!v[4];})-lines.begin();
#endif
  s[6] += m;
  for (int i = 0; i < m; i++) {
    Vec v = lines[i];
    Sys a1 = u;
    a1.push(ip(v, v, R));
    for (int j = 0; j < i; j++) {
      auto w = lines[j];
      Sys a2 = a1;
      if (!a2.push(ip(w, w, R)) || !a2.good(ip(v, w)))
        continue;
      s[7]++;
#ifdef DIAMETER
      for (int l = 0; l < min(j,fixed); l++) {
#else
      for (int l = 0; l < j; l++) {
#endif
        auto q = lines[l];
        Sys a3 = a2;
        if (!a3.push(ip(q, q, R)) || !a3.push(ip(q, v)) || !a3.good(ip(q, w)))
          continue;
        s[8]++;
        vector<Vec> t;
        for (auto x : X) {
          Sys y = a3;
          if (y.good(ip(x, x, T)))
            t.push_back(x);
        }
        Vec trial[4];
        if (t.size() >= 4 && tree(a3, t, trial, 0, 0)) {
          s[9]++;
#pragma omp critical
          cout << id << " " << i << " " << j << " " << l << " " << a3.k << " "
               << u.k << endl;
          return true;
        }
      }
    }
  }
  return false;
}
int main(int argc, char **argv) {
  init();
  long long m[12]{};
  int k = dataa.size();
#ifdef DIAMETER
  assert(k == 2912);
#else
  assert(k == 15100);
#endif
#pragma omp parallel for schedule(dynamic, 5) reduction(+ : m)
  for (int j = 0; j < k; j++) {
    stats s{};
    formal(dataa[j], s, j);
    for (int i = 0; i < 12; i++)
      m[i] += s[i];
  }
  for (long long u : m)
    cerr << u << " ";
  cerr << endl;
}
