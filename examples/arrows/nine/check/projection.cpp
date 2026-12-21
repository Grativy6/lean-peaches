#include <bits/stdc++.h>
using namespace std;
constexpr int P = 1009;
int inv[P], phi, cube, ico;
int m(int v) { return (v % P + P) % P; }
using V = array<int, 3>;
using Row = array<int, 7>;
struct Scan {
  int id, n, k;
  int chart[7][70]{};
  int a[7][7][64]{}, cols[7], yy = 0;
  long long dets = 0, tested = 0, survive = 0, passes = 0;
  bool read() {
    if (!(cin >> id >> n >> k))
      return false;
    assert(n <= 64 && k < n);
    for (int j = 0; j < n; j++)
      for (int i = 0; i < 7; i++) {
        int x;
        cin >> x;
        chart[i][j] = a[0][i][j] = m(x);
      }
    for (int i = 0; i < 7; i++) {
      int x[6];
      for (int &j : x)
        cin >> j;
      for (int h = 0; h < 3; h++)
        chart[i][h + n] = m(x[h] + phi * x[h + 3]);
    }
    assert(cin);
    return true;
  }
  V basis[7];
  V b[128];
  vector<V> C, I, addC, addI;
  static bool clique(const vector<V> &x, int t, int d) {
    if (x.size() < t)
      return false;
    if (t <= 1)
      return true;
    for (int i = 0; i + t <= x.size(); i++) {
      vector<V> u;
      auto a = x[i];
      for (int j = i + 1; j < (int)x.size(); j++) {
        auto b = x[j];
        int dot = (a[0] * b[0] + a[1] * b[1] + a[2] * b[2]) % P;
        if (dot == d || dot == P - d)
          u.push_back(b);
      }
      if (clique(u, t - 1, d))
        return true;
    }
    return false;
  }
  void option(int mask) {
    addI = I;
    addC = C;
    if (mask) {
      int h = 127 ^ mask;
      if (!h)
        return;
      int max = h - (h & -h);
      for (int e = max;; e = (e - 1) & max) {
        auto v = b[e];
        int r = 0;
        for (int x = 0; x < 3; x++) {
          v[x] = m(b[h][x] - 2 * v[x]);
          r += v[x] * v[x];
        }
        r %= P;
        if (r == cube)
          addC.push_back(v);
        if (r == ico)
          addI.push_back(v);
        if (!e)
          break;
      }
    }
    if (addI.size() < 6 || addC.size() < 4)
      return;
    ++survive;
    if (!clique(addI, 6, phi - 1) || !clique(addC, 4, m(2 - phi)))
      return;
    ++passes;
#pragma omp critical
    {
      cout << id << " " << mask;
      for (int i : cols)
        cout << " " << i;
      cout << "\n";
    }
  }
  void screen() {
    ++tested;
    int x[7][10];
    for (int i = 0; i < 7; i++) {
      for (int j = 0; j < 7; j++)
        x[i][j] = chart[i][cols[j]];
      for (int j = 0; j < 3; j++)
        x[i][7 + j] = chart[i][n + j];
    }
    for (int i = 0; i < 7; i++) {
      int p = i;
      while (p < 7 && !x[p][i])
        p++;
      assert(p < 7);
      swap(x[i], x[p]);
      int f = inv[x[i][i]];
      for (int j = i + 1; j < 10; j++)
        x[i][j] = x[i][j] * f % P;
      for (int u = i + 1; u < 7; u++) {
        int t = P - x[u][i];
        for (int j = i + 1; j < 10; j++)
          x[u][j] = (x[u][j] + t * x[i][j]) % P;
      }
    }
    for (int i = 6; i >= 0; i--)
      for (int j = 0; j < 3; j++) {
        int sum = x[i][7 + j];
        for (int l = i + 1; l < 7; l++)
          sum -= x[i][l] * basis[l][j];
        basis[i][j] = m(sum);
      }
    for (int i = 1; i < 128; i++) {
      int j = __builtin_ctz(i);
      const auto &v = b[i & (i - 1)];
      for (int t = 0; t < 3; t++)
        b[i][t] = v[t] + basis[j][t];
    }
    I.clear();
    C.clear();
    for (int i = 0; i < 64; i++) {
      V v;
      int norm = 0;
      for (int l = 0; l < 3; l++) {
        v[l] = m(b[127][l] - 2 * b[i][l]);
        norm += v[l] * v[l];
      }
      int r = norm % P;
      if (r == ico)
        I.push_back(v);
      if (r == cube)
        C.push_back(v);
    }
    if (k) {
      int om = 0;
      for (int i = 0; i < 7; i++)
        if (cols[i] >= n - k)
          om |= 1 << i;
      option(om);
    } else {
      option(0);
      // if dimension seven and all D words full, a common omitted
      // subset can occur in some C or I words
      for (int w = 1; w < 127; w++)
        if (max(6 - int(I.size()), 4 - int(C.size())) <=
            (1 << (6 - __builtin_popcount(w))))
          option(w);
    }
  }
  void step(int j, int v, int det) {
    if (j == 6) {
      for (int r = max(v, k ? n - k : 0); r < n; r++) {
        int u = det * a[j][j][r] % P;
        if (!u)
          continue;
        dets++;

        cols[j] = r;
        screen();
      }
      return;
    }
    for (int h = v; h + 7 - j <= n; h++) {
      int p = j;
      while (p < 7 && !a[j][p][h])
        p++;
      if (p == 7)
        continue;
      int w = inv[a[j][p][h]];
      for (int y = j + 1; y < 7; y++) {
        int l = y == p ? j : y;
        int f = (P - a[j][l][h]) * w % P;
        for (int z = h + 1; z < n; z++)
          a[j + 1][y][z] = (a[j][l][z] + f * a[j][p][z]) % P;
      }
      cols[j] = h;
      step(j + 1, h + 1, det * a[j][p][h] % P);
    }
  }
};
int main() {
  for (int i = 1; i < P; i++) {
    int j = 1;
    while (i * j % P != 1)
      j++;
    inv[i] = j;
  }
  for (phi = 1; phi < P && m(phi * phi - phi - 1); phi++)
    ;
  assert(phi < P);

  cube = m(6 - 3 * phi);
  ico = m(3 - phi);
  long long d = 0, tt = 0, v = 0, pass = 0;
  vector<Scan> job;
  while (true) {
    Scan s{};
    if (!s.read())
      break;
    job.push_back(move(s));
  }
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : d, tt, v, pass)
  for (Scan &s : job) {
    s.step(0, 0, 1);
    d += s.dets;
    tt += s.tested;
    v += s.survive;
    pass += s.passes;
  }
  cerr << d << " " << tt << " " << v << " " << pass << endl;
}
