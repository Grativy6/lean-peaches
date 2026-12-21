#include <bits/stdc++.h>
using namespace std;
constexpr int P = 10009;
int mod(int x) { return (x % P + P) % P; }
int inv[P], L, R, phi, rt;
using V = array<int, 3>;
using A = array<int, 4>;
using Z = array<V, 3>;
struct Row {
  V x;
  int y;
};
struct Type {
  int d;
  array<A, 5> u;
  int rank;
};
V add(V x, V y, int k = 1) {
  for (int j = 0; j < 3; j++)
    x[j] = mod(x[j] + k * y[j]);
  return x;
}
V mul(V x, int k) {
  for (int &v : x)
    v = mod(v * k);
  return x;
}
int dot(V x, V y) { return mod(x[0] * y[0] + x[1] * y[1] + x[2] * y[2]); }
struct Mat {
  int k = 0;
  Row b[3];
  int piv[3];
  bool bad = false;
  void insert(Row x) {
    for (int j = 0; j < k; j++) {
      int c = x.x[piv[j]];
      if (!c)
        continue;
      x.x = add(x.x, b[j].x, -c);
      x.y = mod(x.y - c * b[j].y);
    }
    for (int j = 0; j < 3; j++)
      if (x.x[j]) {
        int c = inv[x.x[j]];
        b[k] = {mul(x.x, c), mod(c * x.y)};
        piv[k++] = j;
        return;
      }
    if (x.y)
      bad = true;
  }
  bool valid(int cap) const {
    if (k < cap)
      return true;
    if (bad)
      return false;
    if (k < 3)
      return true;
    V t{};
    for (int j = 2; j >= 0; j--)
      t[piv[j]] = mod(b[j].y - dot(t, b[j].x));
    return dot(t, t) == L;
  }
};
vector<Type> types;
vector<Z> input;
vector<int> rk;
vector<V> H;
bool sphere(Type c, Z z, Mat t, bool tetra) {
  // The rows below have rank two. If a true third equation drops
  // rank here and becomes inconsistent, Cramer's numerator reduces to
  // a nonzero isotropic multiple of the normal. Retain that case.
  V n{};
  for (int j = 0; j < 3; j++) {
    int u = (j + 1) % 3, v = (j + 2) % 3;
    n[j] = mod(t.b[0].x[u] * t.b[1].x[v] - t.b[1].x[u] * t.b[0].x[v]);
  }
  if (dot(n, n) == 0)
    return true;
  array<V, 32> arr{};
  int y[32]{};
  for (int i = 0; i < 5; i++) {
    auto v = c.u[i];
    V b = add(add(mul(z[0], v[0]), z[1], v[1]), z[2], v[2]);
    for (int j = 0; j < 1 << i; j++) {
      arr[j + (1 << i)] = add(arr[j], b);
      y[j + (1 << i)] = y[j] + v[3];
    }
  }
  int count = 0;
  for (int i = 0; i < 32; i++)
    for (auto h : H) {
      V a = add(arr[i], h, c.d);
      Mat w = t;
      int lhs = mod((tetra ? R : 3 * R % P * inv[4] % P) * c.d * c.d -
                    y[i] * y[i] * L - dot(a, a));
      w.insert({mul(a, 2 * y[i]), lhs});
      if (!w.bad && w.valid(3))
        count++;
    }
  return count >= (tetra ? 6 : 4);
}
int main(int argc, char **argv) {
  bool tetra = argc == 2 && string(argv[1]) == "tetra";
  bool square = argc == 2 && string(argv[1]) == "square";
  bool edges = argc == 2 && string(argv[1]) == "edges";
  for (int i = 1; i < P; i++)
    inv[i] = i == 1 ? 1 : P - P / i * inv[P % i] % P;
  for (phi = 0; phi < P; phi++)
    if (!mod(phi * phi - phi - 1))
      break;
  for (rt = 0; rt < P; rt++)
    if (!mod(rt * rt - 2))
      break;
  assert(phi < P && rt < P);
  L = mod(3 - phi);
  R = mod(4 - 2 * phi);
  for (int i = 0; i < 64; i++) {
    V v{};
    for (int j = 0; j < 6; j++) {
      int a = i >> j & 1 ? 1 : -1;
      v[(j / 2 + 1) % 3] += a;
      v[(j / 2 + 2) % 3] += a * (j % 2 ? 1 : -1) * (phi - 1);
    }
    H.push_back(mul(v, inv[2]));
  }
  ifstream g("two4");
  Type T;
  while (g >> T.d) {
    Mat ranks{};
    for (auto &r : T.u) {
      for (auto &v : r)
        g >> v;
      if (r[3])
        ranks.insert({{mod(r[0]), mod(r[1]), mod(r[2])}, 0});
    }
    assert(g);
    T.rank = ranks.k;
    types.push_back(T);
  }
  int k;
  if (tetra) {
    while (true) {
      V r[5]{};
      for (auto &v : r) {
        int a[6]{};
        for (int &x : a)
          cin >> x;
        for (int j = 0; j < 3; j++)
          v[j] = mod(a[j] + a[j + 3] * phi);
      }
      int denom, cap;
      if (!(cin >> denom >> cap))
        break;
      rk.push_back(cap);
      input.push_back({r[0], mul(add(r[1], r[2], rt), inv[denom]),
                       mul(add(r[3], r[4], rt), inv[denom])});
    }
  } else
    while (true) {
      Z q{};
      for (auto &v : q) {
        int a[6]{};
        for (int &x : a)
          cin >> x;
        for (int j = 0; j < 3; j++)
          v[j] = mod(a[j] + a[j + 3] * phi);
      }
      int cap;
      if (!(cin >> k >> cap))
        break;
      rk.push_back(cap);
      for (int j = 0; j < 3; j++) {
        if (square) {
          int a = j == k ? rt * (phi - 1) % P : 0;
          q[2][j] = mod(a - q[2][j]);
        } else {
          int a = k * rt * (phi - 1) % P;
          q[1][j] = mod((a - q[1][j]) * inv[3]);
          q[2][j] = mod((q[2][j] - a) * inv[3]);
        }
      }
      input.push_back(q);
    }
  assert(input.size() == (tetra ? 98304 : (square || edges ? 8192 : 155648)) &&
         types.size() == 5202);
  long long stat[12]{};
#pragma omp parallel for schedule(dynamic, 4) reduction(+ : stat)
  for (int i = 0; i < types.size(); i++) {
    auto &c = types[i];
    for (int w = 0; w < input.size(); w++) {
      auto &Z = input[w];
      Mat t{};
      bool ok = true;
      for (auto v : c.u) {
        V m = add(add(mul(Z[0], v[0]), Z[1], v[1]), Z[2], v[2]);
        int r = mod(L * (c.d * c.d - v[3] * v[3]) - dot(m, m));
        if (!v[3]) {
          if (r) {
            ok = false;
            break;
          }
        } else
          t.insert({mul(m, 2 * v[3]), r});
      }
      if (!ok || !t.valid(min(c.rank, rk[w])))
        continue;
      stat[c.rank * 3 + t.k - 1]++;
      if (t.k == 2 && t.k == c.rank && !t.bad && !sphere(c, Z, t, tetra))
        continue;
#pragma omp critical
      cout << i << " " << w << " " << c.rank << " " << t.k << " " << t.bad
           << "\n";
    }
  }
  for (auto t : stat)
    cerr << t << " ";
  cerr << endl;
}
