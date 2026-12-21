#include <bits/stdc++.h>
using namespace std;
using z = long long;
struct K {
  z a, b;
};
K operator+(K x, K y) { return {x.a + y.a, x.b + y.b}; }
K operator-(K x, K y) { return {x.a - y.a, x.b - y.b}; }
K operator*(K x, K y) {
  return {x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b};
}
K operator*(z k, K y) { return {k * y.a, k * y.b}; }
bool operator==(K x, K y) { return x.a == y.a && x.b == y.b; }
K conj(K x) { return {x.a + x.b, -x.b}; }
using G = array<K, 3>;
using D = array<int, 3>;
G operator-(G x, G y) {
  for (int j = 0; j < 3; j++)
    x[j] = x[j] - y[j];
  return x;
}
G operator+(G x, G y) {
  for (int j = 0; j < 3; j++)
    x[j] = x[j] + y[j];
  return x;
}
G operator*(K k, G y) {
  for (K &x : y)
    x = k * x;
  return y;
}
G operator*(z k, G y) {
  for (K &x : y)
    x = k * x;
  return y;
}
K dot(G x, G y) {
  K r{};
  for (int j = 0; j < 3; j++)
    r = r + x[j] * y[j];
  return r;
}
G cross(G x, G y) {
  return {x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2],
          x[0] * y[1] - x[1] * y[0]};
}
const K I{12, -4}, F{-4, 4}, zero{};
struct Mov {
  G x;
  D u;
};
struct Row {
  G v;
  int id, a, s;
  K t;
};
struct Series {
  int id;
  Mov A[9], B[256]{};
  int pivot, k, e;
  long long total = 0;
  set<array<z, 10>> hits;
  bool read() {
    if (!(cin >> id))
      return false;
    for (auto &v : A) {
      for (K &t : v.x)
        cin >> t.a;
      for (K &t : v.x)
        cin >> t.b;
      for (int &t : v.u)
        cin >> t;
      assert(cin);
    }
    for (int i = 0; i < 256; i++) {
      for (int j = 0; j < 9; j++) {
        int s = (i >> j & 1) ? -1 : 1;
        B[i].x = B[i].x + s * A[j].x;
        for (int t = 0; t < 3; t++)
          B[i].u[t] += s * A[j].u[t];
      }
    }
    return true;
  }
  void solve(const Row &r, const Row &s, const Row &t) {
    K det = dot(r.v, cross(s.v, t.v));
    if (det == zero)
      return;
    G num =
        r.t * cross(s.v, t.v) + s.t * cross(t.v, r.v) + t.t * cross(r.v, s.v);
    G y = conj(det) * (num - det * B[pivot].x);
    z den = (det * conj(det)).a;
    array<z, 10> key;
    for (int j = 0; j < 3; j++) {
      key[j] = B[pivot].u[j] * den;
      key[3 + j] = y[j].a;
      key[6 + j] = y[j].b;
    }
    z g = 0;
    for (int j = 0; j < 9; j++)
      g = gcd(g, key[j]);
    if (key[k] < 0)
      g = -g;
    for (int j = 0; j < 9; j++)
      key[j] /= g;
    key[9] = 0;
    hits.insert(key);
  }
  bool compatible(const Row &a, const Row &b) {
    if (a.id == b.id)
      return false;
    K r = dot(a.v, b.v) - a.a * b.a * I + e * (a.a * b.s + a.s * b.a) * F;
    return r == e * e * F || r == (-e * e) * F;
  }
  Row chosen[5];
  void visit(int n, vector<Row> &a) {
    if (n == 5) {
      ++total;
      for (int i = 0; i < 5; i++)
        for (int j = 0; j < i; j++)
          for (int t = 0; t < j; t++)
            if (!(dot(chosen[i].v, cross(chosen[j].v, chosen[t].v)) == zero)) {
              solve(chosen[i], chosen[j], chosen[t]);
              return;
            }
      return;
    }
    for (int j = 0; j + 5 - n <= int(a.size()); j++) {
      vector<Row> b;
      chosen[n] = a[j];
      if (n != 4)
        for (int i = j + 1; i < a.size(); i++)
          if (compatible(a[i], a[j]))
            b.push_back(a[i]);
      visit(n + 1, b);
    }
  }
  void run() {
    for (int i = 0; i < 256; i++) {
      auto [p, u] = B[i];
      if (u == D{})
        continue;
      pivot = i;
      k = 0;
      while (!u[k])
        k++;
      e = u[k];
      vector<Row> w;
      for (int j = 0; j < 256; j++) {
        auto b = B[j];
        int a = b.u[k];
        if (j == i || (j < i && a))
          continue;
        bool ok = true;
        for (int l = 0; l < 3; l++)
          if (a * u[l] != e * b.u[l])
            ok = false;
        if (!ok)
          continue;
        G v = e * b.x - a * p;
        for (int s : {-1, 1}) {
          if (dot(v, v) == (a * a + e * e) * I - (2 * a * e * s) * F)
            w.push_back({v, j, a, s, e * s * F - a * I});
        }
      }
      if (w.size() >= 5)
        visit(0, w);
    }
    for (auto key : hits) {
      cout << id;
      for (int j = 0; j < 9; j++)
        cout << " " << key[j];
      cout << '\n';
    }
  }
};
int main() {
  long long t = 0, n = 0;
  while (true) {
    Series c{};
    if (!c.read())
      break;
    c.run();
    t += c.total;
    n += c.hits.size();
  }
  cerr << t << " sextets, " << n << " keys\n";
}
