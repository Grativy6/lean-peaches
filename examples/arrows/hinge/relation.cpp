#include <bits/stdc++.h>
using namespace std;
constexpr int P = 10009;
int ph, inv[P], L, R, T;
int mod(int x) { return (x % P + P) % P; }
using V = array<int, 3>;
V add(V a, V b, int k = 1) {
  for (int j = 0; j < 3; j++)
    a[j] = mod(a[j] + b[j] * k);
  return a;
}
V mul(V a, int b) {
  for (int &x : a)
    x = mod(x * b);
  return a;
}
int ip(V a, V b) { return mod(a[0] * b[0] + a[1] * b[1] + a[2] * b[2]); }
int mag(V a) { return ip(a, a); }
V cross(V a, V b) {
  V v;
  for (int i = 0; i < 3; i++)
    v[i] =
        mod(a[(i + 1) % 3] * b[(i + 2) % 3] - a[(i + 2) % 3] * b[(i + 1) % 3]);
  return v;
}
struct Pt {
  V v;
  int x, y;
};
struct A {
  int id, n, d;
  Pt a[5];
  int orig[5][6];
};
vector<A> cases;
vector<V> H, D;
map<V, array<int, 6>> raw;
int mask[243], extra[243];
void init() {
  for (int i = 1; i < P; i++)
    inv[i] = i == 1 ? 1 : P - (P / i) * inv[P % i] % P;
  for (ph = 1; ph < P; ph++)
    if (!mod(ph * ph - ph - 1))
      break;
  L = mod(3 - ph);
  R = mod(4 - 2 * ph);
  T = mod(3 * R * inv[4]);
  for (int i = 0; i < 64; i++) {
    V v{};
    for (int j = 0; j < 6; j++) {
      int s = (i >> j & 1) ? 1 : -1;
      v[(j / 2 + 1) % 3] += s;
      v[(j / 2 + 2) % 3] += s * (j % 2 ? 1 : -1) * (ph - 1);
    }
    H.push_back(mul(v, inv[2]));
  }
  set<V> setd;
  for (auto a : H)
    for (auto b : H)
      setd.insert(add(a, b));
  D.assign(setd.begin(), setd.end());
  assert(D.size() == 729);
  for (int m = 0; m < 729; m++) {
    int f = m;
    array<int, 6> c{};
    for (int j = 0; j < 6; j++, f /= 3) {
      int a = f % 3 - 1, b = a * (j % 2 ? 1 : -1);
      c[(j / 2 + 1) % 3] += a;
      c[(j / 2 + 2) % 3] -= b;
      c[(j / 2 + 2) % 3 + 3] += b;
    }
    V v{};
    for (int j = 0; j < 3; j++)
      v[j] = mod(c[j] + c[j + 3] * ph);
    raw[v] = c;
  }
  for (auto &x : D)
    assert(raw.count(x));
  A z{};
  while (cin >> z.n >> z.d) {
    for (auto &a : z.a) {
      auto &x = z.orig[&a - z.a];
      for (int &u : x)
        cin >> u;
      for (int j = 0; j < 3; j++)
        a.v[j] = mod(x[j] + ph * x[3 + j]);
      cin >> a.x >> a.y;
      assert(cin);
    }
    z.id = cases.size();
    cases.push_back(z);
  }
  for (int i = 0; i < 243; i++) {
    int m = i;
    for (int j = 0; j < 5; j++) {
      if (m % 3 == 2)
        mask[i] |= 1 << j;
      if (m % 3 == 1)
        extra[i] |= 1 << j;
      m /= 3;
    }
  }
}
struct Row {
  V a;
  int b;
};
struct Plane {
  Row q[2];
  int k = 0;
  bool push(Row y) {
    if (k == 2) {
      for (int i = 0; i < 2; i++) {
        int p = 0;
        while (p < 3 && !q[i].a[p])
          p++;
        if (p == 3) {
          y.b = 0;
          continue;
        }
        int a = q[i].a[p], b = y.a[p];
        if (!b)
          continue;
        for (int j = 0; j < 3; j++)
          y.a[j] = mod(y.a[j] * a - q[i].a[j] * b);
        y.b = mod(y.b * a - q[i].b * b);
      }
      return y.a == V{} && y.b == 0;
    }
    if (k == 1) {
      int p = 0;
      while (p < 3 && !q[0].a[p])
        p++;
      if (p < 3) {
        int a = q[0].a[p], b = y.a[p];
        if (b) {
          for (int j = 0; j < 3; j++)
            y.a[j] = mod(y.a[j] * a - q[0].a[j] * b);
          y.b = mod(y.b * a - q[0].b * b);
        }
      } else {
        y.b = 0;
      }
    }
    if (y.a != V{} || y.b)
      q[k++] = y;
    return true;
  }
};
struct One {
  V v;
  int f;
};
Row dot(One x, One y, int h) {
  V a{};
  for (int j = 0; j < 3; j++)
    a[j] = mod(x.f * y.v[j] + y.f * x.v[j]);
  return {a, mod(h - ip(x.v, y.v) - mod(x.f * y.f) * L)};
}
using ST = array<long long, 16>;
struct Run {
  ST s{};

  const A &a;
  Pt pools[32]{};
  One x[5], p[32];
  int freef[5];
  int bmax;
  bool normcheck(const Plane &m, int d) {
    if (m.k < 2)
      return true;
    const Row &u = m.q[0], &v = m.q[1];
    auto n = cross(u.a, v.a);
    if (n == V{})
      return true;
    auto l = add(mul(v.a, u.b), u.a, -v.b);
    int M = mag(n), delta = mod(L * M - mag(l));
    int val = mod(mod(d * d) * mod(R * M));
    if (!delta)
      return !val;
    int k = mod(val * inv[delta]);
    return k % 2 == 0 && k >= 2 && k <= 3 * bmax * bmax;
  }
  void check(int idx, Pt r) {
    // eliminate x using r.x, let Y=t, assuming r.x nonzero else exchange.
    bool swap = !r.x;
    int k = swap ? r.y : r.x, l = swap ? r.x : r.y;
    assert(k && abs(k * a.d) < P);
    int divisor = 0;
    for (int j = 0; j < 5; j++) {
      auto b = a.a[j];
      if (swap)
        std::swap(b.y, b.x);
      freef[j] = b.y * k - b.x * l;
      divisor = gcd(divisor, freef[j]);
    }
    int pos = 0, neg = 0;
    for (int &z : freef) {
      z /= divisor;
      if (z > 0)
        pos += z;
      else
        neg -= z;
    }
    assert(divisor > 0 && k * a.d % divisor == 0);
    int d = abs(k * a.d / divisor);
    bmax = min(pos, neg);
    assert(bmax < 58);
    if (!bmax)
      return;
    // O cannot span a direction outside K without opposite signs.
    int num = inv[mod(k * a.d)];
    for (int j = 0; j < 5; j++)
      x[j].f = mod(freef[j] * divisor * num);
    int I = 0;
    for (auto w : D) {
      I++;
      s[0]++;
      V b = add(r.v, w, a.d);
      Plane z{};
      bool ok = true;
      for (int j = 0; j < 5; j++) {
        Pt u = a.a[j];
        int y = swap ? u.y : u.x;
        V v{};
        for (int t = 0; t < 3; t++)
          v[t] = mod(mod(u.v[t] * k - y * b[t]) * num);
        x[j].v = v;
        if (!x[j].f) {
          if (mag(v) != L) {
            ok = false;
            break;
          }
        } else if (!z.push(dot(x[j], x[j], L))) {
          ok = false;
          break;
        }
      }
      if (!ok)
        continue;
      s[z.k + 1]++;
      if (!normcheck(z, d))
        continue;
      s[z.k + 4]++;
      if (z.k < 2 || V{} == cross(z.q[0].a, z.q[1].a)) {
        s[8]++;
        if (z.k > 1 && z.q[0].a == V{})
          s[9]++;
      }
      if (z.k == 2 && V{} == cross(z.q[0].a, z.q[1].a)) {
        // If coefficient rank is one over K and augmented rank >=2,
        // the system is inconsistent even before reduction.
        auto target = raw.at(w);
        for (int j = 0; j < 5; j++) {
          int t = ((mask[idx] >> j & 1) * 2 + (extra[idx] >> j & 1));
          for (int l = 0; l < 6; l++)
            target[l] += t * a.orig[j][l];
        }
        for (int l = 0; l < 6; l++)
          target[l] += (a.d - 1) * raw.at(w)[l];
        using G = array<long long, 6>;
        G pivot{};
        bool high = false;
        for (int j = 0; j < 5; j++)
          if (freef[j]) {
            G q{};
            for (int t = 0; t < 6; t++)
              q[t] =
                  a.orig[j][t] * k - target[t] * (swap ? a.a[j].y : a.a[j].x);
            if (pivot == G{})
              pivot = q;
            auto pr = [](G g, G h, int i, int j) {
              return pair<long long, long long>(
                  g[i] * h[j] + g[i + 3] * h[j + 3],
                  g[i] * h[j + 3] + g[i + 3] * (h[j] + h[j + 3]));
            };
            for (int t = 1; t < 3; t++)
              for (int l = 0; l < t; l++)
                if (pr(pivot, q, t, l) != pr(pivot, q, l, t))
                  high = true;
          }
        if (!high)
          continue;
        s[10]++;
      }
      s[11]++;

      // Further geometric tests
      if (finish(z, d)) {
        s[7]++;
#pragma omp critical
        cout << a.id << " " << idx << " " << I << " " << z.k << endl;
      }
    }
  }
  bool tet(Plane z, int d, vector<One> &Q, One *w, int k, int start) {
    if (k == 4)
      return true;
    for (int i = start; i + 4 - k <= Q.size(); i++) {
      auto v = Q[i];
      Plane t = z;
      if (!t.push(dot(v, v, T)))
        continue;
      bool ok = true;
      for (int j = 0; j < k; j++)
        if (!t.push(dot(v, w[j], -T * inv[3] % P))) {
          ok = false;
          break;
        }
      if (ok && normcheck(t, d)) {
        w[k] = v;
        if (tet(t, d, Q, w, k + 1, i + 1))
          return true;
      }
    }
    return false;
  }
  bool finish(Plane z, int d) {
    vector<One> C;
    set<array<int, 4>> b;
    p[0] = {{}, 0};
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 1 << i; j++)
        p[j + (1 << i)] = {add(p[j].v, x[i].v), mod(p[j].f + x[i].f)};
    for (auto x : p)
      for (auto h : H) {
        One u{add(x.v, h), x.f};
        Plane a = z;
        if ((!x.f && mag(u.v) != R) || !a.push(dot(u, u, R)) ||
            !normcheck(a, d))
          continue;
        b.insert({u.v[0], u.v[1], u.v[2], u.f});
      }
    for (auto y : b) {
      auto h = y;
      for (auto &j : h)
        j = mod(-j);
      if (h < y && b.count(h))
        C.push_back({{y[0], y[1], y[2]}, y[3]});
    }
    if (C.size() < 3)
      return false;
    s[12]++;
    for (int i = 2; i < C.size(); i++)
      for (int j = 1; j < i; j++) {
        auto a = C[i], v = C[j];
        Plane b = z;
        if (!b.push(dot(a, a, R)) || !b.push(dot(v, v, R)) ||
            !b.push(dot(a, v, 0)) || !normcheck(b, d))
          continue;
        for (int k = 0; k < j; k++) {
          auto w = C[k];
          Plane c = b;
          if (!c.push(dot(w, w, R)) || !c.push(dot(a, w, 0)) ||
              !c.push(dot(v, w, 0)) || !normcheck(c, d))
            continue;
          s[13]++;
          vector<One> Q;
          for (auto x : p)
            for (auto h : H) {
              One l{add(x.v, h), x.f};
              Plane t = c;
              if (!x.f && mag(l.v) != T)
                continue;
              if (t.push(dot(l, l, T)) && normcheck(t, d))
                Q.push_back(l);
            }
          if (Q.size() < 4)
            continue;
          s[14]++;
          One first[4];
          if (tet(c, d, Q, first, 0, 0))
            return true;
        }
      }
    return false;
  }
  void go() {
    for (int i = 0; i < 5; i++)
      for (int u = 0; u < (1 << i); u++) {
        auto v = pools[u], w = a.a[i];
        pools[u + (1 << i)] = {add(v.v, w.v), v.x + w.x, v.y + w.y};
      }
    for (int i = 1; i < 243; i++) {
      auto v = pools[mask[i]], w = pools[extra[i]];
      Pt r{add(w.v, v.v, 2), w.x + v.x * 2, w.y + v.y * 2};
      if (!r.x && !r.y)
        continue;
      if (a.d % 2 && gcd(r.x, r.y) % 2)
        continue;
      check(i, r);
    }
  }
};
int main() {
  init();
  int k = cases.size();
#ifdef DIAMETER
  assert(k == 2912);
#else
  assert(k == 15100);
#endif
  long long m[16]{};
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : m)
  for (int i = 0; i < k; i++) {
    Run z{{}, cases[i]};
    z.go();
    for (int j = 0; j < 16; j++)
      m[j] += z.s[j];
  }
  for (long long i : m)
    cerr << i << " ";
  cerr << endl;
}
