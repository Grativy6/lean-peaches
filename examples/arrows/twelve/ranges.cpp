// Closed four-angle cover. See SEARCH.md for the five coordinate charts,
// movement bounds and the exact meaning of every rejection.
// GNU C++20, OpenMP. Keep assertions enabled.
#ifdef NDEBUG
#error "Assertions required"
#endif
#include <bits/stdc++.h>
using namespace std;
using I = long long;
using Q = __int128_t;
static_assert((-1LL >> 1) == -1LL);
constexpr I S = 1ll << 51;
struct B {
  I l, h;
  B() : l(0), h(0) {}
  B(int i) : l(S * i), h(S * i) {}
  B(I x, I y) : l(x), h(y) { assert(x <= y); }
  bool zero() const { return l <= 0 && h >= 0; }
};
B operator+(B x, B y) { return {x.l + y.l, x.h + y.h}; }
B operator-(B x) { return {-x.h, -x.l}; }
B operator-(B x, B y) { return x + (-y); }
Q low(Q v) { return v >> 51; }
I small(Q z) {
  assert(-((Q)1 << 60) < z && z < ((Q)1 << 60));
  return (I)z;
}
B operator*(B x, B y) {
  Q a = Q(x.l) * y.l, b = Q(x.l) * y.h, c = Q(x.h) * y.l, d = Q(x.h) * y.h;
  return {small(low(min({a, b, c, d}))), small(-low(-max({a, b, c, d})))};
}
B sq(B x) {
  B z = x * x;
  if (x.zero())
    z.l = 0;
  return z;
}
B inv(B x) {
  assert(x.l > 0);
  return {small(Q(S) * S / x.h), small(Q(S) * S / x.l + 1)};
}
B operator/(B x, B y) { return x * inv(y); }
I isqrt(Q x) {
  assert(x >= 0);
  I u = (I)sqrtl((long double)x);
  while (Q(u) * u > x)
    --u;
  while (Q(u + 1) * (u + 1) <= x)
    ++u;
  return u;
}
B root(B x) {
  assert(x.h >= 0);
  return {isqrt(Q(max(0LL, x.l)) * S), isqrt(Q(x.h) * S) + 1};
}
using V = array<B, 3>;
V operator-(V a) {
  for (auto &x : a)
    x = -x;
  return a;
}
V operator+(V a, V b) {
  for (int i = 0; i < 3; i++)
    a[i] = a[i] + b[i];
  return a;
}
V operator-(V a, V b) { return a + (-b); }
V operator*(B s, V a) {
  for (auto &t : a)
    t = s * t;
  return a;
}
B dot(V a, V b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; }
B norm(V v) { return sq(v[0]) + sq(v[1]) + sq(v[2]); }
V cross(V a, V b) {
  V v;
  for (int j = 0; j < 3; j++)
    v[j] = a[(j + 1) % 3] * b[(j + 2) % 3] - a[(j + 2) % 3] * b[(j + 1) % 3];
  return v;
}
B phi = (1 + root(5)) / 2, p = phi - 1, L = 3 - phi, T = B(3) * sq(p) / 2,
  edge = 4 * sq(p);

// Low precision fixed point. All chart centres are approximations, all radii
// round up.
constexpr int bits = 22, U = 1 << bits, extraPad = 128;
int mid(B x) {
  I k = (x.h + x.l) >> (52 - bits);
  assert(k < U * 16 && k >= -16 * U);
  assert((k * (S / U) <= x.l + S / U) && (x.h <= k * (S / U) + 2 * (S / U)));
  return k;
}
int top(B x) {
  I k = (x.h >> (51 - bits)) + 1;
  assert(0 <= k && k <= 16 * U);
  return k;
}
B absb(B x) { return {0, max(abs(x.l), abs(x.h))}; }
B minb(B x, B y) { return {min(x.l, y.l), min(x.h, y.h)}; }
B maxb(B x, B y) { return {max(x.l, y.l), max(x.h, y.h)}; }
struct W {
  int x = 0, y = 0, z = 0;
  W operator+(W v) const { return {x + v.x, y + v.y, z + v.z}; }
  W operator-(W v) const { return {x - v.x, y - v.y, z - v.z}; }
  W operator*(int k) const { return {x * k, y * k, z * k}; }
  I sq() const { return I(x) * x + I(y) * y + I(z) * z; }
};
W truncate(V a) { return {mid(a[0]), mid(a[1]), mid(a[2])}; }
int mul(int a, int b) { return int((I(a) * b) >> bits); }
int up(int a, int b) { return mul(a, b) + 1; }
struct Angle {
  int c, s, e;
};
struct Turn {
  B c, s;
  Turn plus(Turn y) const { return {c * y.c - s * y.s, c * y.s + s * y.c}; }
  Turn half() const {
    auto h = root((1 + c) / 2);
    return {h, s / (2 * h)};
  }
  Turn opposite() const { return {c, -s}; }
};
struct Range {
  Turn center, left, right;
};
constexpr int depth1 = 14, N = 1 << (depth1 + 1);
struct Charts {
  Angle a[N];
  double width;
  template <class Func> void fill(int den, Func work) {
    // Covers an interval of total width 2pi/den.
    Turn q;
    if (den == 1)
      q = {-1, 0};
    else if (den == 2)
      q = {0, 1};
    else {
      int n = den;
      while (n % 2 == 0)
        n /= 2;
      assert(n == 3 || n == 5);
      B c = n == 3 ? B(1) / 2 : phi / 2;
      q = {c, root(1 - sq(c))};
      for (int z = n; z < den; z *= 2)
        q = q.half();
    }
    width = 2 * M_PI / den;
    auto rec = [&](auto &&self, int i, Turn u, Turn m, int level) -> void {
      Turn w = level == 0 && den == 1 ? Turn{0, 1} : u.half();
      B base = B(355) / 113 / den;
      B bds = {base.l >> level, (base.h >> level) + 1};
      a[i] = {mid(m.c), mid(m.s), top(bds)};
      work(i, Range{m, m.plus(u.opposite()), m.plus(u)});
      if (2 * i < N) {
        self(self, 2 * i, w, m.plus(w.opposite()), level + 1);
        self(self, 2 * i + 1, w, m.plus(w), level + 1);
      }
    };
    rec(rec, 1, q, q, 0);
  }
  void fill(int d) {
    fill(d, [](int, Range) {});
  }
};
struct Revolve {
  int b, u, v; // circle radius, perpendicular components
  int db, tilt, bmax;
};
struct Slice {
  int z, r, err, rmax;
  Revolve t[2];
  int zdiff, emin;
};
enum Type { PairedFree, PairTriple, SharedFree, SharedTriple, TwoPairs };
struct Spec {
  Type family;
  int i, j, k, l, n;
  V h, base;
};
Spec load(int id, vector<V> &old) {
  ifstream f("diagrams");
  assert(f);
  auto read = [&]() {
    int b[6];
    for (auto &x : b)
      f >> x;
    assert(f);
    V v{};
    for (int i = 0; i < 3; i++)
      v[i] = b[i] + b[i + 3] * phi;
    return v;
  };
  Spec q{};
  for (int a = 1; a <= 32; a++) {
    int j;
    Spec s{};
    f >> j >> s.i >> s.j >> s.k >> s.l >> s.n;
    assert(j == a);
    s.h = read();
    s.base = read();
    if (a == id)
      q = s;
  }
  for (int i = 0; i < 64; i++)
    old.push_back(read());
  if (q.l == 1)
    q.family = (q.i == 1 ? SharedFree : PairedFree);
  else if (q.k == 3 || q.j == 3)
    q.family = q.i == 1 ? SharedTriple : PairTriple;
  else
    q.family = TwoPairs;
  return q;
}
struct Chart {
  Spec cfg;
  Charts angles[4]; // 0: polar of X, 1: azimuth of X, 2: angle of split Y, 3:
                    // independent split A (or axis azimuth)
  Slice cuts[N];
  B m, radius, height, lo, hi;
  int A, nomM, co, si;
  W old[64];
  int rt, ro, edge2;
  void init(int id) {
    vector<V> set;
    cfg = load(id, set);
    auto [family, i, j, k, l, n, h, b] = cfg;
    V ez = inv(root(norm(h))) * h, ey = inv(root(norm(b))) * b,
      ex = cross(ey, ez);
    for (int t = 0; t < 64; t++)
      old[t] = truncate({dot(ex, set[t]), dot(ey, set[t]), dot(ez, set[t])});
    m = root(norm(h));
    nomM = mid(m);
    rt = mid(root(T));
    ro = mid(root(2 * sq(p)));
    edge2 = mid(root(edge));
    B R = root(L);
    lo = -R;
    hi = R;
    radius = 0;
    height = 0;
    B pairA = 0, pairY = 0;
    co = U;
    si = 0;
    int da = 4 * n, dx = 1;
    if (family == PairTriple) {
      // The pair sum and triple sum are both parallel to h.
      pairA = (k == 3 ? -2 : 1) * m;
      height = (k == 3 ? 1 : (i == 0 ? -2 : -1)) * m;
      radius = root(L - sq(pairA) / 4);
      if (height.h < 0) {
        height = -height;
        co = -U;
      }
    }
    if (family == PairedFree) {
      pairA = m;
      pairY = (i ? -1 : -2) * m;
      radius = root(L - sq(pairA) / 4);
    }
    if (family == SharedFree || family == SharedTriple) {
      da = 2 * n;
      B zshared = i == 1 && j == 1 ? B(0) : m / 2;
      radius = root(L - sq(m - zshared));
      B sz = j == 1 ? zshared : -m - zshared;
      B sr = j == 1 ? radius : -radius;
      height = root(sq(sz) + sq(sr));
      co = mid(sz / height);
      si = mid(sr / height);
      pairY = height;
    }
    if (family == SharedTriple || family == PairTriple) {
      lo = maxb(lo, (sq(height) - 3 * L) / (2 * height));
      hi = height / 3;
    }
    if (family == TwoPairs) {
      dx = 2 * n;
      da = 2;
      if (i == 1) {
        lo = maxb(lo, (sq(m) - 3 * L) / (2 * m));
        lo = maxb(lo, (4 * sq(m) - 3 * L) / (4 * m));
      } else {
        lo = maxb(lo, (sq(m) - 3 * L) / (2 * m));
        hi = minb(hi, (3 * L - sq(m)) / (2 * m));
      }
    }
    assert(lo.h < hi.l);
    A = mid(radius);
    angles[3].fill(da);
    angles[2].fill(2);
    angles[1].fill(dx);
    angles[0].fill(2, [&](int cell, Range g) {
      Slice &u = cuts[cell];
      u = {};
      auto f = [&](B cosine) { return lo + (hi - lo) * (1 - cosine) / 2; };
      B Z = f(g.center.c), Zlo = f(g.left.c), Zhi = f(g.right.c);
      B z{Zlo.l, Zhi.h};
      B r = root(L - sq(z)), R0 = root(L - sq(Z));
      B ez = absb(z - Z), er = absb(r - R0), delta = root(sq(ez) + sq(er));
      u.z = mid(Z);
      u.r = mid(R0);
      u.err = top(delta);
      u.rmax = top(r);
      auto rotor = [&](Revolve &out, B constant, int s) {
        B lev = constant + s * Z;
        B len2 = s ? sq(constant) + L + 2 * s * constant * z : sq(constant);
        B norm0 = s ? sq(constant) + L + 2 * s * constant * Z : sq(constant);
        assert(len2.l > 0);
        B l = root(norm0), b0 = root(L - norm0 / 4), b = root(L - len2 / 4);
        out.b = mid(b0);
        out.u = mid(b0 * lev / l);
        out.v = mid(-s * b0 * R0 / l);
        out.db = top(absb(b - b0));
        out.tilt = s ? top(minb(B(2), delta / root(len2))) : 0;
        out.bmax = top(b);
        if (s == -1 && (family == SharedTriple || family == PairTriple)) {
          // X has the least height in the triple.
          u.zdiff = top(maxb(B(0), height - 3 * z));
          u.emin = mid(B(root(sq(2 * b * r / root(len2))).l,
                         root(sq(2 * b * r / root(len2))).l)) -
                   3;
        }
      };
      if (family == TwoPairs) {
        rotor(u.t[0], m, -1);
        if (i == 1)
          rotor(u.t[1], -2 * m, 1);
        else
          rotor(u.t[1], -m, -1);
      } else
        rotor(u.t[1],
              family == PairTriple || family == SharedTriple ? height : pairY,
              family == PairTriple || family == SharedTriple ? -1 : 0);
    });
  }
};

struct Layout {
  // four times each shift on h,A,X,Y respectively
  int coef[32][4]{};
  int q = 0;
  int mate[32]{};
  int shape;
  array<array<int, 4>, 5> arrows;
  void build(Spec s) {
    shape = s.family;
    using Vec = array<int, 4>;
    vector<Vec> v;
    auto push = [&](Vec x) { v.push_back(x); };
    auto split = [&](Vec x, int u) {
      for (auto &t : x) {
        assert(t % 2 == 0);
        t /= 2;
      }
      x[u] += 4;
      push(x);
      x[u] -= 8;
      push(x);
    };
    auto three = [&](Vec x) {
      push({0, 0, 4, 0});
      x[2] -= 4;
      split(x, 3);
    };
    if (s.family == PairedFree || s.family == PairTriple) {
      split({s.k == 3 ? -8 : 4, 0, 0, 0}, 1);
      if (s.l) {
        split({s.i ? -4 : -8, 0, 0, 0}, 3);
        push({0, 0, 4, 0});
      } else
        three({s.k == 3 ? 4 : (s.i == 0 ? -8 : -4), 0, 0, 0});
    } else if (s.family == SharedFree || s.family == SharedTriple) {
      int m = s.j == 1 ? 0 : 2;
      push({4 - m, -4, 0, 0});
      push(s.j == 1 ? Vec{-4, -4, 0, 0} : Vec{m, 4, 0, 0});
      Vec z = s.j == 1 ? Vec{0, 4, 0, 0} : Vec{-6, -4, 0, 0};
      if (s.l) {
        split(z, 3);
        push({0, 0, 4, 0});
      } else
        three(z);
    } else {
      push({0, 0, 4, 0});
      split({4, 0, -4, 0}, 1);
      if (s.i == 1)
        split({-8, 0, 4, 0}, 3);
      else
        split({-4, 0, -4, 0}, 3);
    }
    assert(v.size() == 5);
    copy(v.begin(), v.end(), arrows.begin());
    set<Vec> all;
    for (int i = 0; i < 32; i++) {
      Vec x{};
      for (int j = 0; j < 5; j++)
        if (i >> j & 1)
          for (int k = 0; k < 4; k++)
            x[k] += v[j][k];
      if (!x[1] && !x[2] && !x[3]) {
        assert(x[0] % 4 == 0);
        continue;
      }
      all.insert(x);
    }
    fill(mate, mate + 32, -1);
    for (auto x : all) {
      Vec v = x;
      for (int &y : v)
        y = -y;
      if (v < x && all.count(v))
        continue;
      if (all.count(v))
        mate[q] = q;
      for (int j : x)
        assert(abs(j) <= 16);
      copy(x.begin(), x.end(), coef[q++]);
    }
  }
};
inline W yaw(W v, const Angle &t) {
  return {mul(t.c, v.x) - mul(t.s, v.y), mul(t.s, v.x) + mul(t.c, v.y), v.z};
}
inline W rotary(const Revolve &q, const Angle &theta, const Angle &az) {
  return yaw({mul(q.u, theta.s), mul(q.b, theta.c), mul(q.v, theta.s)}, az);
}
inline int hyp(int a, int b) {
  auto t = I(a) * a + I(b) * b;
  int s = int(sqrt(double(t))) + 1;
  assert(I(s) * s >= t);
  return s;
}
inline int dV(const Revolve &q, const Angle &t) {
  int ph = up(q.tilt, min(U, abs(t.s) + t.e + 3));
  return hyp(q.db, up(q.bmax, hyp(t.e, ph))) + 8;
}
struct Motion {
  W x, a, y;
  int ra, rx, ry;
};
struct Cell {
  int p[4] = {1, 1, 1, 1};
};
struct Data : Chart, Layout {
  double weight[4];
  void begin(int id) {
    init(id);
    build(cfg);
    for (int i = 0; i < 4; i++)
      weight[i] = angles[i].width;
    if (shape == TwoPairs)
      weight[1] *= 1.65;
  }
  // Map the local positive pole onto (si,0,co).
  W tilt(W v) {
    return {mul(co, v.x) + mul(si, v.z), v.y, mul(co, v.z) - mul(si, v.x)};
  }
  bool motion(const Cell &b, Motion &w) {
    auto &g = cuts[b.p[0]];
    auto &az = angles[1].a[b.p[1]];
    auto &theta = angles[2].a[b.p[2]];
    auto &ref = angles[3].a[b.p[3]];
    if (g.emin > 0 && theta.s > theta.e + 4 &&
        mul(g.emin, theta.s - theta.e - 4) > g.zdiff)
      return false;
    W rawX = {mul(g.r, az.c), mul(g.r, az.s), g.z};
    w.rx = hyp(g.err, up(az.e, g.rmax)) + 8;
    const auto &t = g.t[1];
    W rawY = rotary(t, theta, az);
    w.ry = dV(t, theta);
    if (shape == PairedFree || shape == SharedFree) {
      rawY = {mul(t.b, theta.s), mul(t.b, theta.c), 0};
    } else
      w.ry += up(az.e, min(t.bmax, hyp(rawY.x, rawY.y) + w.ry + 64));
    if (shape == TwoPairs) {
      auto &t0 = g.t[0];
      w.a = rotary(t0, ref, az);
      w.ra = dV(t0, ref);
      w.ra += up(az.e, min(t0.bmax, hyp(w.a.x, w.a.y) + w.ra + 64));
    } else {
      w.a = {mul(A, ref.c), mul(A, ref.s), 0};
      w.ra = up(A + 2, ref.e);
    }
    if (shape == SharedFree || shape == SharedTriple) {
      rawY = tilt(rawY);
      w.ry += up(ref.e, min(t.bmax, hyp(rawY.x, rawY.y) + w.ry + 64));
      rawY = yaw(rawY, ref);
      if (shape == SharedTriple) {
        rawX = tilt(rawX);
        w.rx += up(ref.e, min(2 * U, hyp(rawX.x, rawX.y) + w.rx + 64));
        rawX = yaw(rawX, ref);
      }
    }
    if (shape == PairTriple) {
      rawX = tilt(rawX);
      rawY = tilt(rawY);
    }
    w.x = rawX;
    w.y = rawY;
    w.ra += extraPad;
    w.ry += extraPad;
    w.rx += extraPad;
    return true;
  }
};
Data diagram;
struct Position {
  W u;
  int m;
  bool dual;
};
struct Cloud {
  W offset[32];
  int error[32], r[4];
  void make(const Motion &v) {
    r[0] = 0;
    r[1] = v.ra;
    r[2] = v.rx;
    r[3] = v.ry;
    for (int i = 0; i < diagram.q; i++) {
      auto c = diagram.coef[i];
      W a = v.a * c[1] + v.x * c[2] + v.y * c[3];
      offset[i] = {a.x / 4, a.y / 4, (a.z + diagram.nomM * c[0]) / 4};
      error[i] =
          (abs(c[1]) * r[1] + abs(c[2]) * r[2] + abs(c[3]) * r[3]) / 4 + 24;
    }
  }
  int delta(int a, int b, int s) const {
    auto x = diagram.coef[a], y = diagram.coef[b];
    return (abs(x[1] + s * y[1]) * r[1] + abs(x[2] + s * y[2]) * r[2] +
            abs(x[3] + s * y[3]) * r[3]) /
               4 +
           52;
  }
};
inline bool possible(I d, int a, int r) {
  return d <= I(a + r) * (a + r) && (r >= a || d >= I(a - r) * (a - r));
}
struct List {
  int n;
  int p[2048];
};
struct Stats {
  long long c[60][6]{};
};
using Set = uint64_t;
struct Check {
  Stats S{};
  long long steps = 0;
  vector<Cell> leaves;
  Position pts[64];
  Set adj[64];
  bool pair(const Position &u, const Position &v, const Cloud &g, int s) const {
    auto d = (s > 0 ? u.u + v.u : u.u - v.u).sq();
    return possible(d, diagram.edge2, g.delta(u.m, v.m, s));
  }
  bool tetra(const Cloud &g, int m) {
    // One sign per representative chosen from its available orientations.
    for (int i = 0; i < m; i++) {
      auto &a = pts[i];
      Set jset = 0, pl = 0, mi = 0;
      for (int j = 0; j < i; j++) {
        auto &b = pts[j];
        int u = g.delta(a.m, b.m, -1), v = g.delta(a.m, b.m, +1);
        auto A = (a.u - b.u).sq(), B = (a.u + b.u).sq();
        bool same = possible(A, diagram.edge2, u) && possible(B, diagram.ro, v);
        bool opp = (a.dual || b.dual) && possible(A, diagram.ro, u) &&
                   possible(B, diagram.edge2, v);
        if (same)
          pl |= 1ull << j;
        if (opp)
          mi |= 1ull << j;
      }
      jset = pl | mi;
      adj[i] = jset;
      if (__builtin_popcountll(jset) < 3)
        continue;
      while (jset) {
        int j = __builtin_ctzll(jset);
        jset &= (jset - 1);
        Set kset = adj[j] & adj[i];
        while (kset) {
          int k = __builtin_ctzll(kset);
          kset &= kset - 1;
          if (adj[k] & adj[j] & adj[i])
            return true;
        }
      }
    }
    return false;
  }
  bool oct(const Cloud &g, int m) {
    Set good = 0;
    for (int i = 0; i < m; i++) {
      auto &a = pts[i];
      bool ok = a.dual;
      for (int j = 0; j < m && !ok; j++) {
        if (i == j)
          continue;
        auto &b = pts[j];
        ok = possible((a.u + b.u).sq(), 0, g.delta(a.m, b.m, 1)) ||
             (b.dual && possible((a.u - b.u).sq(), 0, g.delta(a.m, b.m, -1)));
      }
      if (!ok)
        continue;
      Set n = 0, t = good;
      while (t) {
        int j = __builtin_ctzll(t);
        t &= t - 1;
        auto &b = pts[j];
        if (!pair(a, b, g, 1) || !pair(a, b, g, -1))
          continue;
        if (adj[j] & n)
          return true;
        n |= 1ull << j;
      }
      adj[i] = n;
      good |= 1ull << i;
    }
    return false;
  }
  bool test(const Cloud &g, List &in, List &out, bool isT) {
    int m = 0;
    int radius = isT ? diagram.rt : diagram.ro;
    for (int i = 0; i < in.n; i++) {
      int k = in.p[i], j = k >> 6;
      auto v = g.offset[j] + diagram.old[k & 63];
      if (possible(v.sq(), radius, g.error[j]))
        out.p[m++] = k;
    }
    out.n = m;
    if (m > (isT ? 34 : 32))
      return true;
    for (int i = 0; i < m; i++) {
      int k = out.p[i], j = k >> 6;
      pts[i] = {g.offset[j] + diagram.old[k & 63], j, diagram.mate[j] != -1};
    }
    if (isT)
      return m >= 4 && tetra(g, m);
    return m >= 3 && oct(g, m);
  }
  void go(Cell cell, int depth, List &pt, List &po) {
    auto &s = S.c[depth];
    s[0]++;
    steps++;

    Motion w;
    if (!diagram.motion(cell, w))
      return;
    s[1]++;
    Cloud cloud;
    cloud.make(w);
    List t, o;
    if (!test(cloud, pt, t, true))
      return;
    s[2]++;
    if (!test(cloud, po, o, false))
      return;
    s[3]++;
    s[4] += t.n;
    s[5] += o.n;
    int l = -1;
    for (int i = 0; i < 4; i++)
      if (cell.p[i] < N / 2 && (l < 0 || diagram.weight[i] * cell.p[l] >
                                             diagram.weight[l] * cell.p[i]))
        l = i;
    if (l < 0) {
      leaves.push_back(cell);
      if (leaves.size() > 10) {
        cerr << "Unresolved cells at the depth limit" << endl;
        abort();
      }
      return;
    }
    Cell p = cell;
    p.p[l] *= 2;
    go(p, depth + 1, t, o);
    p.p[l]++;
    go(p, depth + 1, t, o);
  }
};

#ifndef INSTRUMENTS
int main(int argc, char **argv) {
  if (argc != 3)
    return 1;
  int start = atoi(argv[1]), end = atoi(argv[2]);
  assert(1 <= start && start <= end && end <= 32);
  bool complete = true;
  for (int row = start; row <= end; row++) {
    auto now = chrono::steady_clock::now();
    diagram.q = 0;
    diagram.begin(row);
    List all{};
    for (int i = 0; i < diagram.q * 64; i++)
      all.p[all.n++] = i;
    long long nodes = 0, terminal = 0, prunes[4]{};
    int high = 0;
    // Split each full angular range into eight equal parts.
#pragma omp parallel reduction(+ : nodes, terminal, prunes)            \
    reduction(max : high)
    {
      Check s{};
#pragma omp for schedule(dynamic, 1)
      for (int k = 0; k < 4096; k++) {
        Cell c;
        for (int j = 0; j < 4; j++)
          c.p[j] = 8 + ((k >> (3 * j)) & 7);
        s.go(c, 12, all, all);
      }
      for (auto &c : s.leaves) {
#pragma omp critical
        cerr << row << " terminal " << c.p[0] << " " << c.p[1] << " " << c.p[2]
             << " " << c.p[3] << endl;
      }
      terminal += s.leaves.size();
      nodes += s.steps;
      for (int j = 12; j < 60; j++) {
        auto &v = s.S.c[j];
        if (v[0])
          high = max(high, j);
        for (int l = 0; l < 3; l++)
          prunes[l] += v[l] - v[l + 1];
        prunes[3] += v[3];
      }
    }
    assert(nodes == 4096 + 2 * (prunes[3] - terminal));
    assert(nodes == prunes[0] + prunes[1] + prunes[2] + prunes[3]);
    if (terminal)
      complete = false;
    cout << row << " " << diagram.q << " " << nodes << " " << high << " "
         << prunes[0] << " " << prunes[1] << " " << prunes[2] << " " << terminal
         << " "
         << chrono::duration<double>(chrono::steady_clock::now() - now).count()
         << endl;
  }
  return complete ? 0 : 2;
}
#endif
