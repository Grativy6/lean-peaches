// Independent numerical controls for the interval program. Not used for
// elimination.
#define INSTRUMENTS
#include "ranges.cpp"

using F = long double;
struct Pt {
  F x = 0, y = 0, z = 0;
  Pt operator*(F k) const { return {x * k, y * k, z * k}; }
  Pt operator+(Pt t) const { return {x + t.x, y + t.y, z + t.z}; }
  Pt operator-(Pt t) const { return {x - t.x, y - t.y, z - t.z}; }
  F dot(Pt t) const { return x * t.x + y * t.y + z * t.z; }
  F len() const { return sqrtl(dot(*this)); }
  Pt unit() const { return (*this) * (1 / len()); }
  Pt cross(Pt t) const {
    return {y * t.z - z * t.y, z * t.x - x * t.z, x * t.y - y * t.x};
  }
  W fix() const {
    return {int(roundl(x * U)), int(roundl(y * U)), int(roundl(z * U))};
  }
};
Pt at(W v) { return {F(v.x) / U, F(v.y) / U, F(v.z) / U}; }
F at(B v) { return F(v.l + v.h) / S / 2; }
Pt at(V v) { return {at(v[0]), at(v[1]), at(v[2])}; }
const F golden = (1 + sqrtl(5)) / 2, shortSide = golden - 1, L0 = 3 - golden,
        rho = sqrtl(L0), pi0 = acosl(-1);
const Pt pole{0, 0, 1};
Pt xy(F t) { return {cosl(t), sinl(t), 0}; }
F root0(F r) {
  assert(r > -1e-15L);
  return sqrtl(max(F(0), r));
}
using Arg = array<F, 4>;

// Rebuild the arrows in physical space from lengths and circles.
struct Draw {
  Pt h, A, X, Y;
  Pt arrow[5];
  int pos = 0;
  bool sorted = true;
  void split(Pt total, Pt arm) {
    arrow[pos++] = total * .5L + arm;
    arrow[pos++] = total * .5L - arm;
  }
  Pt turn(Pt normal, Pt fixed, F a) {
    return (fixed * cosl(a) + fixed.cross(normal.unit()) * sinl(a)) *
           root0(L0 - normal.dot(normal) / 4);
  }
  void group(Pt total, Pt col, Pt zero, Pt ninety, const Arg &z) {
    F t = total.len();
    F low = max(-rho, (t * t - 3 * L0) / (2 * t));
    F h = low + (t / 3 - low) * powl(sinl(z[0] / 2), 2);
    F rr = root0(L0 - h * h);
    Pt radial = zero * cosl(z[1]) + ninety * sinl(z[1]);
    X = col * h + radial * rr;
    Pt rest = total - X;
    Y = turn(rest, col.cross(radial), z[2]);
    arrow[pos++] = X;
    split(rest, Y);
    sorted = h <= min(col.dot(arrow[3]), col.dot(arrow[4])) + 1e-14;
  }
  void set(const Arg &z) {
    auto [f, i, j, k, l, n, H, b] = diagram.cfg;
    F m = at(H).len();
    h = pole * m;
    Pt init = xy(z[3]);
    Pt side = pole.cross(init);
    if (f == TwoPairs) {
      F l0 = (m * m - 3 * L0) / (2 * m), l1 = (4 * m * m - 3 * L0) / (4 * m);
      F lo = max(-rho, i == 1 ? max(l0, l1) : l0),
        hi = i == 1 ? rho : min(rho, -l0);
      F y = lo + (hi - lo) * powl(sinl(z[0] / 2), 2);
      X = pole * y + xy(z[1]) * root0(L0 - y * y);
      arrow[pos++] = X;
      Pt tangent = pole.cross(xy(z[1]));
      auto a = h - X, b = i == 1 ? X - h * 2 : (h + X) * (-1);
      A = turn(a, tangent, z[3]);
      Y = turn(b, tangent, z[2]);
      split(a, A);
      split(b, Y);
    } else {
      Pt rest;
      if (i == 1) {
        Pt base = j == 1 ? Pt{} : h * .5L;
        A = init * root0(L0 - (h - base).dot(h - base));
        Pt common = base + A;
        arrow[pos++] = h - common;
        arrow[pos++] = j == 1 ? (common + h) * (-1) : common;
        rest = j == 1 ? common : (h + common) * (-1);
      } else {
        Pt a = k == 3 ? h * (-2) : h;
        A = init * root0(L0 - a.dot(a) / 4);
        split(a, A);
        rest = (i == 0 && k != 3) ? h * (-2) : k == 3 ? h : h * (-1);
      }
      if (l) {
        Pt t = xy(z[1]);
        if (i == 1)
          Y = turn(rest, side, z[2]);
        else
          Y = xy(pi0 / 2 - z[2]) * root0(L0 - rest.dot(rest) / 4);
        split(rest, Y);
        X = t * (rho * sinl(z[0])) + pole * (-rho * cosl(z[0]));
        arrow[pos++] = X;
      } else {
        Pt u = rest.unit(), v = i == 1 ? side : Pt{0, 1, 0};
        group(rest, u, v.cross(u), v, z);
      }
    }
    assert(pos == 5);
    for (int k = 0; k < 5; k++) {
      auto c = diagram.arrows[k];
      assert(
          (arrow[k] * 4 - (h * c[0] + A * c[1] + X * c[2] + Y * c[3])).len() <
          1e-9);
      assert(fabsl(arrow[k].len() - rho) < 1e-9);
    }
    auto cover = [&](int u, int v, int w) {
      Pt x{}, y{};
      int both = 0;
      for (int m = 0; m < 5; m++) {
        if (u >> m & 1)
          x = x + arrow[m];
        if (v >> m & 1)
          y = y + arrow[m];
        if ((u & v) >> m & 1)
          both++;
      }
      return (x - h).len() < 1e-9 && (y + h).len() < 1e-9 && both == w;
    };
    bool yes = false;
    for (int a = 0; a < 32 && !yes; a++)
      if (__builtin_popcount(a) == i + k)
        for (int b = 0; b < 32; b++)
          if (__builtin_popcount(b) == j + k && cover(a, b, k)) {
            yes = true;
            break;
          }
    assert(yes);
  }
};
void balls() {
  mt19937 gen(20261218);
  int num = 0, valid = 0;
  for (int row = 1; row <= 32; row++) {
    diagram.q = 0;
    diagram.begin(row);
    for (int it = 0; it < 1800; it++) {
      Cell c;
      Arg z;
      for (int j = 0; j < 4; j++) {
        int n = 1 << (3 + gen() % 12);
        int a = gen() % n;
        F r = it < 500 ? F(gen() % 2) : F(gen()) / gen.max();
        z[j] = (a + r) * diagram.angles[j].width / n;
        c.p[j] = n + a;
      }
      Draw draw;
      draw.set(z);
      num++;
      Motion w;
      if (!diagram.motion(c, w)) {
        assert(!draw.sorted);
        continue;
      }
      valid++;
      assert((draw.A - at(w.a)).len() * U <= w.ra);
      assert((draw.X - at(w.x)).len() * U <= w.rx);
      assert((draw.Y - at(w.y)).len() * U <= w.ry);
      Cloud g;
      g.make(w);
      for (int j = 0; j < diagram.q; j++) {
        auto a = diagram.coef[j];
        Pt u = (draw.h * a[0] + draw.A * a[1] + draw.X * a[2] + draw.Y * a[3]) *
               .25;
        assert((u - at(g.offset[j])).len() * U <= g.error[j]);
      }
    }
  }
  cout << num << " controls, all signed block sums and lengths valid; " << valid
       << " kept cells enclose the independent samples.\n";
}

void hinge() {
  diagram.q = 0;
  diagram.begin(31);
  Pt h = at(diagram.cfg.h);
  assert(fabsl(h.len() - sqrtl(3)) < 1e-8);
  Pt ez = h.unit(), ey = at(diagram.cfg.base).unit(), ex = ey.cross(ez);
  auto face = [&](Pt t) { return Pt{t.dot(ex), t.dot(ey), t.dot(ez)}; };
  F q = (sqrtl(2) * shortSide - L0) / 3, x = 3 * (1 + q) / 8,
    y = 3 * (q - 1) / 4;
  F r = root0((L0 - 2 * x * x - y * y) / 2);
  Pt a = face({x + r, x - r, -y}), c = face({q - x - r, q - x + r, -q + y}),
     base = pole * sqrtl(3), D = (base + c) * (-1);
  Pt vx = D.cross(pole).unit() * root0(L0 - D.dot(D) / 4),
     vy = D.unit().cross(vx);
  Check pass;
  int steps = 0;
  for (int trial = 0; trial < 64; trial++) {
    Pt J = vx * cosl(2 * pi0 * trial / 64) + vy * sinl(2 * pi0 * trial / 64);
    Pt tri[3] = {c, D * .5 + J, D * .5 - J};
    F ref = atan2l(a.y, a.x);
    int s = 0;
    F rot = 0, alpha = 0;
    for (int sg : {1, -1})
      for (int m = 0; m < 3; m++) {
        F a0 = fmodl(sg * ref + 2 * pi0 * m / 3 + 4 * pi0, pi0);
        if (a0 >= 0 && a0 <= pi0 / 6) {
          s = sg;
          rot = 2 * pi0 * m / 3;
          alpha = a0;
        }
      }
    assert(s);
    for (auto &v : tri) {
      Pt w = xy(rot);
      F a = v.x * w.x - s * v.y * w.y, b = v.x * w.y + s * v.y * w.x;
      v = {-a, b, -v.z};
    }
    sort(tri, tri + 3, [](Pt a, Pt b) { return a.z < b.z; });
    Pt X = tri[0], d = (pole * sqrtl(3)) - X, u = (tri[2] - tri[1]) * .5;
    F lo = (3 - 3 * L0) / (2 * sqrtl(3));
    F t = acosl(1 - 2 * (X.z - lo) / (sqrtl(3) / 3 - lo)),
      az = atan2l(X.y, X.x);
    if (az < 0)
      az += 2 * pi0;
    Pt tangent = pole.cross(xy(az));
    F spin = atan2l(u.dot(tangent.cross(d.unit())), u.dot(tangent));
    Arg z = {t, az, spin, alpha};
    Draw draw;
    draw.set(z);
    assert(draw.sorted);
    List old{}, next;
    for (int i = 0; i < diagram.q * 64; i++)
      old.p[old.n++] = i;
    for (int j = 3; j <= 14; j++) {
      Cell c;
      for (int u = 0; u < 4; u++) {
        F f = z[u] / diagram.angles[u].width;
        assert(f >= 0 && f <= 1);
        int n = 1 << j;
        c.p[u] = n + min(n - 1, int(f * n));
      }
      Motion v;
      assert(diagram.motion(c, v));
      Cloud g;
      g.make(v);
      assert(pass.test(g, old, next, false));
      old = next;
      steps++;
    }
    assert(old.n <= 32);
  }
  cout << "64 known octahedra from the hinge remain accepted across " << steps
       << " nested tests.\n";
}

void planted() {
  Check s;
  int r = diagram.rt, e = diagram.edge2;
  const F h = shortSide / sqrtl(2);
  W a[4] = {Pt{h, h, h}.fix(), Pt{h, -h, -h}.fix(), Pt{-h, h, -h}.fix(),
            Pt{-h, -h, h}.fix()};
  // Retain the tetrahedron when half the representatives are reversed.
  for (int i = 0; i < 4; i++)
    diagram.coef[i][0] = diagram.coef[i][1] = diagram.coef[i][2] =
        diagram.coef[i][3] = 0;
  for (int k = 0; k < 4; k++)
    diagram.mate[k] = k;
  diagram.old[0] = {};
  Cloud g{};
  List in{}, out;
  for (int i = 0; i < 4; i++)
    in.p[in.n++] = i * 64;
  for (int j = 0; j < 16; j++) {
    for (int i = 0; i < 4; i++) {
      g.offset[i] = a[i] * (j >> i & 1 ? 1 : -1);
      g.error[i] = 8;
    }
    assert(s.test(g, in, out, true));
  }
  assert(!s.test(g, in, out, false));
  g.offset[3] = a[0];
  assert(!s.test(g, in, out, true));
  cout << "All sixteen representative choices for a known tetrahedron pass. "
          "The duplicate-corner control fails.\n";
}
int main() {
  balls();
  hinge();
  planted();
}
