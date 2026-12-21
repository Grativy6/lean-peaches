#include <bits/stdc++.h>
using namespace std;
using I = long long;
using Q = __int128_t;
constexpr I S = 1ll << 44;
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
Q low(Q v) { return v >> 44; }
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
using Pair = array<V, 2>;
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
using M = array<array<int, 4>, 5>;
vector<M> pats;
vector<V> H;
V read() {
  int b[6];
  for (int &x : b)
    cin >> x;
  assert(cin);
  V v{};
  for (int i = 0; i < 3; i++)
    v[i] = b[i] + b[i + 3] * phi;
  return v;
}
struct Angular {
  V U, Vv;
  void setup(V axis, B r2) {
    V best{};
    for (int i = 0; i < 3; i++) {
      V e{};
      e[i] = 1;
      V t = cross(e, axis);
      if (norm(t).l > norm(best).l)
        best = t;
    }
    auto f = cross(axis, best);
    U = root(r2 / norm(best)) * best;
    Vv = root(r2 / norm(f)) * f;
  }
  V turn(B t, int sign) const {
    return (sign * inv(1 + sq(t))) * ((1 - sq(t)) * U + (2 * t) * Vv);
  }
};
struct Run {
  long long count[10]{};
  int id, task;
  V h, z, c, d, e, offset, axis;
  B bis, C;
  Angular angle;
  bool coupled;
  M m;
  V consts[5];
  int sign, flip;
  vector<int> all;
  // X=c+i*U+j*V, Y=d+k*U+l*V
  int a0, b0;
  bool clique(vector<V> &pts, int required, vector<int> &ix) {
    if (required == 1)
      return !ix.empty();
    for (int i = 0; i + required <= ix.size(); i++) {
      vector<int> good;
      for (int j = i + 1; j < ix.size(); j++)
        if ((norm(pts[ix[i]] - pts[ix[j]]) - edge).zero())
          good.push_back(ix[j]);
      if (good.size() + 1 >= required && clique(pts, required - 1, good))
        return true;
    }
    return false;
  }
  bool arc(B t, int depth, const vector<int> &ids) {
    count[3]++;
    count[4] = max(count[4], (long long)depth);
    V a = angle.turn(t, sign), x, y;
    bool split = false;
    if (coupled) {
      V b = a - (dot(axis, a) / norm(axis)) * axis;
      B b2 = norm(b);
      B res = bis * b2 - sq(C);
      if (res.h < 0)
        return false;
      if (b2.l < S / 100000)
        split = true;
      else {
        V v =
            inv(b2) * (C * b + flip * root(res / norm(axis)) * cross(axis, b));
        x = c + a;
        y = d + v;
      }
    } else {
      x = c + a0 * a;
      y = d + b0 * a;
    }
    I mid = (t.l + t.h) / 2;
    if (split) {
      if (depth > 36)
        return true;
      return arc({t.l, mid}, depth + 1, ids) || arc({mid, t.h}, depth + 1, ids);
    }
    V W[32]{};
    for (int i = 0; i < 5; i++) {
      V v = consts[i] + m[i][2] * x + m[i][3] * y;
      for (auto &b : v) {
        b.l = max(-2 * S, b.l);
        b.h = min(2 * S, b.h);
        if (b.h < b.l)
          return false;
      }
      if (!(norm(v) - L).zero())
        return false;
      for (int j = 0; j < (1 << i); j++)
        W[j + (1 << i)] = W[j] + v;
    }
    vector<int> cand;
    for (int i : ids)
      if ((norm(W[i / 64] + H[i % 64]) - T).zero())
        cand.push_back(i);
    if (cand.size() < 4)
      return false;
    if (cand.size() < 40 || depth >= 24) {
      vector<V> pts;
      for (int i : cand)
        pts.push_back(W[i / 64] + H[i % 64]);
      vector<int> ix(pts.size());
      iota(ix.begin(), ix.end(), 0);
      if (!clique(pts, 4, ix))
        return false;
    }
    if (depth >= 36)
      return true;
    return arc({t.l, mid}, depth + 1, cand) || arc({mid, t.h}, depth + 1, cand);
  }
  bool circles() {
    count[2]++;
    if (all.empty()) {
      all.resize(2048);
      iota(all.begin(), all.end(), 0);
    }
    for (sign = -1; sign <= 1; sign += 2) {
      for (flip = -1; flip <= (coupled ? 1 : -1); flip += 2) {
        // Cover the circle by two rational half-turn charts.
        for (int j = -8; j < 8; j++)
          if (arc({j * S / 8, (j + 1) * S / 8}, 0, all))
            return true;
      }
    }
    return false;
  }
  bool test(int idx) {
    task = idx;
    m = pats[idx];
    count[0]++;
    for (int j = 0; j < 5; j++) {
      consts[j] = m[j][0] * h + m[j][1] * z;
      if (!m[j][2] && !m[j][3] && !(norm(consts[j]) - L).zero())
        return false;
    }
    for (auto v : m)
      assert(v[2] || v[3]);
    count[1]++;
    coupled = idx == 42;
    if (coupled) {
      V J = h + z, K = h - z;
      c = B(-1) / 2 * J;
      d = B(-1) / 2 * K;
      B a = L - norm(c);
      bis = L - norm(d);
      if (a.h < 0 || bis.h < 0)
        return false;
      C = (L - a - bis) / 2;
      if ((a * bis - sq(C)).h < 0)
        return false;
      assert(!C.zero() && norm(K).l > 0);
      axis = K;
      angle.setup(J, a);
      return circles();
    }
    // Three (or four) lengths depend on the same linear combination.
    int i = -1, u = 0, v = 0;

    for (int j = 0; j < 5; j++) {
      int cnt = 0;
      for (auto t : m)
        if (t[2] * m[j][3] == t[3] * m[j][2])
          cnt++;
      if (cnt >= 3) {
        i = j;
        u = m[j][2];
        v = m[j][3];
        break;
      }
    }
    assert(i >= 0);
    vector<V> shifts;
    int other = -1;
    for (int j = 0; j < 5; j++) {
      if (m[j][2] * v == m[j][3] * u) {
        int f = u ? m[j][2] * u : m[j][3] * v;
        assert(abs(f) == 1);
        shifts.push_back(f * consts[j]);
      } else
        other = j;
    }
    V A = shifts[0], J = shifts[1] - A, K = shifts[2] - A;
    V n = cross(J, K);
    B mag = norm(n);
    assert(norm(J).l > 0 && norm(K).l > 0 && norm(J - K).l > 0);
    if (mag.l <= 0) {
      // A collinear triple is impossible. The augmented equations
      // 2 x.J=-J^2 and 2 x.K=-K^2 would require this vector to vanish.
      B mine = norm(norm(K) * J - norm(J) * K);
      if ((4 * L * mag - mine).h < 0)
        return false;
      return true;
    }
    V w = inv(2 * mag) * ((-norm(J)) * cross(K, n) + (-norm(K)) * cross(n, J));
    B delta = L - norm(w);
    if (delta.h < 0)
      return false;
    for (int branch : {-1, 1}) {
      V fix = w + branch * root(delta / mag) * n - A;
      bool ok = true;
      for (auto a : shifts)
        if (!(norm(fix + a) - L).zero())
          ok = false;
      if (!ok)
        continue;
      if (shifts.size() != 3)
        return true;
      // fix=u X+v Y, moving arrow j has direction U. Write all arrows in U.
      int j = other, det = u * m[j][3] - v * m[j][2];
      assert(abs(det) == 1);
      a0 = -v * det;
      b0 = u * det;
      V x = (m[j][3] * det) * fix - a0 * consts[j];
      V y = (-m[j][2] * det) * fix - b0 * consts[j];
      int signOther = 0;
      V b;
      for (int l = 0; l < 5; l++)
        if (l != j) {
          int s = a0 * m[l][2] + b0 * m[l][3];
          if (s) {
            assert(!signOther);
            signOther = s;
            b = consts[l] + m[l][2] * x + m[l][3] * y;
          }
        }
      assert(abs(signOther) == 1);
      V w0 = B(-signOther) / 2 * b;
      B radi = L - norm(w0);
      if (radi.h < 0)
        continue;
      if (norm(w0).l <= 0)
        return true;
      angle.setup(w0, radi);
      c = x + a0 * w0;
      d = y + b0 * w0;
      if (circles())
        return true;
    }
    return false;
  }
};
int main() {
  ifstream file("ntri");
  M m;
  while (file >> m[0][0]) {
    for (int j = 1; j < 20; j++)
      file >> m[j / 4][j % 4];
    assert(file);
    pats.push_back(m);
  }
  assert(pats.size() == 70);
  for (int i = 0; i < 64; i++) {
    V v{};
    for (int j = 0; j < 6; j++) {
      int a = i >> j & 1 ? 1 : -1;
      v[(j / 2 + 1) % 3] = v[(j / 2 + 1) % 3] + a;
      v[(j / 2 + 2) % 3] = v[(j / 2 + 2) % 3] + (j % 2 ? 1 : -1) * a * p;
    }
    H.push_back((B(1) / 2) * v);
  }
  int j = 0, k;
  long long stat[5]{};
  while (cin >> k) {
    Run o{};
    o.id = j++;
    o.h = read();
    V tri = read();
    o.z = inv(3) * (k * root(2) * V{p, p, p} - tri);
    for (int i = 0; i < pats.size(); i++)
      if (o.test(i))
        cout << o.id << " " << i << endl;
    for (int i = 0; i < 4; i++)
      stat[i] += o.count[i];
    stat[4] = max(stat[4], o.count[4]);
  }
  for (auto v : stat)
    cerr << v << " ";
  cerr << endl;
}
