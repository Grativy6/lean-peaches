#include "lift.hpp"
using Pt = array<int, 5>;
struct Ball {
  int val, ip, n;
};

bool planar(int h, Pt *a, int l) {
  // K combination U=X+hY, Y free. Or h=P meaning U=Y, X free.
  int count = 0;
  int poly[4][4]{};
  int rows = 0;
  for (int i = 0; i < l; i++) {
    int v = h == P ? a[i][3] : mod(a[i][4] - a[i][3] * h);
    if (!v) {
      count++;
      continue;
    }
    int r[4]{a[i][0], a[i][1], a[i][2], h == P ? a[i][4] : a[i][3]};
    for (int j = 0; j < 4; j++)
      if (r[j]) {
        if (!poly[j][j]) {
          int t = inv[r[j]];
          for (int k = j; k < 4; k++)
            poly[j][k] = r[k] * t % P;
          ++rows;
          break;
        }
        for (int k = 3; k >= j; k--)
          r[k] = mod(r[k] - r[j] * poly[j][k]);
      }
  }
  return rows < 4 && count >= 2;
}

struct Points {
  int len;
  Pt all[256];
  int lens[256], slope[256], scale[256];
  vector<int> firm, prof[11000], ids;
  static int sq(Pt p) { return mod(p[0] * p[0] + p[1] * p[1] + p[2] * p[2]); }
  void setup(Pt *p, int n, int count) {
    len = count;
    firm.clear();
    for (int id : ids)
      prof[id].clear();
    ids.clear();
    for (int j = 0; j < n; j++) {
      Pt v = p[j];
      int g = v[3], h = v[4];
      all[j] = v;
      lens[j] = sq(v);
      if (!g && !h) {
        firm.push_back(j);
        slope[j] = -1;
        scale[j] = 0;
      } else {
        int i = g ? h * inv[g] % P : P;
        if (prof[i].empty())
          ids.push_back(i);
        prof[i].push_back(j);
        slope[j] = i;
        scale[j] = g ? g : h;
      }
    }
  }
  int inner(int i, int j) const {
    auto &a = all[i], &b = all[j];
    return (a[0] * b[0] + a[1] * b[1] + a[2] * b[2]) % P;
  }
  bool ok(int i, int j, Ball f) const {
    int u = scale[i], v = scale[j], c = mod(inner(i, j) - f.ip);
    if (!u && !v)
      return c == 0 || mod(c + 2 * f.ip) == 0;
    if (!u || !v)
      return true;
    int z = u * v % P;
    int d = mod((u * u % P) * (lens[j] - f.val) +
                (v * v % P) * (lens[i] - f.val) - 2 * z * c);
    return d == 0 || mod(d - 4 * z * f.ip) == 0;
  }
  bool find(const vector<int> &s, Ball f) const {
    if (int(s.size()) < f.n)
      return false;
    // Require at least one clause with n-1 partners, recursively as a clique.
    for (int i = 0; i + f.n <= int(s.size()); i++) {
      if (f.n == 1)
        return true;
      vector<int> next;
      for (int j = i + 1; j < int(s.size()); j++)
        if (ok(s[i], s[j], f))
          next.push_back(s[j]);
      if (find(next, {f.val, f.ip, f.n - 1}))
        return true;
    }
    return false;
  }
  vector<int> candidates(Ball b) const {
    vector<int> s;
    for (int i : firm)
      if (lens[i] == b.val)
        s.push_back(i);
    return s;
  }
  struct E {
    int mat[4][5]{};
    int q = 0;
    bool add(int w, int t, int u, int v, int c) {
      int a[5] = {mod(w), mod(t), mod(u), mod(v), mod(c)};
      for (int j = 0; j < 4; j++)
        if (a[j]) {
          if (!mat[j][j]) {
            int h = inv[a[j]];
            for (int k = j; k < 5; k++)
              mat[j][k] = a[k] * h % P;
            q++;
            return true;
          }
          int h = P - a[j];
          for (int k = j; k < 5; k++)
            a[k] = (a[k] + h * mat[j][k]) % P;
        }
      return !a[4];
    }
    bool ok() {
      if (q < 4)
        return true;
      int x[5] = {0, 0, 0, 0, 1};
      for (int j = 3; j >= 0; j--) {
        int y = 0;
        for (int k = j + 1; k < 5; k++)
          y += mat[j][k] * x[k];
        x[j] = mod(-y);
      }
      return mod(x[0] * x[0] + x[1] * x[1] + x[2] * x[2]) == x[3];
    }
  };
  bool impose(E &e, int i, int j, int v) const {
    int a = scale[i], b = scale[j];
    auto x = all[i], y = all[j];
    return e.add(x[0] * b + y[0] * a, x[1] * b + y[1] * a, x[2] * b + y[2] * a,
                 a * b, inner(i, j) - v);
  }
  bool branch(E e, vector<int> &sel, const vector<int> &cand, Ball f,
              const vector<int> &others, Ball k) const {
    if (sel.size() >= f.n) {
      if (k.n == 0)
        return true;
      vector<int> empty;
      return branch(e, empty, others, k, empty, Ball{0, 0, 0});
    }
    int n = cand.size();
    for (int i = 0; i + f.n <= n + int(sel.size()); i++) {
      int a = cand[i];
      E q = e;
      if (!impose(q, a, a, f.val) || !q.ok())
        continue;
      vector<int> further;
      for (int j = i + 1; j < n; j++)
        if (ok(a, cand[j], f))
          further.push_back(cand[j]);
      if (further.size() + sel.size() + 1 < f.n)
        continue;
      E work[64];
      work[0] = q;
      int count = 1;
      for (int w : sel) {
        int grow = 0;
        for (int o = 0; o < count; o++) {
          E h = work[o], h2 = h;
          if (impose(h, a, w, f.ip) && h.ok())
            work[32 + grow++] = h;
          if (impose(h2, a, w, -f.ip) && h2.ok())
            work[32 + grow++] = h2;
        }
        if (!grow) {
          count = 0;
          break;
        }
        count = grow;
        copy(work + 32, work + 32 + grow, work);
      }
      sel.push_back(a);
      for (int m = 0; m < count; m++)
        if (branch(work[m], sel, further, f, others, k))
          return true;
      sel.pop_back();
    }
    return false;
  }
  bool live(int r, Pt *a, Ball k, Ball l, vector<int> remaining,
            vector<int> other) const {
    E g{};
    int col = r == P ? 4 : 3;
    int f = -1;
    for (int j = 0; j < len; j++) {
      if (r == P ? a[j][3] : mod(a[j][4] - a[j][3] * r))
        continue;
      if (f == -1) {
        f = j;
        continue;
      }
      auto x = a[j], y = a[f];
      int t = x[col], u = y[col];
      if (!g.add(2 * (x[0] * t - y[0] * u), 2 * (x[1] * t - y[1] * u),
                 2 * (x[2] * t - y[2] * u), t * t - u * u, sq(x) - sq(y)) ||
          !g.ok())
        return false;
    }
    vector<int> J, C;
    for (int j : prof[r]) {
      E p = g;
      if (impose(p, j, j, k.val) && p.ok())
        J.push_back(j);
      p = g;
      if (impose(p, j, j, l.val) && p.ok())
        C.push_back(j);
    }
    J.insert(J.end(), remaining.begin(), remaining.end());
    C.insert(C.end(), other.begin(), other.end());
    if (J.size() < k.n || C.size() < l.n || !find(J, k) || !find(C, l))
      return false;
    vector<int> sel;
    return branch(g, sel, J, k, C, l);
  }

  int filter(int phi, Pt *a) const {
    Ball ico{mod(3 - phi), mod(phi - 1), 6},
        cube{mod(6 - 3 * phi), mod(2 - phi), 4};
    auto i = candidates(ico), c = candidates(cube);
    if (find(i, ico))
      return 1; // arbitrary cube directions still possible
    for (int id : ids) {
      if (!planar(id, a, len))
        continue;
      auto &v = prof[id];
      if (v.size() + i.size() < 6 || v.size() + c.size() < 4)
        continue;
      auto s = i;
      s.insert(s.end(), v.begin(), v.end());
      if (!find(s, ico))
        continue;
      s = c;
      s.insert(s.end(), v.begin(), v.end());
      if (find(s, cube) && live(id, a, ico, cube, i, c))
        return 2;
    }
    return 0;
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
  struct Data {
    int l, omit, d, known, a[8][8]{};
  };
  vector<Data> items;
  for (int i : {8}) {
    ifstream f("sp6-8");
    assert(f);
    Data x{};
    x.l = i;
    while (f >> x.omit >> x.d >> x.known) {
      for (int j = 0; j < i; j++)
        for (int k = 0; k < i; k++)
          f >> x.a[j][k];
      assert(f);
      items.push_back(x);
    }
  }
  int raw[8]{}, hits[8]{}, tests[8]{};

#pragma omp parallel for schedule(dynamic, 1) reduction(+ : raw, hits, tests)
  for (int j = 0; j < items.size(); j++) {
    auto &r = items[j];
    thread_local Points pt{};
    int d = inv[r.d];
    Analyze a{};
    Lin s{};
    bool ok = true;
    for (int k = 0; k < r.l; k++) {
      int *p = r.a[k];
      V &v = a.a[k];
      for (int i = 0; i < 3; i++)
        v[i] = mod(mod(p[i] + phi * p[i + 3]) * d);
      v[3] = mod(p[6] * d);
      v[4] = mod(p[7] * d);
      Row u = dot(v, v);
      u[7] = mod(u[7] - 1);
      if (!s.push(u) || !s.restrict7()) {
        ok = false;
        break;
      }
    }
    if (!ok)
      continue;
    ++raw[s.n];

    auto sum = [&](int bits, int mask) {
      V q{};
      for (int i = 0; i < r.l; i++)
        if (bits >> i & 1)
          for (int t = 0; t < 5; t++)
            q[t] += (mask >> i & 1 ? -1 : 1) * a.a[i][t];
      for (int &x : q)
        x = mod(x);
      return q;
    };
    a.init(phi, 0, 2, 3);
    int full = (1 << r.l) - 1;
    int valid[256];
    iota(valid, valid + 256, 0);
    for (int i = 0; i < (1 << (r.l - 1)); i++) {
      a.p[i] = sum(full, i);
      a.nr[i] = dot(a.p[i], a.p[i]);
    }
    int start = r.omit ? r.omit : 1, stop = r.omit ? r.omit : full - 1;
    for (int mask = start; mask <= stop; mask++)
      if (__builtin_popcount(mask) >= 3) {
        int u = mask ^ full;
        a.width = 1 << (r.l - 1);
        int top = u ^ (u & -u);
        for (int i = top;; i = (i - 1) & top) {
          a.p[a.width] = sum(u, i);
          a.nr[a.width] = dot(a.p[a.width], a.p[a.width]);
          ++a.width;
          if (!i)
            break;
        }
        pt.setup(a.p, a.width, r.l);
        int type = pt.filter(phi, a.a);
        if (!type)
          continue;
        if (r.known)
          a.begin = 1 << (r.l - 1);
        auto trycase = [&](Lin sys) {
          return a.screen(sys, valid, a.width) != 0;
        };
        bool result = false;
        {
          int vary = mask ^ (mask & -mask);
          for (int i = vary;; i = (i - 1) & vary) {
            V w = sum(mask, i);
            Row row = dot(w, w);
            row[7] = mod(row[7] - 4);
            Lin t = s;
            if (t.push(row) && t.restrict7()) {
              tests[t.n]++;
              if (trycase(t)) {
                result = true;
                break;
              }
            }
            if (!i)
              break;
          }
        }
        if (result) {
          ++hits[s.n];
#pragma omp critical
          {
            cout << s.n << " " << r.l << " " << j << " " << mask << endl;
          }
        }
      }
  }
  for (int i = 0; i < 8; i++)
    cerr << i << " " << raw[i] << " " << tests[i] << " " << hits[i] << endl;
}
