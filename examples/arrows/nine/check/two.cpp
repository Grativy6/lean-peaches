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
bool operator==(const G &a, const G &b) {
  for (int i = 0; i < 3; i++)
    if (!(a[i] == b[i]))
      return false;
  return true;
}
bool emptyD(D a) { return !a[0] && !a[1] && !a[2]; }
D wedge(D a, D b) {
  return {a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
          a[0] * b[1] - a[1] * b[0]};
}
int val(D a, D b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; }
G axes[6];
struct Row {
  G x, g;
  int i;
};
struct Count {
  long long stat[9]{};
  void add(Count y) {
    for (int i = 0; i < 9; i++)
      stat[i] += y.stat[i];
  }
  void print() {
    for (auto k : stat)
      cerr << k << " ";
    cerr << endl;
  }
};
struct Series {
  int id;
  Mov A[9], B[256]{};
  bool fixed[256], firm[256];
  int i, j, k, d, sign;
  D h;
  vector<Row> opts[2][4];
  Row rows[4];
  Count ct{};
  set<array<z, 22>> keep;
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
      for (auto &t : B[i].u) {
        assert(t % 4 == 0);
        t /= 4;
      }
      fixed[i] = emptyD(B[i].u);
      firm[i] = fixed[i] && dot(B[i].x, B[i].x) == I;
    }
    return true;
  }
  bool visit(int step, int *order) {
    if (step == 4) {
      ++ct.stat[6];
      for (int x = 0; x < 4; x++)
        for (int y = 0; y < x; y++) {
          G w = cross(rows[x].g, rows[y].g);
          if (w == G{})
            continue;
          submit(rows[x], rows[y]);
          return true;
        }
      return false;
    }
    bool hit = false;
    for (auto &r : opts[sign][order[step]]) {
      bool ok = true;
      for (int m = 0; m < step; m++)
        if (rows[m].i == r.i || !(dot(r.x, rows[m].x) == dot(r.g, rows[m].g))) {
          ok = false;
          break;
        }
      if (!ok)
        continue;
      ++ct.stat[2 + step];
      rows[step] = r;
      if (visit(step + 1, order))
        hit = true;
    }
    return hit;
  }
  void submit(const Row &r, const Row &s) {
    G n = cross(r.g, s.g), m = cross(r.x, s.x);
    K det = dot(n, n);
    assert(!(det == zero) && det == dot(m, m));
    z den = (det * conj(det)).a;
    assert(den != 0);
    G x = cross(s.g, n), y = cross(n, r.g);
    for (int direction : {-1, 1}) {
      auto transform = [&](G v) {
        return conj(det) * (dot(v, x) * r.x + dot(v, y) * s.x +
                            dot(v, n) * (direction * m));
      };
      G t = transform(axes[0]), u = transform((sign ? 1 : -1) * axes[1]);
      z g = den;
      for (auto pt : {t, u})
        for (K a : pt)
          g = gcd(g, gcd(a.a, a.b));
      z f = den / g;
      for (int i = 0; i < 3; i++) {
        t[i] = {t[i].a / g, t[i].b / g};
        u[i] = {u[i].a / g, u[i].b / g};
      }
      assert(abs(f) <= 4096);
      G p = t - f * B[i].x, q = u - f * B[j].x;
      auto map = [&](Mov a) {
        return (4 * d * f) * a.x + wedge(a.u, B[j].u)[k] * p +
               wedge(B[i].u, a.u)[k] * q;
      };
      K len{};
      int nc = 0;
      for (int a = 0; a < 9; a++)
        if (!val(h, A[a].u)) {
          auto m = map(A[a]);
          K r = dot(m, m);
          if (nc == 0) {
            len = r;
            nc++;
          } else if (!(len == r)) {
            nc = 0;
            break;
          }
        }
      if (!nc)
        continue;
      // over one residue field, necessary rank <= 2 for the augmented system
      int matrix[4][4]{}, pivs = 0;
      static constexpr int P = 10009;
      static const int phi = []() {
        int i = 0;
        while ((i * i - i - 1) % P)
          i++;
        assert(i < P);
        return i;
      }();
      auto reduce = [](K v) {
        auto n = (v.a % P) + (v.b % P) * phi;
        return int((n % P + P) % P);
      };
      const int l = reduce(len);
      bool ok = true;
      for (int a = 0; a < 9 && ok; a++) {
        int y = val(h, A[a].u);
        if (!y)
          continue;
        int r[4]{};
        G m = map(A[a]);
        int mag = 0;
        for (int i = 0; i < 3; i++) {
          int v = reduce(m[i]);
          mag = (mag + v * v) % P;
          r[i] = (4 * y * d * v % P + P) % P;
        }
        r[3] = ((4 * d * d * l - y * y * l - 4 * d * d * mag) % P + P) % P;
        for (int j = 0; j < 4; j++)
          if (r[j]) {
            if (!matrix[j][j]) {
              if (++pivs > 2) {
                ok = false;
                break;
              }
              copy(r, r + 4, matrix[j]);
              break;
            }
            int aa = matrix[j][j], bb = r[j];
            for (int k = j; k < 4; k++)
              r[k] = ((aa * r[k] - bb * matrix[j][k]) % P + P) % P;
          }
      }
      if (!ok)
        continue;
      ++ct.stat[7];
      // Use the coordinates of the last three generators with one free
      // direction.
      array<z, 22> key{};
      key[0] = 4 * d * f;
      for (int a = 0; a < 3; a++) {
        Mov w{};
        w.u[a] = 1;
        G v = map(w);
        for (int l = 0; l < 3; l++) {
          key[1 + 6 * a + l] = v[l].a;
          key[1 + 6 * a + l + 3] = v[l].b;
        }
        key[19 + a] = 4 * f * h[a];
      }
      z vv = 0;
      for (z a : key)
        vv = gcd(vv, a);
      if (key[0] < 0)
        vv = -vv;
      for (z &a : key)
        a /= vv;
      keep.insert(key);
    }
  }
  void scan() {
    h = wedge(B[i].u, B[j].u);
    if (emptyD(h))
      return;
    int n = 0;
    for (int x = 0; x < 9; x++)
      n += val(h, A[x].u) == 0;
    if (n < 3)
      return;
    ++ct.stat[0];
    k = 0;
    while (!h[k])
      k++;
    d = h[k];
    for (auto &s : opts)
      for (auto &a : s)
        a.clear();
    for (int l = 0; l < 256; l++) {
      if (l == i || l == j)
        continue;
      D u = B[l].u;
      if (fixed[l]) {
        if (!firm[l])
          continue;
      } else if (l < i || val(h, u) || (l < j && !emptyD(wedge(B[i].u, u))))
        continue;
      int a = wedge(u, B[j].u)[k], b = wedge(B[i].u, u)[k];
      G w = d * B[l].x - a * B[i].x - b * B[j].x;
      K g = dot(w, w) - (a * a + b * b + d * d) * I;
      if (g.a != -g.b || g.b % 8)
        continue;
      for (int sg = 0; sg < 2; sg++) {
        int flip = sg ? 1 : -1;
        // axes[0] dot axes[1] = -F. D g_l minus a g_0 minus b flip g_1.
        for (int t = 2; t < 6; t++) {
          int p = dot(axes[t], axes[0]).b / 4;
          int q = dot(axes[t], axes[1]).b / 4;
          for (int e : {-1, 1}) {
            if (g.b / 8 != -a * b * flip - e * d * (a * p + b * q * flip))
              continue;
            G src = (e * d) * axes[t] - a * axes[0] - (b * flip) * axes[1];
            opts[sg][t - 2].push_back({w, src, l});
          }
        }
      }
    }
    for (sign = 0; sign < 2; sign++) {
      auto &s = opts[sign];
      if (s[0].empty() || s[1].empty() || s[2].empty() || s[3].empty())
        continue;
      ++ct.stat[1];
      int z[4] = {0, 1, 2, 3};
      sort(z, z + 4, [&](int a, int b) { return s[a].size() < s[b].size(); });
      visit(0, z);
    }
  }
  void run() {
    for (i = 0; i < 256; i++)
      if (!fixed[i])
        for (j = i + 1; j < 256; j++)
          if (!fixed[j])
            scan();
  }
};
int main() {
  for (int k = 0; k < 3; k++)
    for (int i = 0; i < 2; i++) {
      int s = 2 * k + i;
      axes[s][(k + 1) % 3] = K{-2, 2};
      axes[s][(k + 2) % 3] = K{i ? -2 : 2, 0};
      assert(dot(axes[s], axes[s]) == I);
    }
  vector<Series> jobs;
  while (true) {
    Series s{};
    if (!s.read())
      break;
    jobs.push_back(s);
  }
  Count c;
#pragma omp parallel for schedule(dynamic, 1)
  for (auto &s : jobs) {
    s.run();
#pragma omp critical
    {
      c.add(s.ct);
      c.stat[8] += s.keep.size();
      for (auto &v : s.keep) {
        cout << s.id;
        for (auto a : v)
          cout << " " << a;
        cout << "\n";
      }
      s.keep.clear();
    }
  }
  c.print();
}
