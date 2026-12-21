#include <bits/stdc++.h>
using namespace std;
using V = array<int, 7>;
const int MAX = 328;
using Set = bitset<MAX>;
using Triple = array<int, 3>;
using Quad = array<int, 4>;
struct Case {
  vector<vector<int>> group;
  vector<int> active;
  int n, id;
  V m[9], v[MAX];
  long long key[MAX];
  int deg[MAX];
  vector<Quad> quads;
  vector<Triple> list[MAX];
  bool read(istream &f) {
    if (!(f >> id >> n))
      return false;
    assert(n < MAX / 2);
    for (auto &a : m)
      for (auto &x : a)
        f >> x;
    for (int i = 0; i < n; i++)
      for (int j = 0; j < 7; j++) {
        f >> v[2 * i][j];
        v[2 * i + 1][j] = -v[2 * i][j];
      }
    int t;
    f >> t;
    vector<vector<int>> gen(t, vector<int>(2 * n));
    for (auto &r : gen)
      for (int i = 0; i < 2 * n; i += 2) {
        f >> r[i];
        r[i + 1] = r[i] ^ 1;
      }
    assert(f);
    vector<int> ident(2 * n);
    iota(ident.begin(), ident.end(), 0);
    group.push_back(ident);
    set<vector<int>> checked{ident};
    for (int a = 0; a < group.size(); a++)
      for (auto &b : gen) {
        vector<int> q(2 * n);
        for (int i = 0; i < 2 * n; i++)
          q[i] = b[group[a][i]];
        if (checked.insert(q).second)
          group.push_back(q);
      }
    return true;
  }
  void cards() {
    unordered_map<long long, int> ids;
    for (int i = 0; i < 2 * n; i++) {
      key[i] = 0;
      for (int x : v[i])
        key[i] = key[i] * 256 + x;
      ids[key[i]] = i;
    }
    assert(int(ids.size()) == 2 * n);
    for (int a = 0; a < 2 * n; a += 2)
      for (int b = a + 2; b < 2 * n; b++)
        for (int c = (b | 1) + 1; c < 2 * n; c++) {
          auto i = ids.find(-key[a] - key[b] - key[c]);
          if (i != ids.end() && i->second >= (c | 1) + 1) {
            quads.push_back({a, b, c, i->second});
          }
        }

    vector<vector<int>> orbits;
    vector<bool> used(n);
    for (int i = 0; i < n; i++)
      if (!used[i]) {
        vector<int> u;
        for (auto &m : group) {
          int k = m[i * 2] / 2;
          if (!used[k]) {
            used[k] = true;
            u.push_back(k);
          }
        }
        orbits.push_back(u);
      }
    fill(deg, deg + n, -1);
    for (int t = 0; t < orbits.size(); t++) {
      int weight[MAX]{};
      for (auto &q : quads) {
        if (any_of(q.begin(), q.end(), [&](int a) { return deg[a / 2] != -1; }))
          continue;
        for (int a : q)
          weight[a / 2]++;
      }
      int winner = t;
      for (int j = t + 1; j < orbits.size(); j++) {
        int x = orbits[j][0], y = orbits[winner][0];
        if (1LL * weight[x] * weight[x] * orbits[j].size() <
            1LL * weight[y] * weight[y] * orbits[winner].size())
          winner = j;
      }
      swap(orbits[winner], orbits[t]);
      int chosen = orbits[t][0];
      active.push_back(chosen);
      for (int j : orbits[t])
        deg[j] = t;
      auto &L = list[chosen];
      for (auto &q : quads) {
        if (any_of(q.begin(), q.end(),
                   [&](int a) { return deg[a / 2] != -1 && deg[a / 2] < t; }))
          continue;
        int sign = -1, r = 0;
        Triple y;
        for (int x : q)
          if (x / 2 == chosen)
            sign = x & 1;
          else if (r < 3)
            y[r++] = x;
        if (sign == -1)
          continue;
        for (int &v : y)
          v ^= sign;
        sort(y.begin(), y.end());
        L.push_back(y);
      }
      sort(L.begin(), L.end());
    }
  }
  template <class Fn> long long candidates(Fn fn) {
    long long count = 0;
    for (int sel : active) {
      int a = sel * 2;
      auto &L = list[sel];
      int n0 = L.size();
      if (n0 < 2)
        continue;
      vector<int> low(n0);
      iota(low.begin(), low.end(), 0);
      vector<vector<int>> images;
      auto key = [](Triple a) { return (a[0] * MAX + a[1]) * MAX + a[2]; };
      unordered_map<int, int> index;
      for (int j = 0; j < n0; j++)
        index.emplace(key(L[j]), j);
      for (const auto &m : group)
        if (m[a] / 2 == sel) {
          int s = m[a] & 1;
          vector<int> p;
          for (int j = 0; j < n0; j++) {
            auto r = L[j];
            for (int &t : r)
              t = m[t] ^ s;
            sort(r.begin(), r.end());
            int l = index.at(key(r));
            low[j] = min(low[j], l);
            p.push_back(l);
          }
          images.push_back(move(p));
        }
      Set avail;
      for (int k = 0; k < n; k++)
        if (k != sel && deg[k] >= deg[sel])
          avail.set(2 * k), avail.set(2 * k + 1);
      for (int j = 0; j < n0; j++)
        if (low[j] == j) {
          vector<const int *> groupJ;
          for (auto &m : images)
            if (m[j] == j)
              groupJ.push_back(m.data());
          for (int k = j + 1; k < n0; k++)
            if (low[k] >= j) {
              bool ok = true;
              for (int x : L[j])
                for (int y : L[k])
                  if (x / 2 == y / 2)
                    ok = false;
              if (!ok)
                continue;
              for (auto &m : groupJ)
                if (m[k] < k) {
                  ok = false;
                  break;
                }
              if (!ok)
                continue;
              ++count;
              fn(a, L[j], L[k], avail);
            }
        }
    }
    return count;
  }
};
constexpr int Prime = 80021;
int inv[Prime], phi;
int mod(long long x) {
  int v = x % Prime;
  return v < 0 ? v + Prime : v;
}
using Pt = array<int, 3>;
int norm(Pt x) {
  return mod(1ll * x[0] * x[0] + 1ll * x[1] * x[1] + 1ll * x[2] * x[2]);
}
int dot(Pt x, Pt y) {
  return mod(1ll * x[0] * y[0] + 1ll * x[1] * y[1] + 1ll * x[2] * y[2]);
}
struct Check {
  Case &cs;
  int n;
  Set allowed[MAX][MAX];
  V bas[5];
  int piv[5], miss[2], raw;
  V fixed[9], entry[MAX];
  Pt target[6];
  Pt m[9];
  int coeff[9];
  unsigned long long paircnt = 0, tries = 0, real = 0, active = 0, heights = 0,
                     systems = 0, pass = 0;
  Check(Case &c) : cs(c), n(c.n) {
    unordered_map<long long, Set> lut;
    for (int x = 0; x < 2 * n; x++)
      for (int y = 0; y < 2 * n; y++)
        lut[c.key[y] - c.key[x]].set(x);
    for (int x = 0; x < 2 * n; x++)
      for (int y = 0; y < 2 * n; y++)
        allowed[x][y] = lut.at(c.key[x] - c.key[y]);
    target[0] = {1, 1, 1};
    target[1] = {-1, -1, 1};
    target[2] = {-1, 1, -1};
    target[3] = {0, phi - 1, -phi};
    target[4] = {-phi, 0, phi - 1};
    target[5] = {0, 1 - phi, -phi};
    raw = 0;
    for (auto &v : c.m)
      for (int i = 0; i < 7; i++)
        if (v[i]) {
          bool ok = true;
          for (int j = 0; j < 7; j++)
            if (i != j && v[j])
              ok = false;
          if (ok)
            raw = abs(v[i]);
        }
    assert(raw);
    for (int i = 0; i < 7; i++) {
      bool ok = false;
      for (auto &v : c.m)
        if (abs(v[i]) == raw) {
          bool good = true;
          for (int j = 0; j < 7; j++)
            if (i != j && v[j])
              good = false;
          if (good)
            ok = true;
        }
      assert(ok);
    }
  }
  V elem[5];
  int fpos[2];
  bool project(int *w) {
    int used = 0;
    for (int i = 0; i < 5; i++) {
      V &v = bas[i];
      v = cs.v[w[i]];
      for (int &x : v)
        x = mod(x);
      V &e = elem[i];
      e = {};
      e[i] = 1;
      for (int h = 0; h < i; h++) {
        int a = v[piv[h]];
        if (!a)
          continue;
        for (int t = 0; t < 7; t++)
          v[t] = mod(v[t] - 1ll * a * bas[h][t]);
        for (int t = 0; t <= h; t++)
          e[t] = mod(e[t] - 1ll * a * elem[h][t]);
      }
      int k = 0;
      while (k < 7 && !v[k])
        k++;
      if (k == 7)
        return false;
      int f = inv[v[k]];
      piv[i] = k;
      used |= 1 << k;
      for (int t = 0; t < 7; t++)
        v[t] = mod(1ll * f * v[t]);
      for (int t = 0; t <= i; t++)
        e[t] = mod(1ll * f * e[t]);
    }
    int r = 0;
    for (int i = 0; i < 7; i++)
      if (!(used >> i & 1))
        miss[r++] = i;
    for (int i = 0; i < 9; i++)
      for (int l = 0; l < 2; l++) {
        const auto &v = cs.m[i];
        if (abs(v[miss[l]]) == raw && count(v.begin(), v.end(), 0) == 6)
          fpos[l] = i;
      }
    return true;
  }
  V represent(V v) {
    V q{};
    for (int &t : v)
      t = mod(t);
    for (int k = 0; k < 5; k++) {
      int s = v[piv[k]];
      if (!s)
        continue;
      for (int j = k + 1; j < 5; j++)
        v[piv[j]] = mod(v[piv[j]] - 1ll * s * bas[k][piv[j]]);
      for (int j : miss)
        v[j] = mod(v[j] - 1ll * s * bas[k][j]);
      for (int j = 0; j <= k; j++)
        q[j] = mod(q[j] + 1ll * s * elem[k][j]);
    }
    q[5] = v[miss[0]];
    q[6] = v[miss[1]];
    return q;
  }
  Pt combo(const V &q, Pt *out) {
    Pt m;
    for (int j = 0; j < 3; j++) {
      long long x = 0;
      for (int i = 0; i < 5; i++)
        x += 1ll * q[i] * out[i][j];
      m[j] = mod(x);
    }
    return m;
  }
  struct Plane {
    int rows[4][4]{};
    int rank = 0;
    bool add(int *r) {
      for (int i = 0; i < 4; i++)
        if (r[i]) {
          if (rows[i][i]) {
            int x = r[i];
            for (int j = i; j < 4; j++)
              r[j] = mod(r[j] - 1ll * rows[i][j] * x);
          } else {
            if (++rank > 2)
              return false;
            int y = inv[r[i]];
            for (int j = i; j < 4; j++)
              rows[i][j] = mod(1ll * y * r[j]);
            break;
          }
        }
      return true;
    }
  };
  struct Slot {
    int idx, l, dir, t, num;
    int order[9];
  };
  bool possible(int idx, Slot &s) {
    auto x = entry[idx] = represent(cs.v[idx]);
    if (!x[5] && !x[6])
      return false;
    ++real;
    int h = x[5] ? 5 : 6, g = 11 - h;
    s.l = h;
    s.t = inv[x[h]];
    s.dir = mod(1ll * s.t * x[g]);
    s.idx = idx;
    int na = 0, nb = 9;
    for (int i = 0; i < 9; i++) {
      if (mod(fixed[i][g] - 1ll * s.dir * fixed[i][h]))
        s.order[--nb] = i;
      else
        s.order[na++] = i;
    }
    s.num = na;
    return na >= 2;
  }
  bool runx(Slot &s, Pt *out, Pt *base) {
    auto &q = entry[s.idx];
    int h = s.l, g = 11 - h;
    auto w = combo(q, out);
    for (int j = 0; j < 3; j++)
      w[j] = mod(1LL * (target[5][j] - w[j]) * s.t);
    int size = 0, t2 = 0;
    Plane plane{};
    for (int ri = 0; ri < 9; ri++) {
      int i = s.order[ri];
      int z = fixed[i][h];
      for (int j = 0; j < 3; j++)
        m[i][j] = mod(base[i][j] + 1LL * z * w[j]);
      int rr = norm(m[i]);
      if (ri < s.num) {
        coeff[i] = 0;
        if (!ri) {
          size = rr;
          t2 = mod(1LL * size * inv[raw * raw]);
        } else if (rr != size)
          return false;
        if (ri == s.num - 1)
          heights++;
      } else {
        int c = coeff[i] = mod(fixed[i][g] - 1ll * z * s.dir);
        int row[4];
        for (int j = 0; j < 3; j++)
          row[j] = mod(2LL * c * m[i][j]);
        row[3] = mod(rr + 1LL * mod(1LL * c * c) * t2 - size);
        if (!plane.add(row))
          return false;
      }
    }
    ++systems;
    int ico = 0, cube = 0;
    for (int t = 0; t < n * 2; t += 2) {
      auto z = represent(cs.v[t]);
      if (mod(z[g] - 1ll * s.dir * z[h]))
        continue;
      Pt r = combo(z, out);
      for (int j = 0; j < 3; j++)
        r[j] = mod(r[j] + 1ll * z[h] * w[j]);
      int val = norm(r);
      if (val == mod(3 - phi))
        ico++;
      if (val == mod(6 - 3 * phi))
        cube++;
    }
    return ico >= 6 && cube >= 4;
  }
  void test(int a, Triple one, Triple two, Set screen) {
    int arr[] = {a, one[0], one[1], two[0], two[1]};
    if (!project(arr))
      return;
    ++paircnt;
    for (int i : one)
      screen.reset(i), screen.reset(i ^ 1);
    for (int i : two)
      screen.reset(i), screen.reset(i ^ 1);
    for (int l = 0; l < 9; l++)
      fixed[l] = represent(cs.m[l]);
    Set done{}, open{};
    Slot slots[MAX];
    for (int parity = 0; parity < 2; parity++) {
      int b = one[parity], c = one[1 - parity];
      Pt out[5];
      out[0] = target[0];
      out[1] = target[1 + parity];
      out[2] = target[2 - parity];
      for (int jj = 0; jj < 3; jj++)
        for (int kk = 0; kk < 3; kk++)
          if (jj != kk) {
            int f = two[jj], g = two[kk];
            Set options = allowed[b][g] & allowed[f][c] & screen;
            Set news = options & ~done;
            for (int l = news._Find_first(); l < 2 * n;
                 l = news._Find_next(l)) {
              ++tries;
              if (possible(l, slots[l]))
                open.set(l);
            }
            done |= options;
            options &= open;
            if (options.none())
              continue;
            for (int h = 0; h < 2; h++)
              for (int j = 0; j < 3; j++) {
                out[3 + h][j] =
                    h == jj   ? target[4][j]
                    : h == kk ? -target[0][j] - target[3][j] - target[4][j]
                              : target[3][j];
              }
            Pt base[9];
            for (int i = 0; i < 9; i++)
              base[i] = combo(fixed[i], out);
            for (int l = options._Find_first(); l < 2 * n;
                 l = options._Find_next(l)) {
              ++active;
              if (runx(slots[l], out, base)) {
                ++pass;
#pragma omp critical
                {
                  cout << cs.id << " " << a << " " << b << " " << c << " "
                       << two[3 - jj - kk] << " " << f << " " << l << endl;
                }
              }
            }
          }
    }
  }
};
int main() {
  inv[1] = 1;
  for (int i = 2; i < Prime; i++)
    inv[i] = Prime - mod(1ll * (Prime / i) * inv[Prime % i]);
  for (int i = 1; i < Prime; i++)
    assert(mod(1ll * i * inv[i]) == 1);
  for (phi = 1; phi < Prime && mod(1ll * phi * phi - phi - 1); phi++)
    ;
  assert(phi < Prime);
  vector<Case> inputs;
  while (true) {
    Case c{};
    if (!c.read(cin))
      break;
    inputs.push_back(move(c));
  }
  unsigned long long counters[8]{};
#pragma omp parallel for schedule(dynamic) reduction(+ : counters)
  for (auto &c : inputs) {
    c.cards();
    auto s = make_unique<Check>(c);
    auto n = c.candidates(
        [&](int x, Triple r, Triple u, const Set &v) { s->test(x, r, u, v); });
    counters[0] += n;
    counters[1] += s->paircnt;
    counters[2] += s->tries;
    counters[3] += s->real;
    counters[4] += s->active;
    counters[5] += s->heights;
    counters[6] += s->systems;
    counters[7] += s->pass;
  }
  for (auto v : counters)
    cerr << v << " ";
  cerr << endl;
}
