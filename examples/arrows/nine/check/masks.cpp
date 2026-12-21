// Use all choices of three independent masks. A one in a sign label
// serves one end of the corresponding axis. A three serves only that axis.
#include <bits/stdc++.h>
using namespace std;
using V = array<int, 6>;
struct Lab {
  V v, x;
  int mark;
};
int diagram[4][4], den, base[6][6];
using K = pair<int, int>;
K mag(V g) {
  int a = 0, b = 0;
  for (int i = 0; i < 3; i++) {
    int x = g[i], z = g[i + 3];
    a += x * x + z * z;
    b += 2 * x * z + z * z;
  }
  return {a, b};
}
int covers(V a) {
  int ones = 0, extra = 0;
  for (int i = 0; i < 6; i++) {
    int b = abs(a[i]);
    if (b != 1 && b != 3)
      return 0;
    int q = 1 << (2 * i + (a[i] > 0));
    if (b == 3) {
      if (extra)
        return 0;
      extra = q;
    } else
      ones |= q;
  }
  return extra ? extra : ones;
}
Lab label(V v) {
  V z{};
  for (int i = 0; i < 6; i++)
    for (int j = 0; j < 6; j++)
      z[j] += base[i][j] * v[i];
  return {v, z, covers(v)};
}
vector<Lab> all, seed;
int main() {
  for (auto &a : base)
    for (int &x : a)
      cin >> x;
  for (int h = 0; h < 4; h++) {
    V v;
    for (int &x : v)
      cin >> x;
    seed.push_back(label(v));
  }
  for (int u = 0; u <= 6; u++)
    for (int i = 0; i < 64; i++) {
      V v{};
      for (int j = 0; j < 6; j++)
        v[j] = (i >> j & 1 ? 1 : -1) * (u == j + 1 ? 3 : 1);
      all.push_back(label(v));
    }
  long long n = 0, q = 0, l = 0;
  int num;
  cin >> num;
  for (int t = 0; t < num; t++) {
    cin >> den;
    for (auto &a : diagram)
      for (int &x : a)
        cin >> x;
    assert(cin);
    for (auto f : seed)
      for (int i = 0; i < 64; i++)
        for (auto s : all) {
          Lab g = all[i];
          int done = f.mark | g.mark | s.mark;
          if ((f.mark | g.mark) == 4095 || (s.mark | g.mark) == 4095 ||
              (s.mark | f.mark) == 4095)
            continue;
          if (s.mark && __builtin_popcount(s.mark) == 1 &&
              __builtin_popcount(done) < 7)
            continue;
          n++;
          int y[4]{};
          V cols[4]{}, origin[4]{};
          bool ok = true;
          for (int a = 0; a < 4; a++) {
            auto *r = diagram[a];
            y[a] = 2 * r[3];
            for (int k = 0; k < 6; k++) {
              cols[a][k] = r[0] * f.v[k] + r[1] * g.v[k] + r[2] * s.v[k];
              origin[a][k] = r[0] * f.x[k] + r[1] * g.x[k] + r[2] * s.x[k];
            }
            if (!y[a] &&
                mag(origin[a]) != make_pair(12 * den * den, -4 * den * den)) {
              ok = false;
              break;
            }
          }
          if (!ok)
            continue;
          q++;
          int cover = 0;
          for (int mask = 0; mask < 16; mask++) {
            int free = 0;
            for (int a = 0; a < 4; a++)
              if (mask >> a & 1)
                free += y[a];
            if (free)
              continue;
            V z{};
            for (int a = 0; a < 4; a++)
              if (mask >> a & 1)
                for (int k = 0; k < 6; k++)
                  z[k] += cols[a][k];
            bool exact = true;
            for (auto &x : z) {
              if (x % den) {
                exact = false;
                break;
              }
              x /= den;
            }
            if (!exact)
              continue;
            cover |= covers(z);
          }
          if (cover != 4095)
            continue;
          ++l;
          cout << den;
          for (int a = 0; a < 4; a++) {
            for (int v : origin[a])
              cout << " " << v;
            cout << " " << y[a];
          }
          cout << "\n";
        }
  }
  cerr << n << " tested, " << q << " inactive, " << l << " cover\n";
}
