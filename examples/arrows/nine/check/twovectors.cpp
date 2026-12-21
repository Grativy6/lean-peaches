#include "lift.hpp"
int main(int argc, char **argv) {
  P = atoi(argv[1]);
  assert(P > 10 && P < 11000);
  assert(argc == 3);
  bool reduced = atoi(argv[2]) == 1;
  int phi = 0;
  while (phi < P && mod(phi * phi - phi - 1))
    phi++;
  assert(phi < P);
  inv[1] = 1;
  for (int i = 2; i < P; i++)
    inv[i] = P - P / i * inv[P % i] % P;
  vector<array<int, 74>> tab;
  array<int, 74> data;
  while (cin >> data[0]) {
    for (int i = 1; i < 74; i++)
      cin >> data[i];
    assert(cin);
    tab.push_back(data);
  }
  int raw[8]{}, hits[8]{};
#pragma omp parallel for schedule(dynamic, 5) reduction(+ : raw, hits)
  for (int row = 0; row < int(tab.size()); row++) {
    auto &rec = tab[row];
    int d = rec[1];
    Analyze a;
    Lin s{};
    bool ok = true;
    for (int j = 0; j < 9; j++) {
      int *p = rec.data() + 2 + j * 8;
      for (int t = 0; t < 3; t++)
        a.a[j][t] = mod(mod(p[t] + p[t + 3] * phi) * inv[d * 2]);
      for (int t = 0; t < 2; t++)
        a.a[j][t + 3] = mod(p[t + 6] * inv[d * 2]);
      if (reduced && (j == 0 || j == 8))
        continue;
      Row r = dot(a.a[j], a.a[j]);
      r[7] = mod(r[7] - 1);
      if (!s.push(r) || !s.restrict7()) {
        ok = false;
        break;
      }
    }
    if (!ok)
      continue;
    ++raw[s.n];
    a.init(phi, reduced ? 128 : 256, reduced ? 2 : 1);
    int valid[256];
    iota(valid, valid + 256, 0);
    if (a.screen(s, valid, a.width)) {
      ++hits[s.n];
#pragma omp critical
      {
        cout << row << " " << rec[0] << " " << s.n << endl;
      }
    }
  }
  for (int i = 0; i < 8; i++)
    cerr << i << " " << raw[i] << " " << hits[i] << endl;
}
