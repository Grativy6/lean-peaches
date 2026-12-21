#include <bits/stdc++.h>
using namespace std;
int main() {
  int id;
  while (cin >> id) {
    int S[9][9];
    for (auto &v : S)
      for (int &x : v)
        cin >> x;
    int n;
    cin >> n;
    vector<array<int, 10>> maps(n);
    for (auto &v : maps)
      for (int &x : v)
        cin >> x;
    long long c = 0, b = 0;
    long long amt[10]{};
    for (int k = 0; k < 1953125; k++) {
      int h[9], z = k, t = 0, d = 0;
      for (int i = 8; i >= 0; i--) {
        h[i] = z % 5 - 2;
        z /= 5;
        t += (abs(h[i]) == 2);
        d = gcd(d, h[i]);
      }
      if (!d)
        continue;
      bool good = true;
      for (auto &m : maps) {

        for (int i = 0; i < 9; i++) {
          int a = h[m[i]] * (m[9] >> i & 1 ? -1 : 1);
          if (a < h[i]) {
            good = false;
            break;
          }
          if (a > h[i])
            break;
        }
        if (!good)
          break;
        for (int i = 0; i < 9; i++) {
          int a = -h[m[i]] * (m[9] >> i & 1 ? -1 : 1);
          if (a < h[i]) {
            good = false;
            break;
          }
          if (a > h[i])
            break;
        }
        if (!good)
          break;
      }
      if (!good)
        continue;
      c++;
      int E[9]{};
      for (int i = 0; i < 9; i++)
        for (int j = 0; j < 9; j++)
          E[j] += h[i] * S[i][j];
      int g = abs(E[6]) + abs(E[7]) + abs(E[8]);
      if (!g)
        continue;
      int a = -2 * g * g, b0 = -g * g;
      for (int i = 0; i < 3; i++) {
        int v = E[i], w = E[i + 3];
        a += 4 * (v * v + w * w);
        b0 += 4 * (2 * v * w + w * w);
      }
      int d0 = 2 * a + b0;
      if ((d0 > 0 && b0 >= 0) || (d0 >= 0 && b0 > 0) ||
          (d0 < 0 && b0 > 0 && d0 * d0 < 5 * b0 * b0) ||
          (d0 > 0 && b0 < 0 && d0 * d0 > 5 * b0 * b0))
        continue;
      b++;
      amt[t]++;
      cout << id;
      for (int x : h)
        cout << " " << x;
      cout << "\n";
    }
    cerr << id << " " << c << " =>" << b << " :";
    for (auto x : amt)
      cerr << " " << x;
    cerr << endl;
  }
}
