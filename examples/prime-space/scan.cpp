// A bounded, exact search for a nested family with zero or one spare prime.
// Example: c++ -std=c++20 -O3 scan.cpp -o scan && ./scan 2 30000
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <utility>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Mask = std::uint64_t;
using Family = std::vector<Mask>;
using std::popcount;
int first(Mask x) { return std::countr_zero(x); }
Mask bit(Mask x) { return x & -x; }
bool subset(Mask a, Mask b) { return (a & b) == a; }

std::vector<int> sieve(int end) {
    std::vector<int> primes;
    std::vector<bool> good(end+1, true);
    for (int p = 2; p <= end; ++p) if (good[p]) {
        primes.push_back(p);
        for (int j = p+p; j <= end; j += p) good[j] = false;
    }
    return primes;
}

// The same mask has two uses. A column lists the labels dividing its
// coefficient. A panel's surviving labels are the intersection of its columns.
struct Row { int m; Family columns; };

Row row(int n, const std::vector<int>& primes) {
    int r = *std::prev(std::upper_bound(primes.begin(), primes.end(), n));
    if (n >= 2*r) throw std::logic_error("Top prime outside the required window");
    std::vector<std::pair<int,int>> candidates;
    for (int p : primes) {
        if (p > r) break;
        if (p != r && n%p >= n-r) continue; // See pool_window in Window.lean
        int count = 1;
        for (int x = n; x; x /= p) count *= 1+x%p;
        candidates.emplace_back(count, p);
    }
    // Smaller sets of misses come first. Use Lucas digits, reflecting at n/2.
    std::sort(candidates.begin(), candidates.end());
    int half = n/2;
    std::vector<std::vector<int>> kept;
    std::vector<int> mark(half+1);
    for (auto [count, p] : candidates) {
        std::vector<int> misses{0};
        for (std::int64_t unit = 1, x = n; x; unit *= p, x /= p) {
            std::size_t old = misses.size();
            for (int d = 1; d <= x%p && d*unit <= half; ++d)
                for (std::size_t i = 0; i < old && misses[i]+d*unit <= half; ++i)
                    misses.push_back(int(misses[i]+d*unit));
        }
        if (int(misses.size()) != (count+1)/2) throw std::logic_error("Reflection mismatch");
        for (int i : misses) mark[i] = p;
        bool covered = std::any_of(kept.begin(), kept.end(), [&](const auto& earlier) {
            return std::all_of(earlier.begin(), earlier.end(), [&](int i){ return mark[i] == p; });
        });
        if (!covered) kept.push_back(std::move(misses));
    }
    int m = int(kept.size());
    if (m < 1 || m > 63) throw std::runtime_error("Roster outside mask range");
    Mask full = (Mask(1)<<m)-1;
    Family cols(half+1, full);
    for (int j=0; j<m; ++j) for (int i : kept[j]) cols[i] ^= Mask(1)<<j;
    cols[0] = full; // select no further column, not the endpoint coefficient
    std::sort(cols.begin(), cols.end());
    cols.erase(std::unique(cols.begin(), cols.end()), cols.end());
    return {m, std::move(cols)};
}

// Keep only inclusion-minimal sets. Compare with strictly smaller sizes.
Family minimal(Family input) {
    std::sort(input.begin(), input.end(), [](Mask a, Mask b){
        return popcount(a) == popcount(b) ? a < b : popcount(a) < popcount(b);
    });
    input.erase(std::unique(input.begin(), input.end()), input.end());
    Family out;
    std::size_t smaller = 0;
    int last = -1;
    for (Mask x : input) {
        if (last != popcount(x)) { last = popcount(x); smaller = out.size(); }
        if (std::none_of(out.begin(), out.begin()+smaller, [x](Mask s){ return subset(s,x); }))
            out.push_back(x);
    }
    return out;
}

// Every known nonempty panel must be hit. Branch on the narrowest unmet
// requirement, using disjoint unmet sets as a lower bound on further choices.
struct Transversals {
    const Family& needs;
    int price = 64;
    Family answers;
    void visit(Mask take, Mask ban) {
        int size = popcount(take), lower = size;
        if (size > price+1) return;
        Mask packed = 0, branch = 0;
        for (Mask options : needs) if (!(options & take)) {
            options &= ~ban;
            if (!options) return;
            if (!branch || popcount(options) < popcount(branch)) branch = options;
            if (!(options & packed)) {
                if (++lower > price+1) return;
                packed |= options;
            }
        }
        if (!branch) {
            price = std::min(price, size);
            answers.push_back(take);
            return;
        }
        for (; branch; branch -= bit(branch)) {
            visit(take | bit(branch), ban);
            ban |= bit(branch);
        }
    }
    Family solve() {
        visit(0,0);
        std::erase_if(answers, [&](Mask x){ return popcount(x) > price+1; });
        return minimal(std::move(answers));
    }
};

// To refute a roster, save one omitted prime p and eliminate every chosen
// prime. options[p][j] lists columns saving p and eliminating j.
struct Failures {
    Mask full;
    std::vector<std::vector<Family>> options;
    std::vector<Family> jointly;
    std::vector<std::unordered_map<Mask,int>> impossible;

    explicit Failures(const Row& r) : full((Mask(1)<<r.m)-1),
        options(r.m, std::vector<Family>(r.m)), jointly(r.m, Family(r.m)), impossible(r.m) {
        for (int p=0; p<r.m; ++p) {
            Family valid;
            for (Mask c : r.columns) if ((c>>p)&1) valid.push_back(c);
            for (Mask c : minimal(std::move(valid))) {
                for (Mask x=full^c; x; x-=bit(x)) {
                    options[p][first(x)].push_back(c);
                    jointly[p][first(x)] |= full^c;
                }
            }
        }
    }

    Mask witness(int p, Mask chosen, int k) {
        if (!chosen) return full;
        if (!k) return 0;
        int j = first(chosen), lower = 0;
        // Select labels that no single allowed column can eliminate together.
        for (Mask rest=chosen; rest;) {
            int i = first(rest);
            if (++lower > k) return 0;
            if (options[p][i].empty()) throw std::logic_error("Unreduced support");
            if (options[p][i].size() < options[p][j].size()) j = i;
            rest &= ~jointly[p][i];
        }
        auto it = impossible[p].find(chosen);
        if (it != impossible[p].end() && it->second >= k) return 0;
        // A failed subproblem rules out its supersets at that same depth.
        // A full local cache only disables this shortcut.
        Mask saved[48];
        int used = 0;
        for (Mask c : options[p][j]) {
            Mask left = chosen & c;
            if (!left) return c;
            if (k==1 || std::any_of(saved, saved+used, [left](Mask x){ return subset(x,left); })) continue;
            if (Mask answer = witness(p, left, k-1)) return answer & c;
            if (used < 48) saved[used++] = left;
        }
        impossible[p][chosen] = k;
        return 0;
    }
    Mask find(Mask chosen, int k) {
        Mask best = 0;
        for (Mask x=full^chosen; x; x-=bit(x)) {
            Mask got = witness(first(x), chosen, k);
            if (got && (!best || popcount(got) < popcount(best))) best = got;
            if (popcount(best)==1) break;
        }
        return best;
    }
};

Family extend(const Family& previous, const Family& next, int cap) {
    Family out;
    for (Mask a : previous) for (Mask b : next)
        if (popcount(a|b) <= cap) out.push_back(a|b);
    return minimal(std::move(out));
}

void test(int n, const Row& r) {
    Failures fail(r);
    Family exact{0}, spare{0}, needs{fail.full};
    std::vector<int> prices;
    for (int k=0; k<=r.m; ++k) {
        if (k==1) {
            needs = r.columns;
            std::erase(needs, Mask(0));
            needs = minimal(std::move(needs));
        }
        std::unordered_set<Mask> tried;
        int price;
        Family choices;
        for (;;) {
            Transversals t{needs,64,{}};
            choices = t.solve();
            price = t.price;
            if (choices.empty()) throw std::logic_error("No roster");
            Family fresh;
            for (Mask v : choices) {
                if (std::any_of(fresh.begin(), fresh.end(), [v](Mask c){ return !(c&v); })) continue;
                if (!tried.insert(v).second) continue;
                if (Mask bad = fail.find(v,k)) {
                    if (bad&v) throw std::logic_error("Invalid witness");
                    fresh.push_back(bad);
                }
            }
            if (fresh.empty()) break;
            needs.insert(needs.end(), fresh.begin(), fresh.end());
            needs = minimal(std::move(needs));
        }
        prices.push_back(price);
        exact = extend(exact, choices, price);
        spare = extend(spare, choices, price+1);
        if (spare.empty() || price == r.m) {
            std::cout << n << ' ' << (spare.empty() ? "2+" : exact.empty() ? "1" : "0")
                      << ' ' << r.m << ' ';
            for (int i=0; i<=k; ++i) std::cout << (i ? "," : "") << prices[i];
            std::cout << '\n';
            return;
        }
    }
    throw std::logic_error("Did not reach the full pool");
}

int main(int argc, char** argv) try {
    auto number = [](std::string s) {
        std::size_t len=0;
        int x=std::stoi(s,&len);
        if (len!=s.size() || x<2 || x>30000) throw std::invalid_argument("Expected 2..30000");
        return x;
    };
    if (argc<2 || argc>3) throw std::invalid_argument("Usage: scan FIRST [LAST]");
    int a=number(argv[1]), b=argc==3 ? number(argv[2]) : a;
    if (a>b) throw std::invalid_argument("Reversed range");
    const auto primes=sieve(b);
    for (int n=a; n<=b; ++n) {
        test(n,row(n,primes));
        if (n%100==0) std::cout.flush();
    }
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
