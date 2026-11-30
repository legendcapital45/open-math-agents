// Reproduce with c++ -std=c++17 -O3 sieve.cpp -o sieve && ./sieve
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Integer = std::int64_t;
struct Totals {
    Integer checked = 0;
    Integer smallModulus = 0;
    int largestNeeded = 0;
    Integer firstAtLargest = 0;
};
int main() {
    constexpr int primeLimit = 100000000;
    constexpr int squarePrimeLimit = 1000000;
    constexpr int modulusLimit = 512;
    std::vector<bool> composite(primeLimit + 1);
    for (int p = 2; p <= primeLimit / p; ++p)
        if (!composite[p])
            for (int k = p*p; k <= primeLimit; k += p) composite[k] = true;
    std::vector<std::vector<int>> roots(modulusLimit + 1);
    for (int t = 3; t <= modulusLimit; ++t) {
        roots[t].resize(t, 0);
        for (int a = 1; 2*a < t; ++a) {
            int residue = (t - a*a % t) % t;
            roots[t][residue] = a; // Largest admissible root gives weakest size condition.
        }
    }
    auto check = [&](Integer m, Totals &count) {
        ++count.checked;
        for (int t = 3; t <= modulusLimit; ++t) {
            int a = roots[t][m % t];
            if (!a || m <= t*t - a*a) continue;
            int b = t - a;
            Integer c = (m + a*a)/t - a;
            if (!(0 < a && a < b && b < c && a*b + b*c + c*a == m)) std::abort();
            count.smallModulus += t <= 43;
            if (t > count.largestNeeded) {
                count.largestNeeded = t;
                count.firstAtLargest = m;
            }
            return;
        }
        std::cerr << "No witness for " << m << '\n';
        std::exit(1);
    };
    Totals prime, square;
    for (int p = 2; p <= primeLimit; ++p) if (!composite[p]) {
        if (p - 1 > 1848) check(p - 1, prime);
        if (p <= squarePrimeLimit && Integer(p)*p - 1 > 1848)
            check(Integer(p)*p - 1, square);
    }
    for (auto s : {prime, square})
        std::cout << s.checked << ' ' << s.smallModulus << ' ' << s.largestNeeded
                  << ' ' << s.firstAtLargest << '\n';
}
