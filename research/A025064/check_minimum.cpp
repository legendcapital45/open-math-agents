// Minimum a+b for even m=ab+bc+ca, 0<a<b<c, through one million.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>

int main() {
    constexpr int limit = 1'000'000;
    std::vector<int> first(limit + 1), restricted(limit + 1);
    std::vector<bool> prime(limit + 2, true);
    prime[0] = prime[1] = false;
    for (int q=2; q*q<=limit+1; ++q)
        if (prime[q])
            for (int j=q*q; j<=limit+1; j+=q) prime[j]=false;
    // b>t/2 and c>b imply m>3t²/4. Visit t in increasing order.
    for (int t=3; 3*t*t<4*limit; ++t) {
        bool odd_prime_square=false;
        for (int q=3; q*q<=t; q+=2)
            if (q*q==t && prime[q]) odd_prime_square=true;
        for (int a=1; 2*a<t; ++a) {
            int b=t-a;
            for (int m=a*b+t*(b+1); m<=limit; m+=t) {
                if (m%2) continue;
                if (!first[m]) first[m]=t;
                if (!restricted[m] && (t==8 || t==16 || prime[t] || odd_prime_square))
                    restricted[m]=t;
            }
        }
    }
    if (first!=restricted) return 1;
    int count=0, max_t=0, first_max=0;
    std::array<int,3> eligible{}, captured{}, residual2{}, residual8{};
    for (int m=2; m<=limit; m+=2) {
        if (first[m]) ++count;
        if (first[m]>max_t) {max_t=first[m]; first_max=m;}
        if (m<=1848) continue;
        int e=0;
        if (prime[m+1]) e=1;
        else {
            int low=1, high=1001;
            while (high-low>1) {
                int mid=(low+high)/2;
                if (mid*mid<=m+1) low=mid; else high=mid;
            }
            if (low*low==m+1 && prime[low]) e=2;
        }
        if (!e) continue;
        ++eligible[e];
        if (first[m] && first[m]<=43) ++captured[e];
        else if (m%4==2) ++residual2[e];
        else if (m%16==8) ++residual8[e];
        else return 2;
    }
    std::cout<<"represented "<<count<<", max minimum "<<max_t<<" at "<<first_max<<"\n";
    for (int e : {1,2})
        std::cout<<e<<" "<<eligible[e]<<" "<<captured[e]<<" "<<residual2[e]<<" "<<residual8[e]<<"\n";
}
