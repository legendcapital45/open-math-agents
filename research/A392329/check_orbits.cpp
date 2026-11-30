// Exact first hitting times for OEIS A392329. Build with g++ -O3 -std=c++17.
// Usage: ./a.out [max_start up to 100000000] [optional first-10000 output path]
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using U = std::uint64_t;
using Small = std::uint32_t;

struct Factorizer {
    static constexpr Small limit = 100000000;
    std::vector<bool> composite = std::vector<bool>(limit / 2 + 1);
    std::vector<Small> trial{2};
    Factorizer() {
        for (U p = 3; p*p <= limit; p += 2)
            if (!composite[p/2])
                for (U m = p*p; m <= limit; m += 2*p) composite[m/2] = true;
        for (Small p = 3; p <= 1000000; p += 2)
            if (!composite[p/2]) trial.push_back(p);
    }
    bool primeInTable(U m) const {
        return m == 2 || (m >= 3 && m <= limit && m%2 && !composite[m/2]);
    }
    U greatest(U m) const {
        U largest = 1;
        if (primeInTable(m)) return m;
        for (U p : trial) {
            if (p > m/p) return std::max(largest,m);
            if (m%p) continue;
            largest = p;
            do { m /= p; } while (m%p == 0);
            if (primeInTable(m)) return std::max(largest,m);
        }
        // Complete trial division for any residual larger than 10^12.
        for (U d = trial.back()+2; d <= m/d; d += 2)
            while (m%d == 0) { largest=d; m/=d; }
        return std::max(largest,m);
    }
};

// Compute the largest factor of each 6*x+1 in the block. Each sieving
// prime p>3 divides just one residue class of x mod p.
std::vector<Small> transitions(Small N, const Factorizer& factors) {
    std::vector<Small> next(N+1);
    constexpr Small block = 262144;
    std::vector<Small> rest(block);
    for (Small lo=1; lo<=N; lo+=block) {
        Small hi=std::min(N,lo+block-1);
        for (Small x=lo; x<=hi; ++x) rest[x-lo]=6*x+1;
        for (U p:factors.trial) {
            if (p<5) continue;
            if (p*p>6ULL*hi+1) break;
            U residue=((p%6)*p-1)/6;
            for (U x=lo+(residue+p-lo%p)%p; x<=hi; x+=p) {
                U i=x-lo;
                do { rest[i]/=p; } while (rest[i]%p==0);
                next[x]=p;
            }
        }
        for (Small x=lo; x<=hi; ++x) next[x]=std::max(next[x],rest[x-lo]);
    }
    return next;
}

int main(int argc, char** argv) {
    U requested=argc>1 ? std::stoull(argv[1]) : 100000000;
    if (requested<47 || requested>100000000) return 2;
    Small N=requested;
    Factorizer factors;
    auto next=transitions(N,factors);
    // 2+2*time encodes a hit at 13; 3+2*time encodes a hit at 47.
    std::vector<std::uint16_t> known(N+1);
    std::unordered_map<U,Small> outside;
    known[13]=2; known[47]=3;
    U maxSeen=0, maxSteps=0, firstLongest=0, at13=0, at47=0;
    std::vector<U> path;
    std::ofstream table;
    if(argc>2) table.open(argv[2]);
    for (Small start=1; start<=N; ++start) {
        path.clear();
        U x=start;
        Small value;
        while (true) {
            maxSeen=std::max(maxSeen,x);
            if (x<=N) value=known[x];
            else {
                auto it=outside.find(x);
                value=(it==outside.end()?0:it->second);
            }
            if (value) break;
            if (std::find(path.begin(),path.end(),x)!=path.end())
                throw std::runtime_error("additional cycle at "+std::to_string(x));
            path.push_back(x);
            if(x>(std::numeric_limits<U>::max()-1)/6) throw std::overflow_error("6*x+1");
            x=(x<=N ? next[x] : factors.greatest(6*x+1));
        }
        for(auto it=path.rbegin();it!=path.rend();++it) {
            value+=2;
            if(value>65535) throw std::overflow_error("hitting time");
            if(*it<=N) known[*it]=value;
            else outside[*it]=value;
        }
        auto time=known[start]/2-1;
        if(known[start]%2) ++at47; else ++at13;
        if(U(time)>maxSteps) { maxSteps=time; firstLongest=start; }
        if(argc>2 && start<=10000) table<<start<<" "<<time<<"\n";
    }
    std::cout<<"starts="<<N<<" hit13="<<at13<<" hit47="<<at47
             <<" max_steps="<<maxSteps<<" first_longest_start="<<firstLongest
             <<" max_state="<<maxSeen<<" distinct_outside="<<outside.size()<<"\n";
}
