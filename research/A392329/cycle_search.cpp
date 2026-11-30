// OEIS A392329: exclusion of cycles with minimum > 10^8 and length <= 16.
// Build: g++ -O3 -std=c++17 -Wall -Wextra cycle_search.cpp -o cycle_search
// Run: ./cycle_search
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;
constexpr U B = 100000000;
constexpr unsigned max_length = 16;

class Search {
    unsigned length;
    std::array<U,max_length+1> six{}, cap{}, suffix{}, word{};
    std::vector<U> primes, divisors;
    std::vector<std::vector<std::pair<U,unsigned>>> choices;
    U delta=0, products=0, words=0, paths=0, survivors=0;

    void factor_product(U D) {
        U n=D;
        divisors.assign(1,1);
        auto append_factor = [&](U p) {
            const auto old=divisors.size();
            U power=1;
            do {
                n/=p; power*=p;
                for(unsigned i=0;i<old;++i) divisors.push_back(power*divisors[i]);
            } while(n%p==0);
        };
        for(U p:primes) {
            if(p>n/p) break;
            if(n%p==0) append_factor(p);
        }
        if(n>1) append_factor(n);
        std::sort(divisors.begin(),divisors.end());
        assert(divisors.back()==D);
        std::unordered_map<U,unsigned> index;
        for(unsigned i=0;i<divisors.size();++i) index[divisors[i]]=i;
        choices.assign(divisors.size(),{});
        for(unsigned i=0;i<divisors.size();++i)
            for(U d:divisors) {
                if(d>divisors[i]) break;
                if(divisors[i]%d==0)
                    choices[i].push_back({d,index.at(divisors[i]/d)});
            }
        suffix[length]=0;
        for(unsigned j=length;j-->0;) {
            // P_j divides D and is <= cap[j].
            auto upper=std::upper_bound(divisors.begin(),divisors.end(),cap[j]);
            suffix[j]=suffix[j+1]+six[length-j-1]*(*std::prev(upper));
        }
    }
    void evaluate(U S) {
        ++words;
        if(S%delta || S/delta<=B) return;
        const U m=S/delta;
        Wide x=m;
        for(unsigned j=0;j<length;++j) {
            if(x<m || (6*x+1)%word[j]) return;
            x=(6*x+1)/word[j];
        }
        if(x!=m) throw std::logic_error("closure");
        ++paths;
        x=m;
        for(unsigned j=0;j<length;++j) {
            for(U p:primes) {
                if(p>1000) break;
                if(x%p==0 && x>p) return;
            }
            x=(6*x+1)/word[j];
        }
        ++survivors;
        std::cerr<<"Unexcluded candidate, minimum "<<m<<"\n";
    }
    void visit(unsigned j,unsigned rem,U P,U S,unsigned ones) {
        // P*x_j = 6^j*m + S. Thus S_L <= 6^(L-j)*S + suffix[j].
        if(six[length-j]*S+suffix[j]<=B*delta) return;
        U nextS=6*S+P;
        if(j+1==length) {
            word[j]=divisors[rem];
            if(ones<4 || word[j]!=1) evaluate(nextS);
            return;
        }
        for(auto [d,idx]:choices[rem]) {
            if(P*d>cap[j+1]) break;
            if(d==1 && ones==4) continue;
            word[j]=d;
            visit(j+1,idx,P*d,nextS,d==1?ones+1:0);
        }
    }
public:
    explicit Search(unsigned L):length(L) {
        six[0]=1;
        for(unsigned j=1;j<=L;++j) six[j]=6*six[j-1];
        for(unsigned j=0;j<=L;++j) {
            // (1+y)^j <= 1/(1-j*y) if j*y<1, using the binomial expansion.
            cap[j]=six[j]+j*six[j]/(6*B-j);
        }
        U limit=1;
        while(limit*limit<cap[L]) ++limit;
        std::vector<bool> composite(limit+1);
        for(U p=2;p<=limit;++p) if(!composite[p]) {
            primes.push_back(p);
            for(U v=p*p;v<=limit;v+=p) composite[v]=true;
        }
    }
    bool run() {
        for(U D=six[length]+1; D<=cap[length]; ++D) {
            if(std::gcd(D,U(6))!=1) continue;
            ++products; delta=D-six[length]; factor_product(D);
            visit(0,divisors.size()-1,1,0,0);
        }
        std::cout<<length<<','<<products<<','<<words<<','<<paths<<','<<survivors<<std::endl;
        return survivors==0;
    }
};

int main() {
    std::cout<<"length,products,full_words,integer_cycles_above_bound,unscreened\n";
    for(unsigned L=1;L<=max_length;++L) if(!Search(L).run()) return 1;
}
