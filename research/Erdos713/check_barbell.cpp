// Read small graph6 graphs (one per line). Check the two bridged squares.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = unsigned;
struct Graph {
    int n = 0;
    std::array<Mask, 16> adj{};
    unsigned edges() const {
        unsigned twice = 0;
        for (auto neighbours : adj) twice += std::popcount(neighbours);
        return twice / 2;
    }
    template<class F> bool square(Mask allowed, F visit) const {
        for (Mask left = allowed; left; left &= left-1) {
            int x = std::countr_zero(left);
            for (Mask right = left & (left-1); right; right &= right-1) {
                int y = std::countr_zero(right);
                Mask common = allowed & adj[x] & adj[y];
                for (Mask a = common; a; a &= a-1)
                    for (Mask b = a & (a-1); b; b &= b-1) {
                        Mask cycle = (1u<<x) | (1u<<y) | (a & -a) | (b & -b);
                        if (visit(cycle)) return true;
                    }
            }
        }
        return false;
    }
    Mask neighbours(Mask vertices) const {
        Mask result = 0;
        for (; vertices; vertices &= vertices-1)
            result |= adj[std::countr_zero(vertices)];
        return result;
    }
};

Graph decode(const std::string& s) {
    Graph g;
    g.n = static_cast<unsigned char>(s.at(0)) - 63;
    if (g.n < 1 || g.n > 16) throw std::runtime_error("unsupported order");
    int k = 0;
    for (int j = 1; j < g.n; ++j)
        for (int i = 0; i < j; ++i, ++k)
            if (((s.at(1+k/6)-63) >> (5-k%6)) & 1) {
                g.adj[i] |= 1u<<j;
                g.adj[j] |= 1u<<i;
            }
    return g;
}

void check_deletion(const Graph& g, Mask all) {
    std::vector<Mask> packing;
    Mask outside = all;
    while (g.square(outside, [&](Mask s) {
        packing.push_back(s);
        outside ^= s;
        return true;
    })) {}
    auto reduced = g;
    for (int v = 0; v < g.n; ++v) {
        const Mask vertices = g.adj[v];
        if (!(outside & (1u<<v))) reduced.adj[v] &= outside;
        else {
            const auto blocks = std::count_if(packing.begin(), packing.end(),
                [&](Mask s){ return (s & vertices) != 0; });
            if (blocks <= 2) reduced.adj[v] &= outside;
        }
    }
    for (int i = 0; i < g.n; ++i)
        for (int j = i+1; j < g.n; ++j)
            if (!(reduced.adj[i] & (1u<<j)) || !(reduced.adj[j] & (1u<<i))) {
                reduced.adj[i] &= ~(1u<<j);
                reduced.adj[j] &= ~(1u<<i);
            }
    if (reduced.square(all, [](Mask){return true;}) ||
        g.edges()-reduced.edges() > 8u * g.n)
        throw std::runtime_error("deletion certificate failed");
}

int main() {
    std::uint64_t total=0, free_count=0, extremizers=0;
    unsigned best=0, best_square_free=0;
    int order=0;
    std::string s, witness;
    while (std::getline(std::cin,s)) {
        Graph g=decode(s);
        if (order && order != g.n) throw std::runtime_error("mixed orders");
        order=g.n;
        Mask all=(1u<<g.n)-1;
        ++total;
        bool barbell = g.square(all, [&](Mask c) {
            Mask adjacent=g.neighbours(c) & ~c;
            return adjacent && g.square(all ^ c, [&](Mask d){return (d & adjacent)!=0;});
        });
        if (barbell) continue;
        ++free_count;
        check_deletion(g, all);
        unsigned edges=g.edges();
        if (!g.square(all, [](Mask){return true;}))
            best_square_free=std::max(best_square_free,edges);
        if (edges>best) {best=edges; extremizers=0; witness=s;}
        if (edges==best) ++extremizers;
    }
    std::cout<<order<<" "<<total<<" "<<free_count<<" "<<best_square_free<<" "<<best
             <<" "<<extremizers<<" "<<witness<<"\n";
}
