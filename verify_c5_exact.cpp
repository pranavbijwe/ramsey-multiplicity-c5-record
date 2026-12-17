#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <thread>
#include <vector>

using u64 = uint64_t;
using u128 = __uint128_t;

// Exact 256-bit unsigned integer (little-endian 64-bit limbs)
struct u256 {
    u64 v[4] = {0, 0, 0, 0};

    void add(const u256& o) {
        u128 c = 0;
        for (int i = 0; i < 4; ++i) {
            c += (u128)v[i] + (u128)o.v[i];
            v[i] = (u64)c;
            c >>= 64;
        }
        assert(c == 0 && "u256 overflow in add");
    }

    static u256 mul_u128(u128 a, u128 b) {
        u64 a0 = (u64)a, a1 = (u64)(a >> 64);
        u64 b0 = (u64)b, b1 = (u64)(b >> 64);

        u128 p00 = (u128)a0 * b0;
        u128 p01 = (u128)a0 * b1;
        u128 p10 = (u128)a1 * b0;
        u128 p11 = (u128)a1 * b1;

        u256 r;
        r.v[0] = (u64)p00;

        u128 t1 = (p00 >> 64) + (u64)p01 + (u64)p10;
        r.v[1] = (u64)t1;

        u128 t2 = (t1 >> 64) + (p01 >> 64) + (p10 >> 64) + (u64)p11;
        r.v[2] = (u64)t2;

        u128 t3 = (t2 >> 64) + (p11 >> 64);
        assert((t3 >> 64) == 0);
        r.v[3] = (u64)t3;
        return r;
    }

    bool operator==(const u256& o) const {
        return v[0] == o.v[0] && v[1] == o.v[1] && v[2] == o.v[2] && v[3] == o.v[3];
    }

    std::string to_dec() const {
        u256 cur = *this;
        if (cur.v[0] == 0 && cur.v[1] == 0 && cur.v[2] == 0 && cur.v[3] == 0) return "0";
        std::string s;
        while (cur.v[0] || cur.v[1] || cur.v[2] || cur.v[3]) {
            u128 rem = 0;
            for (int i = 3; i >= 0; --i) {
                u128 cur_limb = (rem << 64) | cur.v[i];
                cur.v[i] = (u64)(cur_limb / 1000000000ULL);
                rem = cur_limb % 1000000000ULL;
            }
            std::string chunk = std::to_string((u64)rem);
            if (cur.v[0] || cur.v[1] || cur.v[2] || cur.v[3]) {
                while (chunk.size() < 9) chunk = "0" + chunk;
            }
            s = chunk + s;
        }
        return s;
    }
};

// Literal unpruned 4-nested loop for small N sanity check
static u256 exact_naive_unpruned(const std::vector<u64>& P) {
    int N = (int)P.size();
    u256 total;
    for (int x = 0; x < N; ++x)
        for (int y = 0; y < N; ++y)
            for (int z = 0; z < N; ++z)
                for (int u = 0; u < N; ++u) {
                    u128 p6 = (u128)P[x] * P[y];
                    p6 *= P[z];
                    p6 *= P[x ^ y];
                    p6 *= P[x ^ z];
                    p6 *= P[y ^ z];
                    u128 p4 = (u128)P[u] * P[x ^ u];
                    p4 *= P[y ^ u];
                    p4 *= P[z ^ u];
                    total.add(u256::mul_u128(p6, p4));
                }
    return total;
}

// Method 1: Exact ordered 4-tuple sum over ALL (x, y, z, u) in G^4,
// only skipping tuples where at least one of the 10 weights is literally 0.
// Uses exact bitsets of nonzero support (includes repeated vertices whenever P[0] > 0!).
static u256 exact_direct_ordered(const std::vector<u64>& P, int nthreads = 8) {
    int N = (int)P.size();
    int W = (N + 63) / 64;
    // supp[x] has bit v set iff P[x ^ v] > 0
    std::vector<std::vector<u64>> supp(N, std::vector<u64>(W, 0));
    for (int x = 0; x < N; ++x) {
        for (int v = 0; v < N; ++v) {
            if (P[x ^ v] > 0) {
                supp[x][v >> 6] |= (1ULL << (v & 63));
            }
        }
    }

    // Collect x in supp[0]
    std::vector<int> xs;
    for (int x = 0; x < N; ++x)
        if (P[x] > 0) xs.push_back(x);

    int nt = std::min(nthreads, std::max(1, (int)xs.size()));
    std::vector<u256> partials(nt);
    std::vector<std::thread> threads;

    for (int t = 0; t < nt; ++t) {
        threads.emplace_back([&, t]() {
            u256 local;
            std::vector<u64> m2(W), m3(W), m4(W);
            std::vector<int> ys, zs;
            ys.reserve(N);
            zs.reserve(N);
            for (size_t xi = (size_t)t; xi < xs.size(); xi += (size_t)nt) {
                int x = xs[xi];
                u64 Px = P[x];
                ys.clear();
                for (int w = 0; w < W; ++w) {
                    u64 bits = supp[0][w] & supp[x][w];
                    m2[w] = bits;
                    while (bits) {
                        int b = __builtin_ctzll(bits);
                        ys.push_back((w << 6) | b);
                        bits &= bits - 1;
                    }
                }
                for (int y : ys) {
                    u128 Pxy_prod = (u128)Px * P[y] * P[x ^ y];
                    zs.clear();
                    for (int w = 0; w < W; ++w) {
                        u64 bits = m2[w] & supp[y][w];
                        m3[w] = bits;
                        while (bits) {
                            int b = __builtin_ctzll(bits);
                            zs.push_back((w << 6) | b);
                            bits &= bits - 1;
                        }
                    }
                    for (int z : zs) {
                        u128 p6 = Pxy_prod * P[z];
                        p6 *= P[x ^ z];
                        p6 *= P[y ^ z];
                        // Sum over ALL u in supp[0] & supp[x] & supp[y] & supp[z]
                        u128 sum_u = 0;
                        for (int w = 0; w < W; ++w) {
                            u64 bits = m3[w] & supp[z][w];
                            while (bits) {
                                int b = __builtin_ctzll(bits);
                                int u = (w << 6) | b;
                                u128 p4 = (u128)P[u] * P[x ^ u];
                                p4 *= P[y ^ u];
                                p4 *= P[z ^ u];
                                sum_u += p4;
                                bits &= bits - 1;
                            }
                        }
                        if (sum_u > 0) {
                            local.add(u256::mul_u128(p6, sum_u));
                        }
                    }
                }
            }
            partials[t] = local;
        });
    }
    for (auto& th : threads) th.join();
    u256 total;
    for (const auto& p : partials) total.add(p);
    return total;
}

// Method 2: Exact unordered 4-tuple sum (x <= y <= z <= u) with multinomial multiplicities!
static u256 exact_direct_unordered(const std::vector<u64>& P, int nthreads = 8) {
    int N = (int)P.size();
    int W = (N + 63) / 64;
    std::vector<std::vector<u64>> supp(N, std::vector<u64>(W, 0));
    for (int x = 0; x < N; ++x)
        for (int v = 0; v < N; ++v)
            if (P[x ^ v] > 0) supp[x][v >> 6] |= (1ULL << (v & 63));

    std::vector<int> xs;
    for (int x = 0; x < N; ++x)
        if (P[x] > 0) xs.push_back(x);

    int nt = std::min(nthreads, std::max(1, (int)xs.size()));
    std::vector<u256> partials(nt);
    std::vector<std::thread> threads;

    for (int t = 0; t < nt; ++t) {
        threads.emplace_back([&, t]() {
            u256 local;
            std::vector<u64> m2(W), m3(W);
            std::vector<int> ys, zs;
            ys.reserve(N);
            zs.reserve(N);
            for (size_t xi = (size_t)t; xi < xs.size(); xi += (size_t)nt) {
                int x = xs[xi];
                u64 Px = P[x];
                ys.clear();
                for (int w = x >> 6; w < W; ++w) {
                    u64 bits = supp[0][w] & supp[x][w];
                    m2[w] = bits;
                    if (w == (x >> 6)) bits &= (~0ULL << (x & 63));
                    while (bits) {
                        int b = __builtin_ctzll(bits);
                        ys.push_back((w << 6) | b);
                        bits &= bits - 1;
                    }
                }
                for (int y : ys) {
                    u128 Pxy_prod = (u128)Px * P[y] * P[x ^ y];
                    zs.clear();
                    for (int w = y >> 6; w < W; ++w) {
                        u64 bits = m2[w] & supp[y][w];
                        m3[w] = bits;
                        if (w == (y >> 6)) bits &= (~0ULL << (y & 63));
                        while (bits) {
                            int b = __builtin_ctzll(bits);
                            zs.push_back((w << 6) | b);
                            bits &= bits - 1;
                        }
                    }
                    for (int z : zs) {
                        u128 p6 = Pxy_prod * P[z];
                        p6 *= P[x ^ z];
                        p6 *= P[y ^ z];
                        // Base multiplicity of (x, y, z)
                        // Full multiplicity of (x <= y <= z <= u):
                        // count distinct multiplicities of the 4 elements
                        u128 sum_u = 0;
                        for (int w = z >> 6; w < W; ++w) {
                            u64 bits = m3[w] & supp[z][w];
                            if (w == (z >> 6)) bits &= (~0ULL << (z & 63));
                            while (bits) {
                                int b = __builtin_ctzll(bits);
                                int u = (w << 6) | b;
                                // Exact multinomial coefficient 4! / prod(count!)
                                int mult;
                                if (x == u) mult = 1; // x==y==z==u
                                else if ((x == z) || (y == u)) mult = 4; // 3+1
                                else if (x == y && z == u) mult = 6; // 2+2
                                else if (x == y || y == z || z == u) mult = 12; // 2+1+1
                                else mult = 24; // 1+1+1+1
                                u128 p4 = (u128)P[u] * P[x ^ u];
                                p4 *= P[y ^ u];
                                p4 *= P[z ^ u];
                                sum_u += p4 * (u64)mult;
                                bits &= bits - 1;
                            }
                        }
                        if (sum_u > 0) {
                            local.add(u256::mul_u128(p6, sum_u));
                        }
                    }
                }
            }
            partials[t] = local;
        });
    }
    for (auto& th : threads) th.join();
    u256 total;
    for (const auto& p : partials) total.add(p);
    return total;
}

static std::vector<u64> load_exact_weights(const std::string& path, u64 D) {
    std::ifstream fi(path);
    assert(fi.good());
    std::vector<u64> P;
    double x;
    while (fi >> x) {
        double scaled = x * (double)D;
        long long r = std::llround(scaled);
        assert(std::fabs(scaled - (double)r) < 1e-9 && "weight not exact multiple of 1/D");
        assert(r >= 0 && r <= (long long)D && "weight outside [0, 1]");
        P.push_back((u64)r);
    }
    return P;
}

int main() {
    // 1. Self-test on N=16 random weights with P[0] > 0 AND P[0] == 0
    {
        std::vector<u64> P16(16);
        for (int i = 0; i < 16; ++i) P16[i] = (i % 3 == 0) ? 0 : ((i * 733 + 19) % 10001);
        P16[0] = 3141; // nonzero diagonal test!
        u256 a = exact_naive_unpruned(P16);
        u256 b = exact_direct_ordered(P16, 4);
        u256 c = exact_direct_unordered(P16, 4);
        assert(a == b && b == c);
        std::cout << "[SELF-TEST N=16 nonzero diag] PASS: " << a.to_dec() << "\n";

        P16[0] = 0; // zero diagonal test!
        a = exact_naive_unpruned(P16);
        b = exact_direct_ordered(P16, 4);
        c = exact_direct_unordered(P16, 4);
        assert(a == b && b == c);
        std::cout << "[SELF-TEST N=16 zero diag]    PASS: " << a.to_dec() << "\n";
    }

    const u64 D = 10000;

    // 2. Independent exact verification of cand512_samechar.txt (N = 512)
    {
        auto P = load_exact_weights("cand512_samechar.txt", D);
        assert(P.size() == 512);
        std::vector<u64> Q(512);
        for (int i = 0; i < 512; ++i) Q[i] = D - P[i];

        auto t0 = std::chrono::steady_clock::now();
        u256 k5_unord = exact_direct_unordered(P, 8);
        u256 a5_unord = exact_direct_unordered(Q, 8);
        auto t1 = std::chrono::steady_clock::now();
        u256 tot_unord = k5_unord;
        tot_unord.add(a5_unord);

        u256 k5_ord = exact_direct_ordered(P, 8);
        u256 a5_ord = exact_direct_ordered(Q, 8);
        auto t2 = std::chrono::steady_clock::now();
        u256 tot_ord = k5_ord;
        tot_ord.add(a5_ord);

        assert(k5_unord == k5_ord);
        assert(a5_unord == a5_ord);
        assert(tot_unord == tot_ord);

        std::cout << "\n=== cand512_samechar (N=512, D=10000) ===\n";
        std::cout << "K5 sum  = " << k5_ord.to_dec() << "\n";
        std::cout << "A5 sum  = " << a5_ord.to_dec() << "\n";
        std::cout << "Total S = " << tot_ord.to_dec() << "\n";
        std::cout << "Ordered vs Unordered exact match: TRUE\n";
        std::cout << "Times: unordered=" << std::chrono::duration<double>(t1 - t0).count()
                  << "s, ordered=" << std::chrono::duration<double>(t2 - t1).count() << "s\n";
    }

    // 3. Independent exact verification of W'_1024 (cand0_weights.txt, N = 1024)
    {
        auto P = load_exact_weights("W1024_baseline.txt", D);
        assert(P.size() == 1024);
        std::vector<u64> Q(1024);
        for (int i = 0; i < 1024; ++i) Q[i] = D - P[i];

        auto t0 = std::chrono::steady_clock::now();
        u256 k5_unord = exact_direct_unordered(P, 8);
        u256 a5_unord = exact_direct_unordered(Q, 8);
        auto t1 = std::chrono::steady_clock::now();
        u256 tot_unord = k5_unord;
        tot_unord.add(a5_unord);

        std::cout << "\n=== W'_1024 / cand0_weights (N=1024, D=10000) ===\n";
        std::cout << "K5 sum  = " << k5_unord.to_dec() << "\n";
        std::cout << "A5 sum  = " << a5_unord.to_dec() << "\n";
        std::cout << "Total S = " << tot_unord.to_dec() << "\n";
        std::cout << "Time (unordered direct exact) = "
                  << std::chrono::duration<double>(t1 - t0).count() << "s\n";
    }

    return 0;
}
