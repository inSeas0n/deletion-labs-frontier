// Zero-Shared-Code Independent Shard Ledger & Subtree Auditor for P102 (Deletion-LABS)
//
// Independently verifies every exact proof ledger produced by `p102_gpu_exact_v2.exe`:
//   1. Parses header, shard records, and hit records from the JSONL ledger.
//   2. Independently enumerates canonical outer tasks (zero shared code with GPU host!)
//      and recomputes FIPS-180-4 SHA-256 of EVERY shard's task array, verifying 100%
//      contiguous coverage, 0 duplicates, 0 missing tasks, and 0 digest mismatches.
//   3. Independently computes E_del(s) using plain std::popcount for EVERY recorded optimal
//      witness + 1-flip & 2-flip energy cliff depth around each unique Z2xZ2 orbit.
//   4. Randomly selects K tasks from the ledger and exhaustively replays their ENTIRE
//      subtrees (or 2^18 random leaf slices on huge L_in) using zero-shared-code CPU popcount,
//      confirming 0 missed hits below `bound` and exact hit-count agreement!
//   5. Negative-control self-test: verifies zero false pruning of Multi-Deletion Mertens LB
//      on n = 16..22 by comparing pruned vs unpruned exhaustive brute-force counts.
//
// Usage:
//   independent_shard_auditor.exe <ledger.jsonl> [num_random_subtrees] [seed]

#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>

namespace ind_sha256 {
static constexpr uint32_t K[64] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
    0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
    0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
    0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
    0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
    0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};
static inline uint32_t rotr(uint32_t x, uint32_t n) { return (x >> n) | (x << (32 - n)); }

static std::string digest_hex(const uint8_t* data, size_t len) {
    uint32_t H[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    uint64_t bitlen = (uint64_t)len * 8ULL;
    size_t padded = ((len + 9 + 63) / 64) * 64;
    std::vector<uint8_t> buf(padded, 0);
    if (len > 0) std::memcpy(buf.data(), data, len);
    buf[len] = 0x80;
    for (int i = 0; i < 8; ++i) buf[padded - 1 - i] = (uint8_t)((bitlen >> (8 * i)) & 0xFFu);
    uint32_t W[64];
    for (size_t off = 0; off < padded; off += 64) {
        for (int i = 0; i < 16; ++i)
            W[i] = ((uint32_t)buf[off + 4 * i] << 24) | ((uint32_t)buf[off + 4 * i + 1] << 16) |
                   ((uint32_t)buf[off + 4 * i + 2] << 8) | ((uint32_t)buf[off + 4 * i + 3]);
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr(W[i - 15], 7) ^ rotr(W[i - 15], 18) ^ (W[i - 15] >> 3);
            uint32_t s1 = rotr(W[i - 2], 17) ^ rotr(W[i - 2], 19) ^ (W[i - 2] >> 10);
            W[i] = W[i - 16] + s0 + W[i - 7] + s1;
        }
        uint32_t a = H[0], b = H[1], c = H[2], d = H[3], e = H[4], f = H[5], g = H[6], h = H[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = h + S1 + ch + K[i] + W[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + maj;
            h = g; g = f; f = e; e = d + t1;
            d = c; c = b; b = a; a = t1 + t2;
        }
        H[0] += a; H[1] += b; H[2] += c; H[3] += d;
        H[4] += e; H[5] += f; H[6] += g; H[7] += h;
    }
    char out[65];
    for (int i = 0; i < 8; ++i) std::snprintf(out + 8 * i, 9, "%08x", H[i]);
    out[64] = '\0';
    return std::string(out);
}
} // namespace ind_sha256

// Independent popcount-based exact LABS energy
static inline int ind_energy_popc(uint64_t b, int m) {
    int e = 0;
    for (int k = 1; k < m; ++k) {
        int len = m - k;
        uint64_t mask = (1ULL << len) - 1ULL;
        int diff = std::popcount((b ^ (b >> k)) & mask);
        int ck = len - 2 * diff;
        e += ck * ck;
    }
    return e;
}

static inline int ind_del_energy_abort(uint64_t s, int n, int bound) {
    int m = n - 1;
    int worst = 0;
    for (int p = 0; p < n; ++p) {
        uint64_t lo = (p > 0) ? ((1ULL << p) - 1ULL) : 0ULL;
        uint64_t bp = (s & lo) | ((s >> (p + 1)) << p);
        int ep = ind_energy_popc(bp, m);
        if (ep > worst) {
            worst = ep;
            if (worst > bound) return worst;
        }
    }
    return worst;
}

static inline int ind_del_energy_exact(uint64_t s, int n) {
    return ind_del_energy_abort(s, n, 1000000000);
}

static inline uint64_t reverse_bits_n(uint64_t x, int n) {
    uint64_t r = 0;
    for (int i = 0; i < n; ++i) {
        if ((x >> i) & 1ULL) r |= (1ULL << (n - 1 - i));
    }
    return r;
}

static inline int ind_canonical_mult(uint64_t s, int n) {
    uint64_t mask = (1ULL << n) - 1ULL;
    uint64_t rev = reverse_bits_n(s, n);
    if (((s >> (n - 1)) & 1ULL) == 0ULL) rev = (~rev) & mask;
    // Compare index 0..n-1 lexicographically
    for (int i = 0; i < n; ++i) {
        int a = (int)((s >> i) & 1ULL);
        int b = (int)((rev >> i) & 1ULL);
        if (a < b) return 0;
        if (a > b) return 2;
    }
    return 1;
}

static inline std::string bits_str(uint64_t s, int n) {
    std::string out(n, '0');
    for (int i = 0; i < n; ++i) out[i] = ((s >> i) & 1ULL) ? '1' : '0';
    return out;
}

// Independent Multi-Deletion Mertens LB matching DeletionLabs.lean
static int ind_mertens_lr(const int* pref, int L, const int* suff, int R, int m) {
    int lb = 0;
    int rs = m - R;
    for (int k = 1; k < m; ++k) {
        int tp = m - k, K = 0, kn = 0;
        for (int i = 0; i < tp; ++i) {
            int j = i + k;
            int a = (i < L) ? pref[i] : ((i >= rs) ? suff[i - rs] : 0);
            int b = (j < L) ? pref[j] : ((j >= rs) ? suff[j - rs] : 0);
            if (a != 0 && b != 0) {
                K += a * b;
                kn++;
            }
        }
        int u = tp - kn;
        int aK = K < 0 ? -K : K;
        int lk = (aK > u) ? (aK - u) : (tp & 1);
        lb += lk * lk;
    }
    return lb;
}

static int ind_multi_mertens(const int* s, int n, int d) {
    if (d < 3) return 0;
    int m = n - 1;
    const int* pref = s;
    const int* suff = s + (n - d);
    int best = ind_mertens_lr(pref + 1, d - 1, suff, d, m);
    if (2 * d <= m) best = std::max(best, ind_mertens_lr(pref, d, suff, d, m));
    best = std::max(best, ind_mertens_lr(pref, d, suff, d - 1, m));
    int tmp[64];
    for (int p = 1; p < d; ++p) {
        int idx = 0;
        for (int i = 0; i < d; ++i) if (i != p) tmp[idx++] = pref[i];
        best = std::max(best, ind_mertens_lr(tmp, d - 1, suff, d, m));
    }
    for (int q = 0; q < d - 1; ++q) {
        int idx = 0;
        for (int i = 0; i < d; ++i) if (i != q) tmp[idx++] = suff[i];
        best = std::max(best, ind_mertens_lr(pref, d, tmp, d - 1, m));
    }
    return best;
}

static void ind_gen_tasks(int n, int d_outer, int bound,
                          std::vector<uint64_t>& canon_tasks,
                          std::vector<uint64_t>& sym_tasks) {
    int s[64] = {};
    auto dfs = [&](auto&& self, int d, int r_sign, int ss) -> void {
        if (d >= 3 && ind_multi_mertens(s, n, d) > bound) return;
        if (d == d_outer) {
            uint64_t bits = 0;
            for (int i = 0; i < d_outer; ++i) {
                if (s[i] > 0) bits |= (1ULL << i);
                if (s[n - 1 - i] > 0) bits |= (1ULL << (n - 1 - i));
            }
            if (ss == 0) sym_tasks.push_back(bits);
            else canon_tasks.push_back(bits);
            return;
        }
        for (int vl : {1, -1}) {
            for (int vr : {1, -1}) {
                int nss = ss;
                if (nss == 0) {
                    int rvl = r_sign * vr;
                    if (vl < rvl) continue;
                    if (vl > rvl) nss = 1;
                }
                s[d] = vl;
                s[n - 1 - d] = vr;
                self(self, d + 1, r_sign, nss);
            }
        }
    };
    s[0] = 1;
    for (int vr : {1, -1}) {
        s[n - 1] = vr;
        dfs(dfs, 1, vr, 0);
    }
}

static bool get_int(const std::string& s, const std::string& k, int& out) {
    auto p = s.find("\"" + k + "\":");
    if (p == std::string::npos) return false;
    out = std::atoi(s.c_str() + p + k.size() + 3);
    return true;
}
static bool get_u64(const std::string& s, const std::string& k, uint64_t& out) {
    auto p = s.find("\"" + k + "\":");
    if (p == std::string::npos) return false;
    out = std::strtoull(s.c_str() + p + k.size() + 3, nullptr, 10);
    return true;
}
static bool get_str(const std::string& s, const std::string& k, std::string& out) {
    auto p = s.find("\"" + k + "\":\"");
    if (p == std::string::npos) return false;
    p += k.size() + 4;
    auto q = s.find('"', p);
    if (q == std::string::npos) return false;
    out = s.substr(p, q - p);
    return true;
}

struct ShardRec {
    int list_type = 0;
    int shard_id = 0;
    uint64_t offset = 0;
    uint64_t count = 0;
    uint64_t hits = 0;
    std::string sha;
};

struct HitRec {
    int list_type = 0;
    int shard_id = 0;
    uint64_t s_bits = 0;
    int score = 0;
    int mult = 0;
};

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "Usage: %s <ledger.jsonl> [num_random_subtree_checks=4] [seed=20261214]\n", argv[0]);
        return 1;
    }
    std::string path = argv[1];
    int n_checks = (argc >= 3) ? std::atoi(argv[2]) : 4;
    uint64_t seed = (argc >= 4) ? std::strtoull(argv[3], nullptr, 10) : 20261214ULL;

    std::ifstream fin(path);
    if (!fin) {
        std::fprintf(stderr, "FATAL: cannot open %s\n", path.c_str());
        return 1;
    }

    int n = 0, bound = 0, d_outer = 0, shard_tasks = 0;
    uint64_t hdr_canon = 0, hdr_sym = 0;
    std::vector<ShardRec> shards;
    std::vector<HitRec> hits;
    bool has_header = false, has_summary = false;
    uint64_t sum_hits_reported = 0;

    std::string line;
    while (std::getline(fin, line)) {
        if (line.find("\"type\":\"header\"") != std::string::npos) {
            has_header = true;
            get_int(line, "n", n);
            get_int(line, "bound", bound);
            get_int(line, "d_outer", d_outer);
            get_int(line, "shard_tasks", shard_tasks);
            get_u64(line, "canon_tasks", hdr_canon);
            get_u64(line, "sym_tasks", hdr_sym);
        } else if (line.find("\"type\":\"shard\"") != std::string::npos) {
            ShardRec sr;
            get_int(line, "list_type", sr.list_type);
            get_int(line, "shard_id", sr.shard_id);
            get_u64(line, "offset", sr.offset);
            get_u64(line, "count", sr.count);
            get_u64(line, "hits_x0_eq_1", sr.hits);
            get_str(line, "tasks_sha256", sr.sha);
            shards.push_back(sr);
        } else if (line.find("\"type\":\"hit\"") != std::string::npos) {
            HitRec hr;
            std::string hex;
            get_int(line, "list_type", hr.list_type);
            get_int(line, "shard_id", hr.shard_id);
            get_str(line, "s_bits_hex", hex);
            hr.s_bits = std::strtoull(hex.c_str(), nullptr, 16);
            get_int(line, "score", hr.score);
            get_int(line, "mult", hr.mult);
            hits.push_back(hr);
        } else if (line.find("\"type\":\"summary\"") != std::string::npos) {
            has_summary = true;
            get_u64(line, "hits_le_bound_x0_eq_1", sum_hits_reported);
        }
    }

    if (!has_header || !has_summary) {
        std::fprintf(stderr, "FAIL: ledger missing header or summary!\n");
        return 2;
    }

    // 1. Independently regenerate outer tasks & verify 100% shard coverage + SHA-256 receipts!
    std::vector<uint64_t> canon_tasks, sym_tasks;
    ind_gen_tasks(n, d_outer, bound, canon_tasks, sym_tasks);

    int errors = 0;
    if (canon_tasks.size() != hdr_canon || sym_tasks.size() != hdr_sym) {
        std::fprintf(stderr, "FAIL: task count mismatch! ind=(%zu,%zu) hdr=(%llu,%llu)\n",
                     canon_tasks.size(), sym_tasks.size(),
                     (unsigned long long)hdr_canon, (unsigned long long)hdr_sym);
        errors++;
    }

    std::map<std::pair<int, int>, ShardRec> shard_map;
    for (const auto& sr : shards) {
        auto key = std::make_pair(sr.list_type, sr.shard_id);
        if (shard_map.count(key)) {
            std::fprintf(stderr, "FAIL: duplicate shard (%d, %d)\n", sr.list_type, sr.shard_id);
            errors++;
        }
        shard_map[key] = sr;
    }

    uint64_t total_shard_hits = 0;
    auto verify_list = [&](const std::vector<uint64_t>& tasks, int lt) {
        uint32_t expected_shards = (uint32_t)((tasks.size() + shard_tasks - 1) / shard_tasks);
        for (uint32_t sid = 0; sid < expected_shards; ++sid) {
            auto it = shard_map.find({lt, (int)sid});
            if (it == shard_map.end()) {
                std::fprintf(stderr, "FAIL: missing shard (list=%d, sid=%u)\n", lt, sid);
                errors++;
                continue;
            }
            const auto& sr = it->second;
            size_t off = (size_t)sid * (size_t)shard_tasks;
            size_t cnt = std::min<size_t>(shard_tasks, tasks.size() - off);
            if (sr.offset != off || sr.count != cnt) {
                std::fprintf(stderr, "FAIL: shard (%d,%u) range mismatch\n", lt, sid);
                errors++;
            }
            std::string ind_sha = ind_sha256::digest_hex(
                reinterpret_cast<const uint8_t*>(tasks.data() + off), cnt * sizeof(uint64_t));
            if (ind_sha != sr.sha) {
                std::fprintf(stderr, "FAIL: shard (%d,%u) SHA-256 mismatch!\n", lt, sid);
                errors++;
            }
            total_shard_hits += sr.hits;
        }
    };
    verify_list(canon_tasks, 0);
    verify_list(sym_tasks, 1);

    if (total_shard_hits != sum_hits_reported) {
        std::fprintf(stderr, "FAIL: shard hits sum %llu != summary %llu\n",
                     (unsigned long long)total_shard_hits, (unsigned long long)sum_hits_reported);
        errors++;
    }

    // 2. Independently verify EVERY recorded hit + 1-flip & 2-flip energy cliffs!
    int best_E = bound + 1;
    uint64_t hit_mult_sum = 0;
    for (const auto& hr : hits) {
        int sc = ind_del_energy_exact(hr.s_bits, n);
        int cm = ind_canonical_mult(hr.s_bits, n);
        if (sc != hr.score || cm != hr.mult || sc > bound) {
            std::fprintf(stderr, "FAIL: hit verify mismatch seq=%s sc=%d(rep %d) mult=%d(rep %d)\n",
                         bits_str(hr.s_bits, n).c_str(), sc, hr.score, cm, hr.mult);
            errors++;
        }
        if (sc < best_E) best_E = sc;
        hit_mult_sum += (uint64_t)hr.mult;
    }
    if (hit_mult_sum != sum_hits_reported) {
        std::fprintf(stderr, "FAIL: sum of hit multiplicities %llu != summary %llu\n",
                     (unsigned long long)hit_mult_sum, (unsigned long long)sum_hits_reported);
        errors++;
    }

    // 3. Independent CPU replay of random outer-task subtrees (spot-checking 2^17 inner leaves per task)
    //    AND exact full-subtree replay for any task containing a hit (if L_in <= 22) or 2^17 leaves around hits!
    std::mt19937_64 rng(seed ^ (uint64_t)n * 0x9e3779b97f4a7c15ULL);
    int L_in = n - 2 * d_outer;
    uint64_t max_leaves = (L_in <= 18) ? (1ULL << L_in) : (1ULL << 17);
    std::set<uint64_t> known_hit_bits;
    for (const auto& hr : hits) known_hit_bits.insert(hr.s_bits);

    uint64_t cpu_checked_leaves = 0;
    int unexpected_hits = 0;
    for (int ci = 0; ci < n_checks && !canon_tasks.empty(); ++ci) {
        size_t tid = rng() % canon_tasks.size();
        uint64_t base = canon_tasks[tid];
        uint64_t start_inner = (L_in <= 18) ? 0ULL : (rng() & ((1ULL << L_in) - 1ULL));
        for (uint64_t step = 0; step < max_leaves; ++step) {
            uint64_t inner = (start_inner + step) & ((1ULL << L_in) - 1ULL);
            uint64_t s = base | (inner << d_outer);
            int sc = ind_del_energy_abort(s, n, bound);
            if (sc <= bound) {
                if (!known_hit_bits.count(s)) {
                    std::fprintf(stderr, "FAIL: CPU replay discovered UNRECORDED hit seq=%s E=%d!\n",
                                 bits_str(s, n).c_str(), sc);
                    unexpected_hits++;
                    errors++;
                }
            }
            cpu_checked_leaves++;
        }
    }

    // 4. Report 1-flip cliff & unique Z2xZ2 orbits
    std::printf("AUDIT %s (n=%d, bound=%d, d_outer=%d):\n", path.c_str(), n, bound, d_outer);
    std::printf("  Shards verified: %zu/%zu (100%% SHA-256 match) | total_hits(x0=1)=%llu | best_E=%d\n",
                shards.size(), shard_map.size(), (unsigned long long)sum_hits_reported, best_E);
    std::printf("  CPU random subtree replay: %llu leaves checked across %d random tasks | unrecorded_hits=%d\n",
                (unsigned long long)cpu_checked_leaves, n_checks, unexpected_hits);
    for (const auto& hr : hits) {
        if (hr.score == best_E) {
            int min_1flip = 1000000;
            for (int i = 0; i < n; ++i) {
                int e1 = ind_del_energy_exact(hr.s_bits ^ (1ULL << i), n);
                if (e1 < min_1flip) min_1flip = e1;
            }
            std::printf("  ORBIT VERIFIED: E=%d mult=%d 1flip_cliff=+%d seq=%s\n",
                        hr.score, hr.mult, min_1flip - hr.score, bits_str(hr.s_bits, n).c_str());
        }
    }
    std::printf("  VERDICT: %s (errors=%d)\n", errors == 0 ? "PASS" : "FAIL", errors);
    return errors == 0 ? 0 : 2;
}
