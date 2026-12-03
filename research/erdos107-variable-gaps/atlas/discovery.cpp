// Enumerate integer height witnesses for orientation masks on six fixed columns.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using Row = std::array<int, 4>;
using Heights = std::array<long long, 4>;

long long determinant3(const Row& a, const Row& b, const Row& c, int i, int j, int k) {
    return 1LL*a[i]*(b[j]*c[k]-b[k]*c[j])
         - 1LL*a[j]*(b[i]*c[k]-b[k]*c[i])
         + 1LL*a[k]*(b[i]*c[j]-b[j]*c[i]);
}

Heights cofactors(const Row& a, const Row& b, const Row& c) {
    return {determinant3(a,b,c,1,2,3), -determinant3(a,b,c,0,2,3),
            determinant3(a,b,c,0,1,3), -determinant3(a,b,c,0,1,2)};
}

long long dot(const Row& row, const Heights& heights) {
    long long sum = 0;
    for (int i = 0; i < 4; ++i) sum += row[i]*heights[i];
    return sum;
}

std::vector<Row> areaRows(const std::array<int,6>& x) {
    std::vector<Row> rows;
    for (int a = 0; a < 6; ++a)
        for (int b = a + 1; b < 6; ++b)
            for (int c = b + 1; c < 6; ++c) {
                std::array<int,6> row{};
                row[a] = x[c] - x[b];
                row[b] = x[a] - x[c];
                row[c] = x[b] - x[a];
                rows.push_back({row[1], row[2], row[3], row[4]});
            }
    return rows;
}

void record(int mask, Heights heights, std::vector<long long>& best) {
    long long divisor = 0;
    for (auto h : heights) divisor = std::gcd(divisor, std::abs(h));
    if (!divisor) return;
    long long radius = 0;
    for (auto& h : heights) {
        h /= divisor;
        radius = std::max(radius, std::abs(h));
    }
    if (best[mask] && radius >= best[mask]) return;
    best[mask] = radius;
    std::cout << mask;
    for (auto h : heights) std::cout << ' ' << h;
    std::cout << '\n';
}

void testBasis(const std::vector<Row>& rows, int i, int j, int k, int l,
               std::vector<long long>& best) {
    const auto a = cofactors(rows[j], rows[k], rows[l]);
    if (dot(rows[i], a) == 0) return;
    const auto b = cofactors(rows[i], rows[k], rows[l]);
    const auto c = cofactors(rows[i], rows[j], rows[l]);
    const auto d = cofactors(rows[i], rows[j], rows[k]);
    // Testing the opposite of each height vector accounts for the first free sign.
    for (int signs = 0; signs < 8; ++signs) {
        Heights heights{};
        for (int h = 0; h < 4; ++h)
            heights[h] = a[h] + ((signs & 1) ? b[h] : -b[h])
                              + ((signs & 2) ? c[h] : -c[h])
                              + ((signs & 4) ? d[h] : -d[h]);
        int mask = 0;
        bool degenerate = false;
        for (int bit = 0; bit < 20; ++bit) {
            const auto area = dot(rows[bit], heights);
            if (area == 0) {
                degenerate = true;
                break;
            }
            if (area > 0) mask |= 1 << bit;
        }
        if (degenerate) continue;
        record(mask, heights, best);
        for (auto& h : heights) h = -h;
        record(((1 << 20) - 1) ^ mask, heights, best);
    }
}

int main(int argc, char** argv) {
    if (argc != 7) {
        std::cerr << "Supply six increasing integer columns between zero and 100.\n";
        return 1;
    }
    std::array<int, 6> x;
    for (int i = 0; i < 6; ++i) {
        x[i] = std::atoi(argv[i + 1]);
        if (x[i] < 0 || x[i] > 100 || (i && x[i] <= x[i-1])) return 2;
    }
    const auto rows = areaRows(x);
    std::vector<long long> best(1 << 20);
    for (int i = 0; i < 20; ++i)
        for (int j = i + 1; j < 20; ++j)
            for (int k = j + 1; k < 20; ++k)
                for (int l = k + 1; l < 20; ++l)
                    testBasis(rows, i, j, k, l, best);
}
