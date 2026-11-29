# Exact distances for four clockwise Hanoi pegs

Number the pegs 0 through 3 clockwise. Disk index 0 is the smallest. A word such as `232323223232` lists peg numbers from the smallest disk to the largest. For that 12-disk word, the directed distance from the full tower on peg 0 is **1,833**.

## Four gate matrices

For a bit word \(u\) on \(m\) disks, let \(G_p(u)\) put each 0-bit disk on peg \(p+2\) and each 1-bit disk on \(p+3\), modulo 4. These are precisely the small-disk configurations that allow a larger disk to move from \(p\) to \(p+1\). Write \(P_r(m)[u,v]\) for the directed distance from \(G_0(u)\) to \(G_r(v)\). Rotation of all four pegs preserves directed moves, so four matrices describe all ordered pairs of gates.

In a shortest path the largest disk moves exactly its forward cyclic displacement. If it makes at least four extra moves, erase four consecutive moves of that disk from its move sequence while retaining every intervening smaller move. The peg of the largest disk never restricts a smaller move. After the fourth erased move the largest disk is once more at the same peg, giving a shorter path with the same endpoints.

Let \(i,j\) be the largest bits of \(u,v\) and put \(d=(r+j-i)\bmod 4\) in \(\{0,1,2,3\}\). Let \(\otimes\) denote min-plus matrix multiplication, so \((A\otimes B)_{uv}=\min_w(A_{uw}+B_{wv})\). Each quadrant of \(P_r(m)\) is determined by matrices for \(m-1\) disks.

* For \(d=0\), the quadrant equals \(P_r(m-1)\).
* For \(d>0\), the quadrant equals \(d+P_{2+i}(m-1)\otimes P_1(m-1)^{\otimes(d-1)}\otimes P_{3-j}(m-1)\). The scalar adds to every entry.
* All four zero-disk matrices consist of a single 0.

Indeed, the largest disk begins at \(s=2+i\) and ends at \(e=r+2+j\). Its successive moves require gates \(G_s,G_{s+1},\ldots,G_{s+d-1}\). Each intermediate pair of gates is one clockwise step apart. The final move leaves a relative displacement of \(r-(s+d-1)\equiv3-j\) from its gate to the target gate. Projecting a path onto smaller disks between these moves gives the lower bound. Concatenating optimal smaller-disk paths for minimizing intermediate words, with each prescribed largest move between them, attains it.

The distance from the full corner on peg 0 to the mixed word \(G_0(v)\) is the entry \(P_2(m)[0,v]\). Here the corner is \(G_2(0)\), and rotation by two pegs puts its gate at 0.

## Keeping only states where a larger disk moves

For an \(n\)-disk search choose \(m\) small disks and retain each larger-disk placement \(B\). At the moment immediately after a larger disk moves from \(p\), its small disks form a word \(G_p(u)\). Thus a search vertex is \((B,p,u)\). For each legal larger-disk move from \(q\) to \(q+1\) in \(B\), giving \(B'\), and each word \(v\), add the directed edge

\[
(B,p,u)\longrightarrow (B',q,v) \quad\text{of cost}\quad P_{q-p}(m)[u,v]+1.
\]

At the beginning, the first larger move can only be the smallest of those disks from peg 0 to peg 1. The initial cost for word \(v\) is the small corner-to-\(G_0(v)\) distance plus one. If all larger disks already agree with the target initially, the exact answer is just the small-disk distance. At a final vertex with the desired larger placement, the remaining cost is the small-disk distance to the requested final configuration.

Split any original path at its larger-disk moves. Projecting each interval gives the lower bound represented by these edges. Every shortest small-disk interval between successive gates lifts with the larger disks stationary, so any compressed path expands into legal moves of the stated cost. In a single-target query the sum of independent exact small- and large-block distances to the target is a consistent A* heuristic. Once the highest disks agree with the target they can all be frozen by projecting them out of the remaining path.

With \(Q=2^m\), the four gate matrices take \(O(Q^2)\) storage and \(O(Q^3)\) time to build by the displayed recurrence. The remaining graph has at most \(4\cdot4^{n-m}Q\) vertices, each with at most \(4Q\) outgoing edges. The indexed heap holds each frontier vertex once. Choosing \(m\) near \(2n/3\) gives \(O(2^{4n/3})\) total storage and \(O(n4^n)\) worst-case time. The ordinary configuration graph has \(4^n\) vertices. Timings depend on the selected split and the queried target.

## Reproduce

```sh
c++ -O3 -std=c++20 -march=native -Wall -Wextra portal.cpp -o portal
python3 verify.py ./portal
./portal 8 --validate-matrix
echo 232323223232 | ./portal 7
./portal 8 --all-gates 14
```

The independent Python verifier compares every configuration at 3 through 6 disks, and all six choices of two pegs at 7 disks, totalling 6,200 directed distances. It also compares the complete batch gate vectors for 4 through 7 disks. The matrix test checks all 262,144 entries at 8 disks against ordinary uncompressed searches. In batch mode, `--rows` adds the complete gate distance table in ascending bit-word order.

The A338024 recurrence is attributed to Paul Zimmermann, who also supplied a base-four search program. The use of complementary words for the adjacent transfer follows the team's previously checked first-largest-move formula. Published whole-tower distances provide further reference values. [OEIS A338024](https://oeis.org/A338024) · [Zimmermann’s program](https://oeis.org/A292764/a292764.txt)
