# Audit of the six-supplier exclusion

11 December 2026 · Mathematical and source review outside Lean

I checked the pruning logic in the prefix and continuation programs and the saved prefix list. I did not repeat the full continuation computation. The conclusion requires a run through all 37,147 prefixes with assertions enabled and no resource guard reached.

Assume the support equation with distinct primes above three, a ≥ 111, e ≥ 239 and v₃(1+2ᵃ) ≤ 3. The following argument does not require a parity assumption on e.

## Prefix

The suppliers together contribute at least 236 powers of three. With at most six suppliers one contributes at least 40. Reserve a supplier of maximum valuation. Its path has gain at most C(3⁴⁰−1). It is above 1000, so at most five other suppliers can appear in the prefix.

Draw an edge from the largest child of every nonsupplier that has a child. Suppliers start paths regardless of their children. Each child is consumed at most once. At a cut the missing gain is covered by paths from later suppliers, later Mersenne starts and continuations from unused primes. Whenever a nonsupplier with an old largest child is added, every child is old and available. The Python continuation test even admits other children above the cut. Its first untested candidate gives a safe bound on all larger continuations because B decreases. Unchosen supplier slots can be filled with the smallest remaining possible labels or padded by the cutoff plus one. The spare gains are all above one.

The saved list has SHA-256 `00d37ec2aa0711ea8e58aee04e14b951db11986d7e47e96810e833332d0a428e`. I checked separately that the rows are distinct, sorted and prime, that every required child is present and consumed at most once, and that every prefix gain is strictly below two. There are 102, 2898 and 34147 rows with three, four and five suppliers respectively.

## The giant and the cutoff

Three small suppliers consume at most 18 powers of three. The other at most three suppliers must contribute at least 218, so the maximum valuation is at least 73. Its prime is at least 3⁷³−1. At scale H = hi+1 ≤ 2¹⁰⁸ the inverse deficit from both external factors and the reserved path is at most

    H · (1/(2¹¹¹+1) + 1/(3²³⁹+1) + 3/(2·3⁷³)) < 1/4.

The last term follows from 1−1/C(p) = 3/(2(p+1)). Mersenne starts with successor at least H have distinct odd exponents, so their combined scaled deficit is at most 2·(1+1/4+1/16+…) = 8/3. The constant four in the continuation budget pays for both these Mersennes and the three preceding contributions together.

Let f be the number of free primes, s the ordinary slack, and D/A the required inverse deficit. The code uses K=3f+7+3s and hi=floor(KA/D). Thus H·D/A>K. If there is no later vertex with successor at most hi, the scaled deficit is at most 2f+4+2s, impossible. For the actual next successor x the inequality D/A>1/x is strict because both external gains exceed one. Hence lo=floor(A/D)+1, further increased to enforce strict order, is safe.

## Descending candidate scan

At a fixed possible first successor x, the scan has already considered every candidate between x and hi. The gain of a path beginning at successor u has inverse deficit at most 2/u. A nonsupplier continuation from an old free prime uses only old children by the largest-child rule. Its mask therefore appeared in the scan, and charging the maximum to its highest bit is safe because a child can be used only once. Mersenne starts within the scanned interval are added individually.

Each ordinary supplier with no new child is covered by the running supplier maximum. If one uses a new child p, then p≥x−1 and the successor is at least 6p≥5x. The extra bound obtained by rounding the current path cost divided by five upward covers it. Applying the larger bound to all s slots is safe even when some slots are unused. The scan rounds every upper cost upward at scale 4096. A bound at most K·4096 contradicts the strict deficit inequality above.

## Arithmetic checks

For the active mode, A equals twice the product of the free labels after cancellation. Thus every selected subset product divides A. Even a surviving pseudoprime is treated as a formal label. The modulus-three parity rule enumerates every possible uncharged shift. Every charged multiplier is an even number times a positive power of three with the remaining factors in the selected subset.

The high cutoff assertion bounds hi below 2¹⁰⁸, leaving room for intermediate shifts and the scaled numerator in 128 bits. The quotient fits in 64 bits because (hi+1)/lo ≤ K ≤ 199. Each maximum is updated only by its increase. The Mersenne terms occur at most once per exponent below the cutoff. Thus the running total is safely within 64 bits. At most 62 free labels enter a subset mask, and the highest-bit operation is called only for nonzero masks. Fermat failures against bases smaller than every candidate cannot discard a prime.

## Addendum on fast.cpp and the three fixed odd cases

The preceding scan argument describes the original bound, which the fixed odd continuation retains. I also reviewed the tighter replacement in `fast.cpp`. I did not run the heavy continuation jobs.

For a selected start p=x−1, a supplier path has deficit at most 3/(2x). For a nonsupplier the next step is at least 2p−1. If this is composite, the next admissible multiplier is at least eight, and g(p)B(8p−1) has deficit 5/(4x). If the first doubling survives but the second fails, put q=2p−1. The bound g(p)g(q)B(8q−1) has deficit 13/(8x). Skipping the first doubling only reduces the bound. Thus the factors 3/4, 5/8 and 13/16 applied to the rounded 2/x cost are safe with upward rounding.

For the selected candidate, `avail` adds that path once and removes the per-child maxima for **all** consumed old children. None can independently continue to another parent. The remaining supplier slots use the previous maximum or the rounded cost divided by five, whichever is larger. Only after this estimate is formed does the program update its maxima for smaller candidates. The cache stores only 10⁷ ≤ p < 2⁶³. It compares all 63 key bits and uses the high bit only for the result. A collision causes a new test. Both doubling arguments fit below 2¹¹⁰. Using two Fermat bases instead of four cannot remove a genuine prime.

For e=11,13,19 I replayed the forced-closure verifier. The exact initial gains including g(3ᵉ) are 8192/6561, 32768/19683 and 8388608/4782969 respectively. The odd search removes the entire forced packet and deducts its suppliers and valuations. A remaining valuation above three with no supplier slots is impossible by the source bound. Otherwise the lesser of the remaining slots and valuation is a valid upper count of future suppliers. I checked these deductions on all 142 saved rows. There are 106 rows at e=11 and 36 at e=13, none at e=19. In the C++ continuation the initial gain already includes the ternary source. The only omitted external factor is g(2ᵃ), and there is no reserved giant. Allowing extra vertices after the cutoff without checking conflicts with removed large labels only enlarges the search.
