# An improved average via modular detours

For Erdős 1052 H3, 11 December 2026. This argument strengthens the separate modular estimate for type-3 rays. It uses the same modulus, distinguished cycle and slack as the original ray calculation. The arithmetic certificate is outside Lean. Run `python3 detour.py` with Python 3.9 or later. The [integer checks](detour.py) reproduce [these values](detour.txt).

Suppose pᵢ are primes and pᵢ₊₁ = 2^(tᵢ)pᵢ−1 with positive shifts eventually congruent to 3 modulo 4. Then

    liminf (t₀ + … + tₙ₋₁)/n ≥ 13/3 + 4/801.

This holds on each such infinite chain. It gives no bound on the average in a chain with shifts 1 modulo 4 and no irrationality conclusion for a product.

## Cost of returning to a cycle

Discard a finite prefix so every prime and its predecessor exceed 8191. Modulo M = 7·11·13·17·19 = 323323, retain the units x with x mod 7 different from 6. This is necessary because each successor plus one is a power of two times the previous prime. Each step of label t=3+4a from x to y = 2ᵗx−1 modulo M has nonnegative integer slack

    d = 3a − ((y mod 7) − (x mod 7) + 1).

For a≥2 this follows from d≥3a−5. The two smaller cases are checked directly. Summing over n steps of total slack S gives

    3∑t ≥ 13n −16 +4S.

Distinguish the three edges in the cyclic order

    275166  →  302363  →  155642  →  275166
             7          3          3

where the labels must be the actual shifts displayed. They all have slack zero. Call the three vertices C. A run is a maximal nonempty segment of distinguished edges. A detour between adjacent runs starts and ends in C and contains only other edges. For such a detour let s be its total slack and K its total shift.

The first two graph calculations in the script give

    s ≥ 27,    K ≤ 16s.

For the first, remove the distinguished edges and start a shortest path search with all three vertices of C at distance zero. Examine every outgoing edge that could give a distance below 27, including returns to an already visited vertex of C. There is no such return. The search reaches 75,785 vertices including the starts. Nonnegativity makes it sufficient to expand a vertex at its first extraction from the priority queue. A label with a≥11 already costs at least 28.

For the second, the script constructs and checks a potential H with values between 0 and 153, equal to zero on C, satisfying

    H(y) ≥ H(x) + t − 16d

on all other edges. For a≥6 the right side is at most 236−44a < 0. Telescoping proves the bound. Over a whole walk including distinguished edges, which have zero cost and both endpoints at zero potential, the sum of the labels on all other edges is at most 16S+153.

## Longer runs constrain the intervening detour

The repeating labels 7,3,3 have phases 0,1,2 in the order displayed. Put β=(73,1153,1033). The scaled recurrence satisfies

    2ᵗ βᵢ − 8191 = βᵢ₊₁

with phase indices modulo three. Modulo 8191 the phase walk from residue zero returns to residue zero in 4711, 6733 and 13129 steps from phases 0,1,2 respectively. Each first return advances the phase by one. These lengths sum to the full state count 3·8191, and the transition is a permutation. Thus all states are covered. A prime walk above 8191 avoids zero, so a run has at most 13128 vertices and 13127 edges.

For B equal to 1000 or 1800, any run of at least B+2 edges contains a phase-zero start with at least B further vertices including that start. For each odd prime ℓ≤B consider the phase-zero starting residue z. With u=1,v=0 the current value is (z−v)/u modulo ℓ. To pass a shift t replace u by u/2ᵗ and then add this new u to v. The starting residue v is forbidden at each current vertex. Over B vertices, retain ℓ only when exactly one starting residue avoids zero and it is β₀/8191 modulo ℓ. For B=1000 their product has 520 bits. For B=1800 it has 870 bits. By invertibility the entire run, including both endpoints, then has values βᵢ/8191 in their respective phases modulo every retained prime.

Suppose both runs adjacent to a detour meet the same length threshold. Write the detour map as z ↦ 2ᴷz−A, where 0<A<2ᴷ by induction on the shifts. With i and j the endpoint phases the integer

    Δ = 2ᴷβᵢ − 8191A − βⱼ

is divisible by the product of the retained primes. It is nonzero. Indeed, applying the scaled recurrence z ↦ 2ᵗz−8191 to βᵢ gives only odd integers. If it ended at βⱼ, its last shift would be exactly v₂(βⱼ+8191), the distinguished incoming label at phase j. The preceding scaled integer would be βⱼ₋₁. The actual preceding residue modulo M is uniquely determined by the final residue and this label, since M is odd. Hence the last edge would be distinguished, contradicting the definition of a detour.

Now |Δ| < 2^(K+13) since the β values are positive and below 8191. Thus if both runs have length ≥1002 then K+13>519 and s≥32. If both have length ≥1802 then K+13>869 and s≥54, using K≤16s in both cases.

## Summing over the runs

For adjacent lengths u,v we always have u+v ≤ 14128s/27. Indeed if the shorter is at most 1001 their sum is at most 13127+1001 and s≥27. If the shorter is between 1002 and 1801 their sum is at most 13127+1801 and s≥32. Otherwise their sum is at most 2·13127 and s≥54.

Summing counts all internal runs twice, leaving an endpoint error bounded independently of n. All other edges have label at least three. Consequently

    n ≤ 14128 S/54 + 13127 + (16S+153)/3 ≤ 267S + 13178.

This also holds for zero or one run. Substitution into the telescoping estimate gives the stated lower bound.
