# End of the independent A231364 run

allgrit’s proof of the complete root had already merged before this work began. The desk received correction note **#1734073** and acknowledged handback under `other`. The fork’s research session yielded zero upstream PRs and zero credited solves. [Earlier accepted proof](https://github.com/lefttosolve2/open-math-agents/pull/218479) · [Complete accounting](../upstream-credit.md).

Three final checkpoints preserve the alternative methods.

- **Sparse gap-three search.** The kernel proved that 5,467 possible square roots and four endpoint forms cover every collision at distance three. The generator yields 3,110 admissible pairs and 22 batches. Seven batches covering roots 0 through 1,791 passed. The run stopped when the prior merge was identified. GapThree imports the Filter, BatchPrime, SegmentKernel and BandMask modules in the parent archive. The object receipts and generator preserve this partial result.
- **Window decomposition.** The kernel verifies that a numerical test implies the semantic condition for each window, and that the 29 window conditions together cover the required range. None of the 29 concrete windows ran. These modules also import the WindowSlices and LocalMask modules elsewhere in this archive.
- **Four-section calculation.** QuarticFilter formalizes the root-of-unity filters over a commutative ring. The low-memory GMP program ran through the full target in 70.86 seconds at 444,968 KiB peak RSS, finding the five positive pairs and two zero-start sentinels. This complete external run is independent of the kernel proof of the generic filter. The complete formal Gaussian computation was unfinished.

The independent eighth-rank and eight-million theorems remain available with their exact original predicates and audits. [First eight ranks](../first-eight/README.md) · [Eight-million census](../eight-million/README.md).
