# The remaining asymmetric branch of the 16-point central-false reduction

The exact H3 of fastnormal1’s reduction #113147 considers a Boolean orientation on increasing triples of 16 ordered vertices. The two central consecutive triples are false. The adjacent signs differ, and each of the two specified outer signs agrees with the adjacent sign on the opposite side. The conclusion is the registered disjunction of four cup, cap and joined-chain configurations.

Reversing the order via `Fin.rev` exchanges the two adjacent signs. It preserves all three alternatives defining a valid four-point packet. Reversing the ordered witnesses transports each of the four conclusion alternatives back to the original ordering. It suffices to check the orientation with signs F, F, F, T, T, F on (6,7,8), (7,8,9), (5,6,7), (8,9,10), (4,5,6), (9,10,11), respectively.

The candidate contains a positive resolution derivation for this orientation. After final trimming it uses 7,118 semantically justified premises and 5,687 derived clauses. There are 107,391 binary resolution steps. The proof file includes the complete data and checks the empty clause. Its SHA-256 is e1d4a13686f7e0fde44957b9408d517f30cb91c2dd51367b9c5b4441afda48c4.

All eight one-vertex deletions that preserve the six anchors yield satisfiable SAT instances on 15 vertices. This limits attempts to prove the branch by simply discarding a vertex. The tests concern abstract Boolean orientations.

The clause encoding and kernel resolution checker draw on i-kacba (#106479), AlexZander-666 (#182852), and attaboy11’s previous 16-point certificates. Fastnormal1 registered the branch and identified the order reflection. This proof certifies one finite step of Erdős #107.
