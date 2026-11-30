# Independent kernel replay of the 121 endpoint

This replay proves the exact registered implication by importing three additional cases and the already checked 106-blue, 102-red case. Its exported theorem is `OMA.W315FirstRed.WholeEndpoint121.certified`. The single-file candidate on the fork instead uses a smaller packed tree and can be checked on its own.

Use the upstream Lean 4.33.1 project with the formal-conjectures pin from the catalog. The four original reduction modules and their SHA-256 hashes appear in [the parent manifest](../parents.json). minimumnz proposed the four-way split in [PR #149742](https://github.com/lefttosolve2/open-math-agents/pull/149742). The split's source is fixed at [commit ed067dda](https://github.com/minimumnz/open-math-agents/blob/ed067dda879bb43cb40ba52b988d8cb0cc93c78d/reductions/Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H2.R1.lean). Place and compile it as `OMAReductions/R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1.lean`. Copy [the entire checked third case](../small-case.lean) into the build directory as `AcceptedH3.lean` and compile it to `AcceptedH3.olean`. All commands below assume that the build directory and required parent libraries are on Lean's module search path.

Generate the other three input trees alongside this README using the [C++ generator](../search.cpp). Run `./search 1 H1.tree 50000000`, and repeat with 2 and 4 in place of 1. Verify the tree hashes against `tree-hashes.json`. Then run `python3 generate.py /path/to/build`. The generator checks the SHA-256 of each of the 80 resulting Lean files. Compile the modules in the order in the emitted `modules.txt`, from the build directory.

```sh
while read -r module; do
  lean -j1 -DElab.async=false -o "$module.olean" "$module.lean" || exit 1
done < modules.txt
```

The 76 initial modules cover disjoint subtrees and can also be compiled independently. Three modules then assemble the 106-red/132-red, 106-red/132-blue and 106-blue/102-blue cases. The final theorem imports these, reuses the complete third case, and applies the proved bridge for the 121 endpoint. [Single-file candidate and provenance](../README.md)
