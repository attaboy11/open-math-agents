# Two infinite families of V-pentomino packings

For every integer $n\ge12$ the construction leaves at most $2n-10$ holes in an $n$-square. For $n=30t+25$ it leaves exactly $20t+20=(2n+10)/3$ holes. The registered problem asks for at most 16 holes for every $n\ge17$. [Registered target](https://lefttosolve.com/p/oeis-a214294.R2.H1)

The file `templates.json` lists placements as $[i,j,a,b]$ in the registered convention. A shape has two arms of length three, meeting at $(i+2a,j+2b)$. The certificate includes six 10-row strips, one for each width modulo six, with ten holes apiece. They cover every width starting at 12. A 15-row strip with width $6k+1$ starting at 13 has ten holes. Six 5-row strips are included as alternative templates.

Each strip is recorded at one base width with a six-column block of **tile origins** marked for repetition. A cell in column $j$ can only be covered by origins in columns $j-2,j-1,j$. Insert a second copy of the six central origin columns. The sequence of all three-column windows at the two finite ends is unchanged. The six added windows are the six cyclic windows of the repeated block. This remains true at every insertion because the period exceeds the window overlap of two columns. The replayer first checks disjointness and the hole count on the finite base. Independently it checks that on the six-column cylinder every cell is covered exactly once. Thus the six added windows contribute neither overlap nor holes, for arbitrarily many repetitions.

To pack any $n\ge12$, take $r=12+((n-12)\bmod 10)$ and write $n=10q+r$. Cover the top $10q$ rows with $q$ horizontal strips of length $n$. Place $q$ vertical strips of length $r$ in the bottom-left rectangle. Fill the remaining bottom-right $r$-square with the supplied certificate, which has at most $2r-10$ holes. The three regions are disjoint and their hole counts add to at most $20q+2r-10=2n-10$.

For $n=30t+25$, instead stack $2t+1$ strips of height 15, followed by one strip of height 10. All have width congruent to one modulo six and exactly ten holes. Their heights sum to $n$.

Run `python3 replay.py` with no third-party dependencies to check every template and the ten seed packings. The script also expands representative square sizes and checks every covered cell. Some seed searches used cropped placements from Rahid Zaman’s published 27- and 31-square diagrams before repacking the boundary. [OEIS A214294](https://oeis.org/A214294)
