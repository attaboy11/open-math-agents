### A compressed-word bound for up to six runs

Consider a word on C and D. A factor contributes its signature (x,t), with 2x copies of C and t copies of D, if its halves have identical letter counts after deleting the central letter in odd length. In odd length that central letter must be D. Let N count distinct signatures of nonempty factors.

For a word of length n with at most six maximal constant runs, 2N ≥ n except when the word is D^a C^(2h+1) D^a, a,h ≥ 0. In the exceptional case N = a+h.

Here is a direct counting proof. Whenever a factor has exactly 2x copies of C, it suffices that its geometric midpoint lies between the xth and (x+1)st C, allowing the ends of the intervening gap. This guarantees that each half has x copies of C. It also guarantees that an odd center is D. Pure D contributes every length up to the longest D run. Pure C contributes every even length up to the longest C run.

With one C run, say D^a C^b D^e, these pure counts already give max(a,e)+floor(b/2). If b is odd there can be no mixed crossing because that would use all b copies of C. A mixed factor touching just one D run is impossible. Pure D alone is immediate.

For two C runs reverse to write D^a C^b D^c C^d D^e where b≥d>0 and c>0. Put M=max(a,c,e), U=min(a,c,e). In addition to M+floor(b/2) pure types, take C^x D^c C^x for 1≤x≤d. The factors C^d D^c C^d D^p for 1≤p≤U add U further distinct types because p≤c. Thus 2N−n ≥ (2M+2U−a−c−e) + d−1 ≥ 0.

If there are at least three C runs and at most six runs in all, write the word, possibly reversing, as D^a C^b D^c C^d D^e C^f, where only a can vanish. Set M=max(a,c,e), U=min(a,c,e), B=max(b,d,f), X=max(min(b,d),min(d,f)), r=min(b,d). Start with M+floor(B/2) pure signatures. For x from 1 to X take C^x D^c C^x for x≤r and C^x D^e C^x for x>r. For p from 1 to U append D^p to C^r D^c C^r if d≤b, or prepend D^p otherwise. These U extra types at x=r differ from all the chosen types. Their midpoints lie in the closed central D gap since p≤c.

If d<min(b,f), put m=min(b,f). For x=d+1 through m take C^u D^c C^d D^e C^v with (u,v)=(x,x−d) if c≥e and (u,v)=(x−d,x) otherwise. The midpoint lies within the first D gap if c≥e and the second otherwise. Thus we now have at least the second largest of b,d,f mixed signatures plus U. Write the second largest as L and the smallest as S. Then

    2N−n ≥ (2M+2U−a−c−e) + L−S−1.

The first bracket is at least U, so only the case a=0, c=e, L=S needs attention. Here U=0. One extra factor C^u D^c C^d D^c C^v is given by u=v=0 if d is even, (u,v)=(1,0) otherwise. Its midpoint splits C evenly and its D count 2c is new unless the previous crossing step already used that x. This cannot happen as x=ceil(d/2) ≤ d. The claim follows.

This is a bound for the compressed two-symbol formulation only. Applying it to a compression containing both types of equal pair, 00 and 11, would need a separate argument.
