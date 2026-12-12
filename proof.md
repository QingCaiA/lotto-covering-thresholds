# Three hits in an even draw

[中文概要与实例](README.md) · [One more block for large k](extension.md)

## Result

For integers $r\ge2$, $k\ge3$ and $v\ge\max(k,2r)$, let $C(v,k,3,2r)$ be the least number of $k$-subsets of a $v$-set such that every $2r$-subset meets one of them in at least three points. Call the $k$-subsets **blocks** and a $2r$-subset a **draw**. A draw that meets every block at most twice is **bad**.

**Theorem 1.** For $1\le b\le r+2$, a covering by at most $b$ blocks exists if and only if $v\le F_b(k,r)$, where

$$
F_b(k,r)=
\begin{cases}
 b(k-2)+2r-1 & 1\le b\le r-1,\\
 (r-1)k+1 & b=r,\\
 (r-2)k+\lfloor(3k+1)/2\rfloor & b=r+1,\\
 (r-2)k+\lfloor(5k+1)/3\rfloor & b=r+2.
\end{cases}
$$

In particular $F_{r-1}=F_r$, so the minimum cannot equal $r$. For six-point draws the last two thresholds are $\lfloor(5k+1)/2\rfloor$ and $\lfloor(8k+1)/3\rfloor$. Thus five blocks of size 11 work up to 29 points and fail from 30 onwards. The [next construction](extension.md) gives six blocks through 31 points.

The main point is the upper limit on the universe size for $r+2$ blocks. The proof includes the smaller budgets to make the exact-value intervals self-contained. All impossibility arguments allow arbitrary overlaps.

## 1. Reductions

We may repeat blocks to reach the stated budget. Conversely, deleting duplicate blocks preserves coverage. Restricting to any smaller universe of size at least $\max(k,2r)$ and padding the restricted blocks to size $k$ preserves coverage. This lets us construct at the claimed endpoint and disprove existence one point beyond it.

**Removing unused points.** When $bk\ge v$, a covering can be chosen to use every point [1]. Indeed, replace one occurrence of a repeated point $x$ by an unused point $y$. Any newly bad draw would have to contain $x$ and omit $y$. Exchange $x$ for $y$ in that draw and apply the original covering. The three hits avoid $y$, so they survive the change and belong to the purportedly bad draw. Repeating the exchange eliminates unused points.

Write $d(x)$ for the number of blocks containing $x$. Call $x$ **private** if $d(x)=1$. With all points used, the number $p$ of private points satisfies

$$
p\ge 2v-bk, \qquad
p-(2v-bk)=\sum_{d(x)\ge3}(d(x)-2).
\tag{1}
$$

**Removing a block.** Suppose a block has two private points. Append these to any $2r-2$ points outside it. Only another block can cover the draw and it must take all three hits outside the removed block. Whenever $v-k\ge\max(k,2r-2)$ and $r\ge3$, restriction and padding give a covering on $v-k$ points by $b-1$ blocks for draws of size $2r-2$. This is the private-point reduction used in [2,3].

For constructions we can go in the opposite direction. Adjoin $r-2$ disjoint new blocks on fresh points to a covering for draws of size four. If no new block has three hits, at least four points of the draw lie in the original universe.

## 2. Constructions

For $b\le r-1$, take $b$ disjoint blocks and $2r-1-2b$ unused points. A bad draw could contain at most $2r-1$ points. This also attains $F_r$ using $r-1$ blocks.

For $b=r+1$ or $r+2$, it suffices to give three or four blocks for a draw of size four. A type such as $134$ denotes a point belonging to exactly blocks 1, 3 and 4. Create distinct points of the specified types and pad any short blocks afterwards. Padding can only increase intersections.

**Three blocks.** Let $k=2q+t$ with $t\in\{0,1\}$. Use $q,q,q+t,t$ points of types $12,13,23,1$ respectively. Each block has size $k$ and the total is $\lfloor(3k+1)/2\rfloor$. Any four points have at least seven incidences, more than the six allowed by a bad draw.

**Four blocks.** Write $k=3q+t$ and use the following multiplicities.

| $t$ | $12$ | $13$ | $14$ | $23$ | $234$ |
|---:|---:|---:|---:|---:|---:|
| 0 | $q$ | $q$ | $q$ | 0 | $2q$ |
| 1 | $q$ | $q$ | $q+1$ | 1 | $2q$ |
| 2 | $q$ | $q+1$ | $q+1$ | 0 | $2q+1$ |

The row totals are $\lfloor(5k+1)/3\rfloor$, and each block has at most $k$ points. A bad draw of size four would have at most eight incidences, so all four points would have degree two. At most one such point avoids block 1. This rules out a bad draw.

## 3. Excluding larger universes through $r+1$ blocks

For $b\le r-1$, mark $k-2$ points in each block. Their union has size at most $b(k-2)$. At $F_b+1$ there are at least $2r$ unmarked points and any $2r$ of them form a bad draw.

For $b=r$, begin at $r=2$ and $v=k+2$. The union of the two block complements has size at most four. Extend it to a four-point draw, which then misses at least two positions in each block. For $r\ge3$, at $v=(r-1)k+2$ equation (1) gives $p\ge(r-2)k+4>r$. A block has two private points. Removing it yields precisely the forbidden instance for $r-1$.

For $b=r+1$ begin at $r=2$ and $n=\lfloor(3k+1)/2\rfloor+1$. There are at least two private points by (1). If both are in block $A$, add two outsiders of $A$. If they are in different blocks $A,B$, add a point outside $A$ followed by a point outside $B$, keeping the four points distinct. This is possible since $n-k\ge3$ and the private point in $B$ is inside $B$. Either way the draw is bad.

For $r\ge3$ at $F_{r+1}+1$, the bound $p\ge(r-2)k+2>r+1$ again allows removal of a block. This proves the claim by induction.

## 4. Four blocks and a draw of size four

Set $n=\lfloor(5k+1)/3\rfloor+1$ and assume four blocks $A,B,C,D$ cover $n$ points. Use the normalization in Section 1. We have $n\le2k$, $n-k\ge3$ and $3n\ge5k+2$.

**No point is private.** Suppose $x$ is private in $A$. Take any distinct $y,z$ outside $A$. At least two of $B,C,D$ must contain both $y,z$. Otherwise choose a fourth point outside the only possible common block, or any fourth point if there is none. When a common block exists it contains $y,z$ and has at least three outsiders, so the fourth point can avoid $x$. The resulting draw is bad.

Every outsider of $A$ therefore has degree at least two. If one has degree two, both of its blocks must contain every outsider. Together these blocks cover at most $2(2k-n)<k-1$ points in $A$, where the strict inequality follows from $3n\ge5k+2$ and $k\ge3$. Choose a point in $A$ different from $x$ missing both blocks. Take it with $x$, the degree-two outsider and another outsider to obtain a bad draw.

In the remaining case all outsiders belong to $B,C,D$. The number of private points of $A$ is at least $k-3(2k-n)=3n-5k\ge2$. Two of these plus two outsiders form a bad draw.

**Degree-two points.** Let $e$ count these points. The incidence count $4k\ge 2e+3(n-e)$ gives $e\ge3n-4k\ge k+2$. Form a multigraph on the four block labels, one edge per degree-two point.

Of the three perfect matchings of the complete graph on four vertices, at most one can be present in the support. Two would supply four distinct points meeting each block exactly twice. Within a present matching, both edge types cannot occur twice or more, for the same reason. Hence removing at most one edge leaves pairwise intersecting edges.

Those edges lie in a star or a triangle. Indeed two distinct intersecting edges $ij,ih$ force any edge avoiding $i$ to be $jh$, which then confines the family to the triangle. A star has at most $k$ edges counting multiplicity. A triangle avoids one block and therefore has at most $n-k\le k$ edges. Thus $e\le k+1$, a contradiction.

## 5. Five blocks and a draw of size six

Put $v=k+\lfloor(5k+1)/3\rfloor+1$. Suppose five blocks suffice. Normalize and use (1) to get $p\ge2v-5k\ge3$. A block with two private points would reduce to Section 4. We may therefore assume the private points lie in different blocks.

**Five private points.** Add any sixth point to get a bad draw.

**Four private points.** Consider only the four labels bearing private points. On the other $v-4$ points there are $4(k-1)$ incidences with these labels. Since $v-4>2(k-1)$, some nonprivate point uses at most one of the four labels. Add it to the private points. If it uses one such label, choose a second nonprivate point avoiding that label, possible since $v-4>k-1$. Otherwise choose any other nonprivate point. The fifth block can meet only the two added points. This draw is bad.

**Three private points.** Equation (1) implies $2v-5k=3$ and all other points have degree two. Regard them as edges on the block labels. Let $U$ be the three labels with private points and $V$ the two others. Write $a$ and $c$ for the edge counts internal to $U$ and $V$, respectively, with multiplicity. Subtracting the sums of degrees gives

$$
2(a-c)=3(k-1)-2k=k-3.
$$

If $c\ge2$, choose two edges in $V$ and one in $U$. These three points plus the three private points form a bad draw. If $c\le1$, then $a\le(k-1)/2<k-1$. Each label in $U$ therefore has a cross edge and both labels in $V$ have cross edges as well. Choose one cross edge at each label in $U$, making sure both labels in $V$ occur. If initially only one occurs, switch a single choice. Adding the three private points gives a bad draw again.

## 6. At most $r+2$ blocks for every larger even draw

At $v=F_{r+2}(k,r)+1$ the lower bound $2v-(r+2)k$ increases by $k$ each time $r$ increases by one. It is at least 3 at $r=3$, hence at least 6 at $r=4$. For $r=4$ and $k\ge4$ it is at least 7, and for every $r\ge5$ it exceeds $r+2$. In all these cases removing a block with two private points gives the preceding forbidden instance.

The only exception to this count is $r=4,k=3$, with six blocks on 12 points. If no block has two private points, exactly six points are private, one per block. Equation (1) makes the remaining six points edges of a 2-regular multigraph on six labels. Any edge meets at most three edges including itself, so a disjoint edge exists. The six private points and these two edges make a bad eight-point draw. This completes Theorem 1.

## Context and attribution

1. P. C. Li and G. H. J. van Rees, [Lower Bounds on Lotto Designs](https://www.researchgate.net/publication/250329694_Lower_Bounds_on_Lotto_Designs), *Congressus Numerantium* 141 (1999), 5–30. See Lemma 4.2 for normalization and Theorems 4.6, 4.8 and 4.9 for related cases. Their parameter order is $L(v,k,2r,3)$.
2. willynilsson with ChatGPT, [Cairn Commons C-88](https://cairn-commons.com/claims/C-88), 1 December 2026, CC BY 4.0. This establishes the four-block threshold for six-point draws and a five-block range through $\lfloor8k/3\rfloor$, explicitly leaving the full five-block classification outside its scope.
3. willynilsson with ChatGPT, [Cairn Commons C-89](https://cairn-commons.com/claims/C-89), 1 December 2026, CC BY 4.0. This settles $(25,9,3,6)$ by reducing to four blocks and using a computational certificate. Sections 1 and 5 adapt that reduction. Here the four-block obstruction is proved combinatorially for every $k$ and the reduction extends to every even draw size at least four.

See [the project overview](README.md) for computational checks, provenance and limitations. No part of this proof assumes that a published bounds table is complete.
