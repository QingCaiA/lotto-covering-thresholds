# One more block for large block sizes

[Theorem 1 and notation](proof.md) · [Overview](README.md)

**Theorem 2.** Let $r\ge2$, $k\ge3$, and $v\ge\max(k,2r)$. Put

$$
G(k,r)=(r-2)k+\left\lfloor\frac{9k+1}{5}\right\rfloor .
$$

For every $k\ge3$, at most $r+3$ blocks suffice for $v\le G(k,r)$. For $k\ge100$, this condition is also necessary.

Consequently, for every $k\ge3$ we have $C(v,k,3,2r)=r+3$ whenever $F_{r+2}(k,r)<v\le G(k,r)$. For six-point draws this interval is

$$
\left\lfloor\frac{8k+1}{3}\right\rfloor <v\le
\left\lfloor\frac{14k+1}{5}\right\rfloor .
$$

The cutoff 100 is sufficient for the inequalities below. Its optimality is not asserted.

## 1. A construction for all block sizes

Begin with five blocks covering four-point draws. The types come from the [archived six-block example](https://lottodesigns.altervista.org/FilesTXT/V31/31,11,03,06%20combs.txt) after removing the last block. In the order $15,25,35,123,145,234$ the archived multiplicities are $(1,2,2,4,6,5)$. We use the following family with the same types.

Write $k=5u+t$. Set the multiplicities to $u(0,1,1,2,3,2)$ plus row $t$.

| $t$ | $15$ | $25$ | $35$ | $123$ | $145$ | $234$ |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 1 | 0 | 0 | 0 | 0 | 1 |
| 2 | 0 | 0 | 0 | 1 | 1 | 1 |
| 3 | 0 | 1 | 1 | 0 | 1 | 2 |
| 4 | 0 | 1 | 1 | 1 | 2 | 2 |

The base vector adds nine points and five incidences per block. The extra row adds $\lfloor(9t+1)/5\rfloor$ points and at most $t$ incidences per block. Pad short blocks after checking coverage.

Any bad four-point draw has at most ten incidences. At least two of its points must have degree two. Every such point lies in block 5, so there are exactly two, and the remaining points avoid 5. Both remaining points have type $123$ or $234$, using up the allowance of two in each of blocks 2 and 3. Both degree-two points must then have type $15$, which occurs at most once. This proves the claimed coverage. Append $r-2$ disjoint blocks as in [Section 1 of the main proof](proof.md#1-reductions).

Everything below concerns only $k\ge100$. We use the restriction, padding, normalization and private-point arguments of the main proof.

## 2. Five blocks and four-point draws

Suppose five blocks suffice at

$$
n=\left\lfloor\frac{9k+1}{5}\right\rfloor+1,\quad
s=n-k,\quad h=2k-n .
$$

In particular $s=k-h$, $0\le h<k/5$, and $5n>9k+1$. Assume all points are used.

### 2.1 No private point

Suppose $x$ is private in a block $A$. For any distinct outsiders $y,z$ of $A$, the other blocks containing both must together contain all points except $x$. Indeed, for every fourth point $w$, one of those blocks must contain $y,z,w$ to cover the draw. There must be at least two such blocks since $n-1>k$.

Every outsider therefore has degree at least two. If an outsider has degree two, both its blocks contain all outsiders. Together they cover at most $2h<k-1$ points of $A$, contradicting the preceding union requirement. Thus every outsider has degree at least three.

Call a block other than $A$ universal if it contains all outsiders. Let $j$ be their number. Each contains $h$ points of $A$. At least $k-1-jh>0$ points of $A$ other than $x$ avoid every universal block. Each such point $w$ must occur in at least three of the four other blocks. Otherwise choose, for each of its at most two other blocks, an outsider missing that block. Extend the chosen set to two distinct outsiders. These two points together with $x,w$ give a bad draw. In particular $j\le1$.

Count incidences in the four blocks other than $A$. The outsiders, the parts of universal blocks in $A$, and the points $w$ just described give

$$
4k\ge3s+jh+3(k-1-jh)\ge3n-3-2h .
$$

Substituting $h=2k-n$ gives $5n\le8k+3$, a contradiction.

### 2.2 Repeated pair types

Let $e$ be the number of degree-two points. Then $e\ge3n-5k>2k/5$. Call a pair type **repeated** if at least two points have that exact type. For a repeated pair $ij$, at most one point lies outside the union of blocks $i,j$. Two outsiders with two copies of $ij$ would make a bad draw. Thus the intersection of those blocks has at most $h+1$ points, bounding the multiplicity of $ij$ as well.

There are at least two repeated types, since otherwise $e\le h+10$. No two are disjoint, as two copies of each would give a bad draw. A triangle of repeated pairs is also impossible. All but at most three points would belong to at least two of its three blocks, giving $2(n-3)\le3k$. Hence the repeated pairs have a common center.

- With three leaves, each leaf block covers at most $h+1$ points of the center. At most one point of the center can avoid all leaves, because there are no private points and the pair with the remaining label occurs at most once. This gives $k-1\le3(h+1)$, impossible.
- With four leaves, at least $s-4$ outsiders of the center belong to all four leaves. Counting the excess over degree three gives $e\ge3n-5k+s-4=4n-6k-4>6k/5-4$. At most $k$ pair points use the center and at most six avoid it, a contradiction.

There are exactly two repeated pairs. Relabel them $25$ and $35$. Let $I$ be the points in block 5 and $O$ its outsiders. Each of blocks 2 and 3 misses at most one point in $O$ and has at most $h+1$ points in $I$.

### 2.3 Controlling exceptional points

There are at least $k-2(h+1)-2=k-2h-4$ points of type $145$. Indeed, points in $I$ avoiding 2 and 3 have this type apart from the at most two points of types $15,45$.

Both $123$ and $234$ occur. If $123$ did not occur, at least $s-3$ points of $O$ would be in block 4. At most two outsiders miss 2 or 3, and at most one has type $23$. Adding the points of type $145$ gives at least $s-3+k-2h-4>k$ points in block 4. Swapping 1 and 4 proves the assertion for $234$.

The following restrictions follow by exhibiting bad draws. Each listed type represents one point, and every label occurs at most twice in each forbidden draw.

1. At most one outsider misses either 2 or 3, and none misses both. If distinct outsiders miss 2 and 3 respectively, take these with $25,35$. If one misses both, take it with any other outsider and $25,35$.
2. An exceptional outsider missing 2 cannot have degree two. Its possible pair types are $13,34$, ruled out by $(13,25,145,234)$ and $(34,25,145,123)$. Exchange 2 and 3 when the missing label is 3.
3. At most one of $15,45,23$ occurs. The three forbidden lists are $(15,45,123,234)$, $(15,23,145,234)$ and $(45,23,145,123)$.
4. If an exceptional outsider misses 2, it cannot coexist with any of $15,45,23$. Add the exception to $(15,25,234)$, $(45,25,123)$ or $(23,25,145)$ respectively. In each triple only labels 2 and 5 occur twice, and the exception has neither. The other case is symmetric.

If there is an exception, every pair point has type $25$ or $35$. At most $2h+1$ such points fit in $I$, since the total number of omissions of 2 and 3 on $O$ is one. Without an exception there is room for at most $2h$ such points and at most one other pair point. In either case

$$
3n-5k\le e\le2h+1=4k-2n+1,
$$

contradicting $5n>9k+1$.

## 3. Six blocks and six-point draws

Suppose six blocks suffice at $v=\lfloor(14k+1)/5\rfloor+1$. Two private points in one block reduce to the obstruction in Section 2. Thus each block has at most one private point, and the private count $p$ is at most five because six private points in distinct blocks make a bad draw.

Let $e$ count points of degree two and $m$ those of degree at least three. From $6k\ge p+2e+3m$ and $v=p+e+m$ we get

$$
m\le6k-2v+p<2k/5+5,\qquad
e\ge3v-6k-2p>12k/5-10 .
$$

Form a simple graph $H$ on the six labels whose edges are the repeated pair types. A permutation sending each label to a neighbor would give a bad draw. Use one point for each directed edge of the permutation, taking different copies for the two directions of a 2-cycle. Every label occurs exactly twice.

Apply Hall's marriage theorem to two copies of the label set joined according to adjacency in $H$. Since no such permutation exists, some set $X$ has $|N(X)|<|X|$. Identify the two copies by their labels and put

$$
U=X\setminus N(X),\qquad T=N(X)\setminus X,
\qquad u=|U|,\quad t=|T| .
$$

Every neighbor of $U$ lies in $T$, since a vertex of $U$ has no neighbor in $X$. In particular $U$ is independent and $u>t$, hence $t\le2$.

If $t=2$, then $u\ge3$ and at most one label lies outside $U\cup T$. No edge of $H$ can avoid $T$. At most $2k$ pair points meet $T$, and each of the six possible types avoiding it occurs at most once. Thus $e\le2k+6$, impossible.

If $t\le1$, count incidences on $U$. Private points contribute at most $u$, points of degree at least three at most $um$, and pair points meeting $T$ at most $tk$. At each label of $U$ there are only $5-t$ possible pair types avoiding $T$, each occurring at most once. Thus

$$
uk\le u+um+tk+u(5-t),\qquad
(1-t/u)k\le m+6-t<2k/5+11-t.
$$

For $t=0$ this is impossible. For $t=1$ we have $u\ge2$ and hence $k/2<2k/5+10$, impossible even at $k=100$.

## 4. Larger draws

At $r=4$, $b=7$, $v=G(k,4)+1$, equation (1) of the main proof gives $p\ge2v-7k>3k/5>7$. Each increment of $r$ adds $k$ to the lower bound on $p$ and one to the block budget. Thus a block with two private points always exists for $r\ge4$. Removing it reduces to the preceding forbidden instance, completing the induction.
