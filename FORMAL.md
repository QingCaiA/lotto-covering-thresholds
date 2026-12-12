# Lean 形式化证明 · Formal verification

[返回中文说明](README.md) · [最终定义与定理](Lotto/Results.lean) · [逐项核验](Audit.lean) · [内核重放](Replay.lean) · [实际核验记录](lean-verification.txt)

一般命题和 29、30、31 个号码的最小值均已形式化。下面的命令可从源码重建证明。程序核验数学陈述的推导，首创性和同行评审仍须另行判断。

## Reproduce the proof

With elan installed, run these commands at the repository root. The [toolchain](lean-toolchain) pins Lean 4.19.0 and [the lockfile](lake-manifest.json) pins Mathlib at the matching release. The cache step downloads compiled dependencies. It is optional if they are already available.

~~~bash
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
~~~

The [root module](Lotto.lean) imports the results and the explicit design. The build needs no Python, SAT solver or generated file outside this repository.

- [Audit.lean](Audit.lean) prints the theorem statements and checks the transitive axiom dependencies of 13 declarations. Its allowlist contains only Lean's standard `propext`, `Classical.choice` and `Quot.sound`. It also parses [witness-31.txt](witness-31.txt) and compares all six rows to the design in Lean.
- [Replay.lean](Replay.lean) builds a second environment from the external imports, rejects local logical axioms and resubmits the project's logical declarations to Lean's kernel in module order. The last line on success is **Kernel replay passed.** This repeats the check with the same Lean kernel. The Lean toolchain and imported libraries remain part of the trust base.
- The proof contains no `sorry`, `admit` or `native_decide`. The two Boolean certificates are reduced with `decide +kernel`. All inputs to those reductions are included in Lean source.

## 命题对照

[Results.lean](Lotto/Results.lean) 中的 `AtMost v k b m` 表示存在至多 $b$ 个互不相同的 $k$ 元子集。它们都包含于 $\{0,\ldots,v-1\}$，而且任意 $m$ 元子集都与其中某个集合有至少三个公共元素。`Minimum v k b m` 同时要求可行以及所有可行注数都至少为 $b$。定理位于 `Lotto` 命名空间。

| 名称 | 证明的内容 |
|---|---|
| `threshold` | [主定理](proof.md)的全部四段，对任意 $k\ge3,r\ge2,1\le b\le r+2,v\ge\max(k,2r)$，至多 $b$ 注可行当且仅当 $v\le F_b(k,r)$。分段函数见 [Basic.lean](Lotto/Basic.lean)。 |
| `not_minimum_r` | 开出 $2r$ 个号码时，最小注数不可能为 $r$。 |
| `extension_threshold` | [推广定理](extension.md)的构造对所有 $k\ge3$ 成立。当 $k\ge100$ 时还证明了必要性。 |
| `extra_interval` | 当 $F_{r+2}(k,r)<v\le(r-2)k+\lfloor(9k+1)/5\rfloor$ 时，最小注数为 $r+3$。 |
| `five_iff`、`five_minimum_iff` | 开出六个号码时，分别给出至多五注可行和恰需五注的充要条件。 |
| `six_interval` | 当 $\lfloor(8k+1)/3\rfloor<v\le\lfloor(14k+1)/5\rfloor$ 时恰需六注。 |
| `minimum29`、`minimum30`、`minimum31` | 每注 11 个、开出 6 个时，最小注数依次为 5、6、6。三个命题均无假设。 |
| `witness31_valid` | [Witness.lean](Lotto/Witness.lean) 单独证明仓库内六注方案的合法性和覆盖性。此处沿用原文件的 1 至 31 编号。 |

## How the proof works

**Exact problem statement.** The intermediate construction allows short blocks. [Exact.lean](Lotto/Exact.lean) restricts each block to the universe and pads it to exactly $k$ points. [Results.lean](Lotto/Results.lean) passes between indexed lists and finite sets, removing repetitions in one direction and filling spare indices in the other. The latter uses $m\le v$ to ensure at least one draw exists.

**Constructions and induction.** [Construct.lean](Lotto/Construct.lean) realizes each membership type on an interval of fresh points and proves the required coverage. [Reduction.lean](Lotto/Reduction.lean) normalizes a hypothetical covering and proves the private-point reduction. [Four.lean](Lotto/Four.lean) handles four blocks and draws of size four using intersections of degree-two types. [Five.lean](Lotto/Five.lean) replaces two case analyses in the text with a common greedy argument. It extends a partial draw while keeping every block intersection at most two.

**Certified cases for large blocks.** The extension uses a finite proof of the same bounds, independent of the Hall argument in the written note. [Symmetry.lean](Lotto/Symmetry.lean) justifies the special labeling used in the five-block case. [Encode.lean](Lotto/Encode.lean) counts membership types and proves that a multiset of masks within the available multiplicities can be realized by distinct points. A mask $a$ has bit $i$ set exactly when the point belongs to block $i$. Write $c(a)$ for its multiplicity.

[Checker.lean](Lotto/Checker.lean) proves soundness by induction on a tree with three constructors.

1. An **S** node splits exhaustively on $c(a)\ge t$ versus $c(a)<t$.
2. A **D** leaf gives a bad draw. The checker tests length, multiplicities and all block intersections.
3. A **W** leaf gives nonnegative integer weights $w_i$ on the blocks and a target $q$ per point. Write $S=\sum_i w_i$. A point of type $a$ has weight $d(a)=\sum_{i\in a}w_i$. Bounds on the multiplicities give a total deficit bound $E$ for $\sum_a c(a)\max(0,q-d(a))$. Counting incidences gives $qv\le Sk+E$. The leaf checks $5S\le nq$ and $5E+500S<100nq+2q$. Together these contradict $5v\ge nk+2$ and $k\ge100$. The value 1000 in the checker rejects any unknown multiplicity with a positive deficit. It imposes no upper bound on $k$ or $v$.

| Certificate | Blocks | Draw size | $n$ | Splits | Draw leaves | Weight leaves |
|---|---:|---:|---:|---:|---:|---:|
| [Cert5.lean](Lotto/Cert5.lean) | 5 | 4 | 9 | 312 | 240 | 73 |
| [Cert6.lean](Lotto/Cert6.lean) | 6 | 6 | 14 | 507 | 276 | 232 |

The number of nodes is finite even though the inequalities cover unbounded parameters. To rerun the search and compare both generated trees byte for byte after newline normalization, use Python 3.10+ and the standard library.

~~~bash
python reproduce_trees.py
~~~

The [search script](reproduce_trees.py) is optional. The Lean checker supplies the mathematical justification regardless of how a certificate was found.
