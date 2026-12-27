# Six sums for a triple-word times a double

[Five-page paper](paper.pdf) · [TeX source](paper.tex) · [Reproduce the checks](#reproduce-the-checks)

## What was known

CRlibm already combines scalar multiplication and normalization. Catherine Daramy-Loirat, David Defour, Florent de Dinechin, Matthieu Gallet, Nicolas Gast, Christoph Quirin Lauter and Jean-Michel Muller describe the steps in the [CRlibm manual, Algorithm 11 and Listings 2.18–19](https://mirrors.nju.edu.cn/freebsd-ports/distfiles/crlibm/crlibm-1.0beta3.pdf#page=30). The [source routines DoMul133 and DoRenormalize3](https://sources.debian.org/src/octave-interval/3.2.1-5/src/crlibm/triple-double.h/) show why the order below is familiar. The first step of normalization repeats the last split of Mul133. Deleting the identity gives the nonfused order. Radzivon Bartoshyk’s [pxfm scalar multiplier](https://doc.servo.org/src/pxfm/triple_double.rs.html#146-154) already has the four-gate prefix with a multiply-add helper. We claim no priority for the wiring.

* Christoph Quirin Lauter’s [RR-5702](https://inria.hal.science/inria-00070314) is cited here using the [corrected edition distributed with CRlibm](https://mirrors.nju.edu.cn/freebsd-ports/distfiles/crlibm/tripledoubleprocedures-1.0beta3.pdf). Theorem 3.8 analyzes the three-sum normalizer. Its high-pair argument targets three quarters of an ulp. The separate Mul133 estimate in the manual’s Theorem 17 permits high-pair overlap.
* [David K. Zhang and Alex Aiken, SC ’25 §4.2](https://theory.stanford.edu/~aiken/publications/papers/sc25.pdf) treat equal-length products. [Zhang’s dissertation](https://theory.stanford.edu/~aiken/publications/theses/zhang.pdf) discusses mixed lengths in §5.1 and lower bounds in Chapter 7. The related work *Twelve sums for a triple-word product* by dIHlHIb fixes three symmetric pairings for two triples. Here the second factor is one word and no first pair is prescribed.
* [Tomonori Kouya, arXiv:2607.11391v5](https://arxiv.org/pdf/2607.11391v5) gives a triple-word multiply-add in Algorithm 2 and explicitly specializes to scalar multipliers in §4.3. Setting the two low limbs of the multiplier to zero in [the earlier branch-free product, p. 7](https://arxiv.org/pdf/2603.14926v2#page=7) leaves seven gates after removing additions with zero. Neither the operation counts nor the normalization-pass comparison establishes a minimum here.
* [Nicolas Fabiano, Jean-Michel Muller and Joris Picot, §§6–7](https://perso.ens-lyon.fr/jean-michel.muller/TW-final.pdf) analyze triple-word products including a double-word multiplier under a different definition of nonoverlap. We use [Yuanyuan Yang, XinYu Lyu, Sida He, Xiliang Lu, Ji Qi and Zhihao Li, Lemma 3.1](https://arxiv.org/pdf/2404.05948#page=4) for quick sums with reversed magnitudes.

## What the minimum means

For **every binary precision p ≥ 8**, including binary64 precision, the minimum is **six sum gates** after product formation. In a consuming wire network the minimum depth at any size is **five layers**. One schedule attains both. Even with free copying, negation, zero, repeated operands and access to all three products in rounded fused gates, five gates cannot work. We found no earlier lower bound for this mixed-length problem.

Use nearest-even rounding RN and unbounded exponents. Put `u = 2^(-p)` and `T = (x0+x1+x2)y`. The goal is `|X+Y+Z-T| ≤ 14 u³ |T|`. For each consecutive pair `(a,b)` require either weak adjacency `|b| ≤ ulp(a)/2` or strong adjacency `RN(a+b) = a`, with `ulp(0) = 0`. The choice can differ between input and output. Strong adjacency is a pairwise test. The high word need not equal the rounding of the entire product.

The upper bound takes weak inputs to strong outputs for p ≥ 6. Its error is at most `C u³ |T| / (1-u-u²)`, with C = 6 for the fused order and 7 for the split order. Four gates return a rounded sum and exact residual. Two need just a rounded word. Here is the 18-operation fused implementation, with separate nearest-even rounding on each ordinary arithmetic operation.

```text
p0 = x0*y                  e0 = fma(x0,y,-p0)
p1 = x1*y                  e1 = fma(x1,y,-p1)

B = e0+p1                  F = p1-(B-e0)          G = fma(x2,y,e1)
c = F+G
v = B+c                    w = c-(v-B)
X = p0+v                   r = v-(X-p0)
Y = r+w                    Z = w-(Y-r)
```

For the split version use a rounded `p2 = x2*y` and `G = e1+p2`. The proof explains why every three-operation FastTwoSum works in the written order, including when the second input has larger magnitude. Section 6 shows how a plausible five-gate shortcut misses adjacency by just `4u²` at eight bits.

## Partial Lean proof

Lean 4.19.0 checks the **error bound of the six-gate schedule** for every p ≥ 6 and every weakly adjacent input triple: at most `C u³ |T| / (1-u-u²)`, with C = 6 for the fused order and 7 for the split order. Zero is included. In that proof a two-output gate returns the rounded sum and its exact residual by definition. Lean also checks that the five-gate shortcut of §6 misses weak adjacency at eight bits.

Lean also proves that the six gates give strongly adjacent outputs for every p ≥ 6 from weakly adjacent inputs. At p = 8, in the wire model without copying, it proves that no network with at most five gates or at most four layers meets the target. Lean does **not** prove the minimum of six gates or of five layers for other precisions, or the size bound with free copying. The four quick sums and the general lower bounds remain outside this proof. The shortcut example rules out that order alone. [STATUS.md](STATUS.md) goes through the claims one by one.

```sh
sh check.sh
```

builds the [sources](lean) in a temporary directory with Lean 4.19.0 and its bundled library, and prints the axioms used. Set `LEAN` to the absolute path of the executable if it is not on PATH.

## Reproduce the checks

Run from this directory with Python 3.10 or newer, assertions enabled.

```sh
python3 -B check.py
```

Only the standard library is needed. The release check took about 31 seconds in one process. It prints PASS after both exclusions and the positive controls. The proof depends on the exhaustive code and on exact integer arithmetic. No solver, network access, precomputed transitions or PDF build is required.

| Precision | Probes | Distinct joint states visited at 0, 1, 2, 3, 4 and 5 gates |
| --- | ---: | --- |
| 8 | 6 | 1, 30, 446, 2183, 4486, 4509 |
| 9 | 2 | 1, 17, 217, 1047, 1850, 1444 |
| 10 | 3 | 1, 29, 423, 1995, 3770, 3590 |
| 11 | 6 | 1, 32, 463, 2150, 4030, 3857 |
| 12 | 5 | 1, 29, 406, 1973, 4085, 4061 |
| 13 | 4 | 1, 20, 273, 1376, 2882, 2891 |
| 14 | 5 | 1, 27, 394, 1806, 3247, 2581 |
| 15 | 6 | 1, 29, 431, 2003, 3750, 3582 |
| 16 | 3 | 1, 26, 373, 1690, 2977, 2279 |
| 17 | 5 | 1, 31, 454, 2124, 4006, 3851 |
| ≥ 18, symbolic | 3 | 1, 21, 287, 1419, 2743, 2686 |

* [lower.py](lower.py) keeps whole columns, one entry per probe. It prunes by first checking if a continuation could work on the first probe alone. Counts are after this pruning and memoization. The gates share wiring across probes, but each probe may choose and sign its own output triple. Both six-gate schedules pass as positive controls.
* [probes.txt](probes.txt) stores the extra finite inputs. A row `p A B C H` represents `x = (A,B,C) u³/128` and `y = 2 H u`. The common probe and two further symbolic inputs are formulas in [lower.py](lower.py). All are checked for representability and strong adjacency.
* [exact.py](exact.py) uses integers for p = 8 through 17. For all p ≥ 18 it checks polynomial signs, binades, grid parity and rounding cells uniformly, with integer cross-checks at 18 and 53 bits. The symbolic exclusions allow absolute tolerance `u²/128` on the probes, enough to rule out even coefficient `2^(p-9)` in place of 14.
* [layers.py](layers.py) uses just the first probe for both wire exclusions. The split root has six words. The fused root replaces the last two by the exact last product, usable once with a live word. The search even keeps a formal residual at that fusion. All partial matchings give **4, 10, 28, 62, 94** distinct split states and **4, 7, 15, 28, 45** fused states after one through five layers. The first success is at layer five. Trying one gate at a time gives the first success at size six.
* [upper.py](upper.py) tests 173,238 input and variant combinations at 6, 7, 8, 11, 24, 53 and 113 bits. It covers every leading mantissa pair at 6 and 7 bits with selected low words. It checks individual quick residuals, gap inequalities, both adjacencies and the error. These finite tests support the all-input proof in Sections 2–5.

To rebuild the optional PDF, run `pdflatex -interaction=nonstopmode -no-shell-escape paper.tex` with Latin Modern and T1 encoding available.

## Limits

There is no depth lower bound here with copying. In the wire model operands are consumed, there are no free sign changes and the only optional fusion uses the last product. Neither model permits raw factor words as sum inputs, other products, extra constants, arbitrary branching or a free fused residual. The minimum does not concern scalar instruction count, latency or throughput. The paper gives no lower bound below eight bits. The error constants are sufficient bounds.

All hardware steps, including differences and product residuals, must agree with unbounded-exponent arithmetic. Avoid reassociation and unintended contraction. Special values are excluded and signed zeros are identified.

## Authorship and review

dIHlHIb is the author. AI systems were used heavily in the proofs, programs and text. An independent AI reviewer re-derived the proofs and wrote the checks here. Another AI review compared the Lean statements with the paper, rebuilt the Lean proof and tested stronger statements. An independent AI reader compared the added Lean statements with the text. No human expert or journal has reviewed the work. Code and probe data are under MIT and text is under CC BY 4.0. See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).
