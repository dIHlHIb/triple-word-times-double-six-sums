# Partial Lean proof

"PROVED" refers to Lean 4.19.0. Nothing that is only assumed in Lean is called proved.

| Paper claim | Lean coverage |
|---|---|
| §2 total error, both orders | **PROVED in full** by `Six.relative_error` for every p ≥ 6, including either zero case. C is 6 with fusion and 7 without. This implies the requested coefficient 14. |
| §2 schedule and intermediate loss bounds | **PROVED in part**. `conservation` identifies the exact signed losses. `absolute` bounds them on a normalized grid, without all the paper's sharper intermediate estimates. |
| §§3–5 strong outputs, directional gaps, grid tests, four FastTwoSums and 18-operation implementation | **PROVED in part**. Six.adjacent proves all three words and both strong adjacencies from p ≥ 6. The proof uses a competing midpoint and verifies directional bounds. The four quick sums and instruction count are still outside Lean. |
| §6 at eight bits the fused shortcut fails weak adjacency | **PROVED in full** for the stated failure by `Six.five_gate_probe`. It proves the two strong input tests and A,V values. **PROVED in part** for the worked calculation as a whole. Wire.legal now includes all input word tests. The shortcut accuracy and list of intermediate values remain outside that calculation. |
| §§1,6–8 general forced roles, minimum six in both models and five layers for consuming wires | **PROVED in part**. Six.forceProbe gives forced roles from the polynomial target, including the relaxed tolerance. Wire.wireEight checks the consuming-wire exclusions at eight bits. There is no general search proof, symbolic interval replay, verification of counts, full positive controls or implementation tests. |

## Reading the statements

[Binary.lean](lean/Binary.lean) works in integer multiples of a power of two. On a nonzero coefficient z, the rounding step is 2^max(0,⌊log₂|z|⌋+1−p) ticks. Zero and small integers are exact. Floor division and the nonnegative remainder select the nearest multiple. At a tie the lower quotient is incremented exactly when odd, including for negatives. A word is a fixed point. `rn_scale` proves that refining the unit by a power of two preserves the rounded value.

Use one such unit for the three x coefficients, another for y, and their product for all gates. These units can be arbitrarily fine. In [Six.lean](lean/Six.lean), `relative_error` takes integers, with no format hypothesis. Each weak test requires b=0 for a=0, otherwise |b|2^p ≤ 2^⌊log₂|a|⌋. The additional binade and scale conditions in `six_error` are derived after refinement.

Write qᵢ=xᵢy, pᵢ=RN(qᵢ), eᵢ=qᵢ−pᵢ. In `gates`, S(a,b) returns RN(a+b) and a+b−RN(a+b). First form (B,F)=S(e₀,p₁) and G=RN(e₁+l), with l=q₂ for true and p₂ for false. Next form c=RN(F+G), then S(B,c), S(p₀,v) and S(r,w), giving (v,w), (X,r) and (Y,Z). With exact R=X+Y+Z and T=(x₀+x₁+x₂)y, the conclusion is |R−T|(2²ᵖ−2ᵖ−1)2ᵖ ≤ C|T|. The multiplier is positive. This is the paper's bound after clearing the denominator.

The separate `shortcut` uses units 2⁻²⁷ for x and 2⁻⁸ for y=506·2⁻⁸. It splits p₀+B first, then adds c to that residual. Its A and V in product units 2⁻³⁵ decode to 3−8u and −2u−4u². The allowed middle magnitude is 2u. This is one failed order at one precision.

## Checking

`sh check.sh` needs only Lean 4.19.0 and its bundled library. It scans the sources, builds a fresh copy in a
temporary directory, prints the axiom reports and removes its files. The only axioms are `propext`,
`Classical.choice` and `Quot.sound`. No theorem uses `Lean.ofReduceBool` or `native_decide`: finite cases are
evaluated by the kernel. The `#eval` lines are diagnostics and prove nothing. The Lean sources and the shell script are
MIT licensed. This guide is CC BY 4.0.

## Scope of the later Lean files

The unchanged paper's computer-assisted results are now checked in Lean
for the eight-bit wire search and the first probe's three necessary roles
as described in [lean/README](lean/README.md). The weak-output test uses
the actual adjacency predicate. The general legal-factor proof, exclusion
at p ≥ 9, free-reuse search and connection to an external circuit language
are open. Both zero cases are included in the strong output theorem.


Author dIHlHIb. Extensive AI assistance. No human expert or journal review.
