# Six-gate construction and wire exclusions

Use Lean 4.19.0 and run sh check.sh from the package root. LEAN may
name the executable. There are no dependencies outside the bundled library.

Six.gates and Six.relative_error use integers in arbitrary dyadic units.
Six.adjacent adds Word for the two leading factors and uses the same weak
tests on x. The other inputs need no further word test for this implication.
It returns Good, the three word tests and both strong tests. The proof
first refines both grids, then cancels the scaling. The worked examples
use the first probe and a zero multiplier.

Bounds, Exact, Midpoint and Move reuse or adapt grid proofs by dIHlHIb
from twelve-sum-triple-product, which has the same Binary module.
Crossing and High analyze a nearest competing word. Near and Room prove
the spacing hypotheses for actual products. Adjacent combines these steps.

Roles uses ticks of size 2^(-4p-k). The target is the polynomial in §6
with integer division at the final tick. It is exact when 4 divides 2^k,
including the worked example k = 3. forceProbe accepts the usual tolerance
or the symbolic tolerance. Its inputs are the proposed output words, the
weak tests and the accuracy condition. It does not assert that the factors
are legal for all precisions.

Wire.legal verifies the actual eight-bit input. Layers defines the
consuming-wire search directly by choosing an idle occurrence or its
partner from the remaining occurrences. New outputs wait until the next
layer. Single-gate steps have their own recursion. States are sorted
lists, with repetitions. Both outputs are kept even for a fused gate.
This permits leaving unwanted results idle. Tables gives explicit lists of
states. Lean recomputes every transition and checks inclusion, so minimality
of the lists or trust in a list generator is unnecessary. Wire.wireEight
allows independent output selection from the remaining wires and proves
the exclusion with the exact original tolerance. See STATUS for scope.

Author dIHlHIb. Extensive AI assistance. No human expert or journal review.
