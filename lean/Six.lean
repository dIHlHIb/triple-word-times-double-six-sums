import Binary

namespace Six
open Binary

def S (p : Nat) (a b : Int) : Int × Int :=
  let s := rn p (a+b)
  (s, a+b-s)

def gates (p : Nat) (fused : Bool) (q₀ q₁ q₂ : Int) : Int × Int × Int :=
  let p₀ := rn p q₀
  let p₁ := rn p q₁
  let (B,F) := S p (q₀-p₀) p₁
  let G := rn p (q₁-p₁ + if fused then q₂ else rn p q₂)
  let c := rn p (F+G)
  let (v,w) := S p B c
  let (X,r) := S p p₀ v
  let (Y,Z) := S p r w
  (X,Y,Z)

def total (t : Int × Int × Int) := t.1 + t.2.1 + t.2.2

theorem conservation (p : Nat) (f : Bool) (a b c : Int) :
    let l := if f then c else rn p c
    let F := (S p (a-rn p a) (rn p b)).2
    let g := b - rn p b + l
    let h := F + rn p g
    total (gates p f a b c) - (a+b+c) = (rn p h-h) + (rn p g-g) + (l-c) := by
  simp only [total, gates, S]
  omega

theorem capRN {p k : Nat} (hp : 0 < p) {x : Int} (h : x.natAbs ≤ 2^(p+k)) :
    2 * (x-rn p x).natAbs ≤ 2^k ∧ (rn p x).natAbs ≤ 2^(p+k) := cap even hp h

private theorem tailBound {A z X Y Z : Nat} (h : 64 ≤ A) (low : A*(A*(A*z)) ≤ X)
    (b : Y*A ≤ X) (c : Z*A ≤ Y) :
    Y + Z + ((A-1)*A-1)*A*z ≤ X := by
  let D := (A-1)*A-1
  have e : D + 1 + A = A*A := by
    have := Nat.mul_le_mul_right A (show 2 ≤ A by omega)
    unfold D; rw [Nat.sub_mul, Nat.one_mul]; omega
  have d := Nat.mul_le_mul_left D low
  rw [← Nat.mul_assoc D, ← Nat.mul_assoc (D*A), ← Nat.mul_assoc (D*A*A),
      Nat.mul_right_comm _ A z, Nat.mul_right_comm (D*A) A z] at d
  have t := congrArg (· * X) e
  dsimp only at t
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm A X, Nat.mul_comm (A*A) X,
    ← Nat.mul_assoc X] at t
  have b' := Nat.mul_le_mul_right A b
  have c' := Nat.le_trans (Nat.mul_le_mul_right A c) b
  change Y + Z + D*A*z ≤ X
  apply Nat.le_of_mul_le_mul_right _ (show 0 < A by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < A by omega)
  simp only [Nat.add_mul]
  omega

theorem absolute {p k : Nat} (hp : 6 ≤ p) (f : Bool) {a b c : Int}
    (ha : a.natAbs ≤ 2^(p+(p+(p+k+2))))
    (hb : b.natAbs ≤ 2^(p+(p+k+1)))
    (hc : c.natAbs ≤ 2^(p+(k+1))) :
    (total (gates p f a b c) - (a+b+c)).natAbs ≤ (if f then 6 else 7) * 2^k := by
  have p0 : 0 < p := by omega
  have ea := capRN p0 ha
  have eb := capRN p0 hb
  have ec := capRN p0 hc
  let l := if f then c else rn p c
  have el : (l-c).natAbs ≤ (if f then 0 else 1) * 2^k ∧ l.natAbs ≤ 2^(p+(k+1)) := by
    rw [Nat.pow_succ] at ec
    cases f <;> simp only [l, Bool.false_eq_true, if_true, if_false, Nat.zero_mul, Nat.one_mul] <;> omega
  have hf : (a-rn p a+rn p b).natAbs ≤ 2^(p+(p+k+2)) := by
    rw [show p+(p+k+2) = p+(p+k+1)+1 by omega, Nat.pow_succ]
    rw [show p+(p+k+2) = p+(p+k+1)+1 by omega, Nat.pow_succ] at ea
    clear ec el hc
    omega
  have ef := (capRN p0 hf).1
  have hg : (b-rn p b+l).natAbs ≤ 2^(p+(k+2)) := by
    rw [show p+(k+2) = p+(k+1)+1 by omega, Nat.pow_succ]
    rw [show p+k+1 = p+(k+1) by omega] at eb
    clear ec ea ef hf ha hb hc
    omega
  have eg := capRN p0 hg
  let F := (S p (a-rn p a) (rn p b)).2
  have hh : (F + rn p (b-rn p b+l)).natAbs ≤ 2^(p+(k+3)) := by
    change 2 * F.natAbs ≤ 2^(p+k+2) at ef
    rw [show p+k+2 = p+(k+2) by omega] at ef
    rw [show p+(k+3) = p+(k+2)+1 by omega, Nat.pow_succ]
    clear ec ea eb ha hb hc el hf hg
    omega
  have eh := (capRN p0 hh).1
  rw [conservation]
  clear ea eb ec ha hb hc hf hg hh
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ] at eh
  have eg' := eg.1
  clear eg
  rw [Nat.pow_succ, Nat.pow_succ] at eg'
  cases f <;> simp only [l, F, Bool.false_eq_true, if_true, if_false, Nat.one_mul, Nat.zero_mul] at el eg' eh ⊢ <;> omega

/-- Input grids have exponents E and D (arbitrary integers). Choose grids
fine enough to put the leading binades at indices i and j with i+j ≥ 3p.
Then k = i+j-3p. This works for either sign of either factor. -/
theorem six_error {p i j k : Nat} (hp : 6 ≤ p) (f : Bool)
    {x₀ x₁ x₂ y : Int} (scale : i+j = p+(p+(p+k)))
    (hx : 2^i ≤ x₀.natAbs ∧ x₀.natAbs < 2^(i+1))
    (hy : 2^j ≤ y.natAbs ∧ y.natAbs < 2^(j+1))
    (h₁ : x₁.natAbs * 2^p ≤ 2^i) (h₂ : x₂.natAbs * 2^p ≤ x₁.natAbs) :
    let T := (x₀+x₁+x₂)*y
    let R := total (gates p f (x₀*y) (x₁*y) (x₂*y))
    (R-T).natAbs * ((2^p - 1)*2^p - 1) * 2^p ≤ (if f then 6 else 7) * T.natAbs := by
  have a := Nat.mul_le_mul (Nat.le_of_lt hx.2) (Nat.le_of_lt hy.2)
  rw [← Nat.pow_add, show i+1+(j+1) = p+(p+(p+k+2)) by omega] at a
  have b := Nat.mul_le_mul h₁ (Nat.le_of_lt hy.2)
  rw [Nat.mul_right_comm, ← Nat.pow_add, show i+(j+1) = p+(p+k+1)+p by omega, Nat.pow_add 2 _ p] at b
  have b' := Nat.le_of_mul_le_mul_right b (Nat.pow_pos (by decide))
  have c := Nat.mul_le_mul h₂ (Nat.le_refl y.natAbs)
  rw [Nat.mul_right_comm] at c
  have c' := Nat.le_trans c b'
  rw [show p+(p+k+1) = p+(k+1)+p by omega, Nat.pow_add 2 _ p] at c'
  have c'' := Nat.le_of_mul_le_mul_right c' (Nat.pow_pos (by decide))
  rw [← Int.natAbs_mul] at a b' c''
  have h := absolute hp f a b' c''
  have low := Nat.mul_le_mul hx.1 hy.1
  rw [← Nat.pow_add, scale, Nat.pow_add, Nat.pow_add, Nat.pow_add] at low
  have t : ((2^p - 1)*2^p - 1) * 2^p * 2^k ≤ ((x₀+x₁+x₂)*y).natAbs := by
    have l₁ := Nat.mul_le_mul h₁ (Nat.le_refl y.natAbs)
    rw [Nat.mul_right_comm] at l₁
    have l₁' := Nat.le_trans l₁ (Nat.mul_le_mul_right _ hx.1)
    have l₂ := Nat.mul_le_mul h₂ (Nat.le_refl y.natAbs)
    rw [Nat.mul_right_comm] at l₂
    have aux : x₁.natAbs*y.natAbs + x₂.natAbs*y.natAbs +
        ((2^p - 1)*2^p - 1) * 2^p * 2^k ≤ x₀.natAbs*y.natAbs := by
      exact tailBound (Nat.pow_le_pow_right (by decide : 0 < 2) hp) low l₁' l₂
    rw [Int.add_mul, Int.add_mul]
    rw [← Int.natAbs_mul, ← Int.natAbs_mul, ← Int.natAbs_mul] at aux
    clear hx hy h₁ h₂ a b b' c c' c'' h low l₁ l₁' l₂
    omega
  dsimp only
  rw [Int.add_mul, Int.add_mul] at t ⊢
  have fin := Nat.le_trans (Nat.mul_le_mul_right (((2^p - 1)*2^p - 1) * 2^p) h)
    (by rw [Nat.mul_assoc, Nat.mul_comm (2^k)]; exact Nat.mul_le_mul_left _ t)
  rw [Nat.mul_assoc _ _ (2^p)]
  exact fin

#print axioms six_error
end Six

namespace Six
open Binary

theorem total_scale {p : Nat} (hp : 0 < p) (f : Bool) (a b c : Int) (k : Nat) :
    total (gates p f (a*2^k) (b*2^k) (c*2^k)) =
      total (gates p f a b c) * 2^k := by
  cases f <;> simp only [total, gates, S, Bool.false_eq_true, if_true, if_false,
    rn_scale hp, ← Int.add_mul, ← Int.sub_mul]

/-- Section 2, both orders. The factors use independent arbitrary exponents.
The denominator after clearing u=2⁻ᵖ is (2²ᵖ - 2ᵖ - 1) 2ᵖ. -/
theorem relative_error {p : Nat} (hp : 6 ≤ p) (f : Bool) (x₀ x₁ x₂ y : Int)
    (w₁ : weak p x₀ x₁) (w₂ : weak p x₁ x₂) :
    let T := (x₀+x₁+x₂)*y
    let R := total (gates p f (x₀*y) (x₁*y) (x₂*y))
    (R-T).natAbs * ((2^p - 1)*2^p - 1) * 2^p ≤ (if f then 6 else 7) * T.natAbs := by
  by_cases hx : x₀ = 0
  · simp [weak, hx] at w₁
    simp [weak, w₁] at w₂
    simp [hx, w₁, w₂, total, gates, S, rn_zero]
  by_cases hy : y = 0
  · simp [hy, total, gates, S, rn_zero]
  simp only [weak, hx, if_false, lg_eq] at w₁
  have w : x₂.natAbs * 2^p ≤ x₁.natAbs := by
    unfold weak at w₂; rw [lg_eq] at w₂; split at w₂
    · simp [w₂]
    · exact Nat.le_trans w₂ (Nat.log2_self_le (by omega))
  let i := x₀.natAbs.log2
  let j := y.natAbs.log2
  let n := p+p+p
  have sc : i+n+j = p+(p+(p+(i+j))) := by unfold n; omega
  have hi : 2^(i+n) ≤ (x₀*2^n).natAbs ∧ (x₀*2^n).natAbs < 2^(i+n+1) := by
    rw [show i+n+1 = i+1+n by omega, Int.natAbs_mul, abs_two, Nat.pow_add, Nat.pow_add 2 (i+1)]
    exact ⟨Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega)),
      Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (by decide))⟩
  have hj : 2^j ≤ y.natAbs ∧ y.natAbs < 2^(j+1) :=
    ⟨Nat.log2_self_le (by omega), Nat.lt_log2_self⟩
  have h₁ : (x₁*2^n).natAbs * 2^p ≤ 2^(i+n) := by
    rw [Int.natAbs_mul, abs_two, Nat.mul_right_comm, Nat.pow_add 2 i n]
    exact Nat.mul_le_mul_right _ w₁
  have h₂ : (x₂*2^n).natAbs * 2^p ≤ (x₁*2^n).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul, Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ w
  have h := six_error hp f sc hi hj h₁ h₂
  dsimp only at h ⊢
  rw [Int.mul_right_comm x₀, Int.mul_right_comm x₁, Int.mul_right_comm x₂,
    total_scale (by omega), ← Int.add_mul, ← Int.add_mul, Int.mul_right_comm (x₀+x₁+x₂),
    ← Int.sub_mul, Int.natAbs_mul, Int.natAbs_mul _ (2^n),
    Nat.mul_right_comm _ (2^n : Int).natAbs, Nat.mul_right_comm _ (2^n : Int).natAbs,
    ← Nat.mul_assoc _ _ (2^n : Int).natAbs] at h
  apply Nat.le_of_mul_le_mul_right h
  rw [abs_two]; exact Nat.pow_pos (by decide)

-- Section 6, grid exponents -27 and -8. Return high, middle, low
-- of the shortcut in product units 2^-35.
def shortcut : Int × Int × Int :=
  let p := 8
  let a := (3*2^26:Int)*506
  let b := (-2^18-3*2^11:Int)*506
  let c := (3*2^6-1:Int)*506
  let (B,F) := S p (a-rn p a) (rn p b)
  let G := rn p (b-rn p b+c)
  let (A,l) := S p (rn p a) B
  let (V,W) := S p l (rn p (F+G))
  (A,V,W)

#eval shortcut
theorem five_gate_probe : strong 8 (3*2^26) (-2^18-3*2^11) ∧
    strong 8 (-2^18-3*2^11) (3*2^6-1) ∧
    shortcut.1 = 3*2^35 - 8*2^27 ∧ shortcut.2.1 = -2*2^27-4*2^19 ∧
    ¬weak 8 shortcut.1 shortcut.2.1 := by decide +kernel

#print axioms relative_error
#print axioms five_gate_probe
end Six
