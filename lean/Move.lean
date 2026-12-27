import Midpoint
namespace Twelve
open Binary

variable {p : Nat} {A X b c H V Y : Int}

def Empty (p : Nat) (A X : Int) :=
  ∀ z : Int, Word p z → (A < z ∧ z < X) ∨ (X < z ∧ z < A) → False

theorem gap_aux (hp : 0 < p) (wa : Word p A) (wx : Word p X)
    (order : A.natAbs ≤ X.natAbs) (ne : A ≠ X) :
    A.natAbs < (X-A).natAbs * 2^p ∧
    (Empty p A X → (X-A).natAbs = 2^shift p A) := by
  let g := 2^shift p A
  have d := word_grid wa
  have dv := Int.dvd_sub (grid_weaken (word_grid wx) (finer p order)) d
  have ge := grid_sep dv (by omega)
  have up := ceiling p A
  have t := Nat.mul_le_mul_right (2^p) ge
  rw [Nat.mul_comm _ (2^p),← Nat.pow_add] at t
  refine ⟨Nat.lt_of_lt_of_le up t, ?_⟩
  intro empty
  have step : g ≤ 2^(p+shift p A) - A.natAbs := by
    have m := Int.natAbs_dvd_natAbs.mpr d
    rw [Int.natAbs_ofNat] at m
    exact Nat.le_of_dvd (by omega)
      (Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega)) m)
  have pos : 0 < g := Nat.pow_pos (by decide)
  change g ≤ _ at ge
  change _ = g
  apply Nat.le_antisymm _ ge
  apply Nat.le_of_not_lt
  intro bad
  by_cases l : A < X
  · apply empty (A+g)
    · exact fits hp (Int.dvd_add d (Int.dvd_refl _)) (by omega)
    · omega
  · apply empty (A-g)
    · exact fits hp (Int.dvd_sub d (Int.dvd_refl _)) (by omega)
    · omega

theorem gap (hp : 0 < p) (wa : Word p A) (wx : Word p X) (ne : A ≠ X) :
    A.natAbs ≤ (X-A).natAbs * 2^p + (X-A).natAbs ∧
    (Empty p A X → ∃ j : Nat, (X-A).natAbs = 2^j) := by
  rcases Nat.le_total A.natAbs X.natAbs with h|h
  · obtain ⟨l,e⟩ := gap_aux hp wa wx h ne
    exact ⟨by omega,fun f => ⟨_,e f⟩⟩
  · obtain ⟨l,e⟩ := gap_aux hp wx wa h (Ne.symm ne)
    have eq : (X-A).natAbs = (A-X).natAbs := by omega
    rw [eq]
    refine ⟨by omega,fun f => ⟨_,e ?_⟩⟩
    exact fun z hz t => f z hz t.symm

end Twelve
