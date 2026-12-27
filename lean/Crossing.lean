import Move
import Six
namespace Six
open Binary Twelve
set_option maxHeartbeats 600000
variable {p l : Nat} {A H V X Y Z : Int}

theorem aboveGrid (w : Word p A) (h : 2^(p+l) ≤ 2*A.natAbs) : OnGrid l A := by
  apply grid_weaken (word_grid w)
  by_cases le : l ≤ shift p A
  · exact le
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show p+shift p A+1 ≤ p+l by omega)
  rw [Nat.pow_succ] at this
  have := ceiling p A; omega

theorem closest (p : Nat) (X Z : Int) (w : Word p Z) (ne : X ≠ Z) :
    ∃ z, Word p z ∧ X ≠ z ∧ Empty p X z ∧
      ((X < z ∧ z ≤ Z) ∨ (Z ≤ z ∧ z < X)) := by
  induction h : (X-Z).natAbs using Nat.strongRecOn generalizing Z with
  | ind n ih =>
    by_cases e : Empty p X Z
    · exact ⟨Z,w,ne,e,by omega⟩
    simp only [Twelve.Empty,Classical.not_forall,not_imp,not_false_eq_true,and_true] at e
    obtain ⟨z,wz,hz⟩ := e
    obtain ⟨hz,_⟩ := hz
    obtain ⟨a,wa,na,ea,da⟩ := ih _ (by omega : (X-z).natAbs < n) z wz (by omega) rfl
    exact ⟨a,wa,na,ea,by omega⟩

-- No competitor can win unless its midpoint was already reached.
theorem atMid {j : Nat} (hp : 6 ≤ p) (d : (Z-X).natAbs = 2^j)
    (ne : A ≠ X) (gr : OnGrid (shift p H+2) (A-X)) (eq : V = rn p H)
    (y : Y = rn p (A+H-X)) (near : (A+V-X).natAbs ≤ V.natAbs)
    (capR : 2*(A+V-X).natAbs ≤ 2^j) (t : 2^j ≤ 2*Y.natAbs)
    (fine : shift p H + 2 ≤ j) :
    2*(A+V-X).natAbs = 2^j := by
  have grid := grid_weaken gr (show shift p H ≤ shift p H+2 by omega)
  have ww := mesh p H
  rw [←eq] at ww
  have hv := (cap even (p:=p) (k:=shift p H) (x:=H) (by omega) (Nat.le_of_lt (ceiling p H))).2
  change (rn p H).natAbs ≤ _ at hv
  rw [←eq] at hv
  have r : OnGrid (shift p H) (A+V-X) := by
    rw [show A+V-X=A-X+V by omega,eq]; exact Int.dvd_add grid (rounded_grid ..)
  have dv := Int.natAbs_dvd_natAbs.mpr r
  rw [Int.natAbs_ofNat] at dv
  have : (Z-X).natAbs = 2^(j-1)*2 := by rw [←Nat.pow_succ,show (j-1).succ=j by omega,d]
  apply Nat.le_antisymm capR
  apply Nat.le_of_not_gt; intro lt
  have sep := Nat.le_of_dvd (show 0 < 2^(j-1)-(A+V-X).natAbs by omega)
    (Nat.dvd_sub (Nat.pow_dvd_pow 2 (show shift p H ≤ j-1 by omega)) dv)
  by_cases small : j-1 ≤ p
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) small
    rw [y,show rn p (A+H-X)=A+H-X from rn_small _ (by omega)] at t
    omega
  let k := j-1-p
  have kk : p+k=j-1 := by unfold k; omega
  have kp : 0 < 2^k := Nat.pow_pos (by decide)
  have ku : 2^k*64 ≤ 2^(j-1) := by
    rw [←kk,Nat.pow_add,Nat.mul_comm]
    have := Nat.mul_le_mul_right (2^k) (Nat.pow_le_pow_right (by decide : 0 < 2) hp); omega
  have low : (A+H-X).natAbs + 2^k ≤ 2^(j-1) := by
    by_cases hi : k < shift p H
    · have h := Nat.pow_le_pow_right (by decide : 0 < 2) hi
      rw [Nat.pow_succ] at h; omega
    have hi' := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show p+shift p H ≤ j-1 by omega)
    by_cases eqk : k = shift p H
    · rw [eqk] at kk
      rw [kk] at hv
      have a := grid_sep gr (show A-X ≠ 0 by omega)
      have b := Int.natAbs_dvd_natAbs.mpr gr
      rw [Int.natAbs_ofNat] at b
      have c := Nat.le_of_dvd (show 0 < 2^j-(A-X).natAbs by omega)
        (Nat.dvd_sub (Nat.pow_dvd_pow 2 fine) b)
      rw [Nat.pow_succ,Nat.pow_succ] at a c
      rw [eqk];omega

    have f := Nat.pow_le_pow_right (by decide : 0 < 2) (show p+shift p H+1 ≤ j-1 by omega)
    rw [Nat.pow_succ] at f
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show shift p H ≤ k by omega)
    omega
  let u : Int := ↑(2^(j-1):Nat) - ↑(2^k:Nat)
  have du : OnGrid k u := Int.dvd_sub
    (Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 (show k ≤ j-1 by omega))) (Int.dvd_refl _)
  have wu := fits (p:=p) (by omega) du (by rw [kk];unfold u;omega)
  have := rn_upper wu (x:=A+H-X) (by unfold u;omega)
  rw [←y] at this
  unfold u at this; omega
end Six
