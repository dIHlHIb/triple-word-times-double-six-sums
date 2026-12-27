import High
namespace Six
open Binary
set_option maxHeartbeats 700000
variable {p k i j : Nat} {x y a b c : Int}

private theorem arithmetic {N X Y I J : Nat} (_hp : 64 ≤ N)
    (hx : N*I ≤ X) (hy : N*J ≤ Y) (uy : Y < 2*(N*J))
    (l : 2*(N*J) < Y+7*J) (hi : X*Y < 2*(N*(N*(I*J)))) :
    X*Y ≤ N*I*Y+(X-N*I)*(2*(N*J)) ∧
    N*I*Y+(X-N*I)*(2*(N*J)) ≤ X*Y+49*(I*J) := by
  have d : (X-N*I)*Y < 7*I*(N*J) := by
    have h := Nat.mul_le_mul_left (N*I) (Nat.le_of_lt l)
    rw [Nat.mul_add,Nat.mul_left_comm _ 2,show N*I*(N*J) = N*(N*(I*J)) by ac_rfl,
      show N*I*(7*J)=7*I*(N*J) by ac_rfl] at h
    have := Nat.mul_le_mul_right Y hx; rw [Nat.sub_mul];omega
  have e : X-N*I ≤ 7*I := Nat.le_of_lt
    (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hy) d))
  have f := Nat.mul_le_mul e (show 2*(N*J)-Y ≤ 7*J by omega)
  rw [Nat.mul_sub,Nat.sub_mul _ _ Y,show 7*I*(7*J)=49*(I*J) by
    rw [show 49=7*7 by decide];ac_rfl] at f
  have g := Nat.mul_le_mul_left (X-N*I) (Nat.le_of_lt uy)
  rw [Nat.sub_mul _ _ Y] at g
  have := Nat.mul_le_mul_right Y hx; omega

theorem nearTwo (hp : 6 ≤ p) (wx : Word p x) (wy : Word p y)
    (sum : i+j=p+k)
    (hx : 2^(p+i) ≤ x.natAbs) (hy : 2^(p+j) ≤ y.natAbs)
    (uy : y.natAbs < 2^(p+j+1))
    (lo : 2*2^(p+(p+k)) < 2^i*y.natAbs + 7*2^(p+k))
    (hi : (x*y).natAbs < 2*2^(p+(p+(p+k)))) :
    (x*y-rn p (x*y)).natAbs ≤ 49*2^(p+k) := by
  have n : 64 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have eq : 2^i*2^j = 2^(p+k) := by rw [←Nat.pow_add,sum]
  have ex : 2^i*2^(p+j) = 2^(p+(p+k)) := by rw [←Nat.pow_add,Nat.add_left_comm,sum]
  have l : 2*2^(p+j) < y.natAbs+7*2^j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    rw [Nat.mul_add,Nat.mul_left_comm,ex,Nat.mul_left_comm _ 7,eq];exact lo
  let t := 2^(p+i)*y.natAbs+(x.natAbs-2^(p+i))*(2*2^(p+j))
  have ht : (x*y).natAbs ≤ t ∧ t ≤ (x*y).natAbs + 49*2^(p+k) := by
    unfold t
    rw [Int.natAbs_mul] at hi ⊢
    rw [Nat.pow_add 2 p (p+(p+k)),Nat.pow_add 2 p (p+k),←eq] at hi
    rw [Nat.pow_succ,Nat.mul_comm] at uy
    rw [Nat.pow_add 2 p i] at hx ⊢
    rw [Nat.pow_add 2 p j] at hy uy l ⊢
    rw [←eq]
    exact arithmetic n hx hy uy l hi
  have dt : 2^(p+(p+k)+1) ∣ t := by
    have dy := Int.natAbs_dvd_natAbs.mpr (aboveGrid (l:=j+1) wy
      (by rw [←Nat.add_assoc,Nat.pow_succ];omega))
    have dx := Int.natAbs_dvd_natAbs.mpr (aboveGrid (l:=i) wx (by omega))
    rw [Int.natAbs_ofNat] at dx dy
    apply Nat.dvd_add
    · rw [show p+(p+k)+1=p+i+(j+1) by omega,Nat.pow_add 2 (p+i)]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) dy
    rw [show p+(p+k)+1=i+(p+j+1) by omega,Nat.pow_add 2 i (p+j+1),Nat.pow_succ,
      Nat.mul_comm _ 2]
    exact Nat.mul_dvd_mul (Nat.dvd_sub dx (Nat.pow_dvd_pow _ (by omega))) (Nat.dvd_refl _)
  have top : t ≤ 2^(p+(p+(p+k)+1)) := by
    have u := Nat.mul_le_mul_right (2^(p+k)) n
    rw [←Nat.pow_add] at u
    have g := Nat.dvd_sub dt (Nat.pow_dvd_pow 2
      (show p+(p+k)+1 ≤ p+(p+(p+k)+1) by omega))
    rw [←Nat.add_assoc p (p+(p+k)),Nat.pow_succ,Nat.pow_succ] at g
    rw [←Nat.add_assoc p (p+(p+k)),Nat.pow_succ]
    have := fun h => Nat.le_of_dvd h g;omega
  let z : Int := if x*y < 0 then -↑t else ↑t
  have absZ : z.natAbs = t := by unfold z;split <;> simp
  have dz : OnGrid (p+(p+k)+1) z := Int.natAbs_dvd_natAbs.mp (by rw [absZ,Int.natAbs_ofNat];exact dt)
  have wz := fits (p:=p) (by omega) dz (by omega)
  have := nearest_word (by omega) wz (x*y)
  unfold z at this;split at this <;> omega
#print axioms stable
#print axioms nearTwo
end Six
