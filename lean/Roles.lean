import Crossing
namespace Six
open Binary
set_option maxHeartbeats 500000
private theorem weakCap {p l : Nat} {x y : Int} (h : weak p x y)
    (u : x.natAbs < 2^(p+l+1)) : y.natAbs ≤ 2^l := by
  unfold weak at h
  split at h
  · simp [h]
  next ne =>
    have := (Nat.log2_lt (show x.natAbs ≠ 0 by omega)).mpr u
    rw [lg_eq] at h
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n:=p))
    rw [←Nat.pow_add,Nat.add_comm]
    exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega))

private theorem weakTail {p : Nat} {x y : Int} (hp : 8 ≤ p) (h : weak p x y) :
    256*y.natAbs ≤ x.natAbs := by
  unfold weak at h
  split at h
  · simp [h]
  next ne =>
    rw [lg_eq] at h
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hp))
      (Nat.le_trans h (Nat.log2_self_le (by omega)))

private theorem dm {u v : Int} (h : u ∣ v) (m : Int) : u ∣ m*v :=
  Int.dvd_trans h ⟨m,Int.mul_comm ..⟩
theorem roles {p k : Nat} (hp : 8 ≤ p) {X Y Z : Int}
    (wx : Word p X) (wy : Word p Y) (xy : weak p X Y) (yz : weak p Y Z)
    (sum : let M : Int := ↑(2^(p+(p+k)):Nat)
           let U : Int := ↑(2^(p+k):Nat)
           let D : Int := ↑(2^k:Nat)
           3*M-10*U-3*D < X+Y+Z ∧ 2*(X+Y+Z) < 2*(3*M-10*U)-5*D) :
    X = 3*↑(2^(p+(p+k)):Nat)-12*↑(2^(p+k):Nat) ∧
    Y = 2*↑(2^(p+k):Nat)-2*↑(2^k:Nat) ∧ Z < 0 := by
  dsimp only at sum
  have n : 256 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have u := Nat.mul_le_mul_right (2^k) n
  have m := Nat.mul_le_mul_right (2^(p+k)) n
  rw [←Nat.pow_add] at u m
  have := Nat.pow_pos (n:=k) (by decide : 0 < 2)
  have lx := weakTail hp xy
  have ly := weakTail hp yz
  have hi : 2^(p+(p+k+1)) ≤ X.natAbs ∧ X.natAbs < 2^(p+(p+k+1)+1) := by
    rw [←Nat.add_assoc p (p+k),Nat.pow_succ,Nat.pow_succ];omega
  have yu := weakCap xy hi.2
  have zu := weakCap (l:=k+1) yz (by rw [Nat.pow_succ,←Nat.add_assoc,Nat.pow_succ];rw [Nat.pow_succ] at yu;omega)
  rw [Nat.pow_succ] at yu zu
  have xd := aboveGrid (l:=p+k+2) wx (by
    rw [←Nat.add_assoc,Nat.pow_succ,Nat.pow_succ];rw [←Nat.add_assoc,Nat.pow_succ] at hi;omega)
  have cut : OnGrid (p+k+2) (3*↑(2^(p+(p+k)):Nat)-12*↑(2^(p+k):Nat)) := by
    apply Int.dvd_sub
    · apply dm; apply Int.natAbs_dvd_natAbs.mp; exact
        (Nat.pow_dvd_pow 2 (show p+k+2 ≤ p+(p+k) by omega))
    · refine ⟨3,?_⟩
      rw [Nat.pow_succ,Nat.pow_succ];omega
  have ex : X = 3*↑(2^(p+(p+k)):Nat)-12*↑(2^(p+k):Nat) := by
    by_cases e : X=3*↑(2^(p+(p+k)):Nat)-12*↑(2^(p+k):Nat)
    · exact e
    have l := grid_sep (Int.dvd_sub xd cut) (by omega)
    rw [Nat.pow_succ,Nat.pow_succ] at l;omega
  have yl : 2^(p+k) ≤ Y.natAbs ∧ Y.natAbs < 2^(p+k+1) := by rw [Nat.pow_succ];omega
  have zl := weakCap yz yl.2
  have yd := aboveGrid (l:=k+1) wy (by rw [←Nat.add_assoc,Nat.pow_succ];omega)
  have ct : OnGrid (k+1) (2*↑(2^(p+k):Nat)-2*↑(2^k:Nat)) := by
    apply Int.dvd_sub
    · apply dm; apply Int.natAbs_dvd_natAbs.mp; exact
        (Nat.pow_dvd_pow 2 (show k+1 ≤ p+k by omega))
    · rw [Nat.pow_succ];exact ⟨1,by omega⟩
  have ey : Y = 2*↑(2^(p+k):Nat)-2*↑(2^k:Nat) := by
    by_cases e : Y = 2*↑(2^(p+k):Nat)-2*↑(2^k:Nat)
    · exact e
    have l := grid_sep (Int.dvd_sub yd ct) (by omega)
    rw [Nat.pow_succ] at l;omega
  exact ⟨ex,ey,by omega⟩
#print axioms roles
end Six

namespace Six
open Binary

def firstTarget (p k : Nat) : Int :=
  let m := (↑(2^(p+(p+(p+(p+k)))):Nat) : Int)
  let u := (↑(2^(p+(p+(p+k))):Nat) : Int)
  let d := (↑(2^(p+(p+k)):Nat) : Int)
  let e := (↑(2^(p+k):Nat) : Int)
  let f := (↑(2^k:Nat) : Int)
  (48*m-160*u-45*d+275*e+12*f)/16

theorem forceProbe {p k : Nat} (hp : 8 ≤ p) {X Y Z : Int}
    (wx : Word p X) (wy : Word p Y) (xy : weak p X Y) (yz : weak p Y Z)
    (good : let delta := (X+Y+Z-firstTarget p k).natAbs
            delta*2^(p+(p+p)) ≤ 14*(firstTarget p k).natAbs ∨
            128*delta ≤ 2^(p+(p+k))) :
    X = 3*↑(2^(p+(p+(p+(p+k)))):Nat)-12*↑(2^(p+(p+(p+k))):Nat) ∧
    Y = 2*↑(2^(p+(p+(p+k))):Nat)-2*↑(2^(p+(p+k)):Nat) ∧ Z < 0 := by
  let d := (X+Y+Z-firstTarget p k).natAbs
  have n : 256 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have up (l : Nat) : 256*2^l ≤ 2^(p+l) := by rw [Nat.pow_add];exact Nat.mul_le_mul_right _ n
  have f := Nat.pow_pos (n:=k) (by decide : 0 < 2)
  have h1 := up k; have h2 := up (p+k); have h3 := up (p+(p+k)); have h4 := up (p+(p+(p+k)))
  have cost : 256*d ≤ 42*2^(p+(p+k)) := by
    rcases good with h|h
    · have t : (firstTarget p k).natAbs ≤ 3*2^(p+(p+(p+(p+k)))) := by
        simp only [firstTarget];omega
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=p+p) (by decide : 0 < 2))
      rw [Nat.mul_assoc 42,Nat.mul_comm (2^(p+(p+k))) (2^(p+p)),←Nat.pow_add, Nat.add_assoc p p,
        Nat.mul_comm 256,Nat.mul_assoc]
      have l := Nat.mul_le_mul_right (2^(p+p)) n
      have v := Nat.mul_le_mul_left d l
      rw [←Nat.pow_add] at v
      unfold d at *;omega
    · unfold d;omega
  apply roles (k:=p+(p+k)) hp wx wy xy yz
  simp only [d,firstTarget] at cost
  dsimp only;omega

example : firstTarget 8 3 = ((3*2^26)+(-2^18-3*2^11)+(3*2^6-1))*506 := by decide
#print axioms forceProbe
end Six

namespace Six
open Binary
example :
    let t := gates 8 true ((3*2^26)*506) ((-2^18-3*2^11)*506) ((3*2^6-1)*506)
    t.1 = 3*2^35-12*2^27 ∧ t.2.1 = 2*2^27-2*2^19 ∧ t.2.2 < 0 := by
  intro t
  exact forceProbe (p:=8) (k:=3) (X:=t.1) (Y:=t.2.1) (Z:=t.2.2)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
end Six
