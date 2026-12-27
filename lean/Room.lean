import Near
namespace Six
open Binary
set_option maxHeartbeats 800000
variable {p k : Nat} {A H V P b c : Int}

theorem coarse (hp : 6 ≤ p) (f : Bool)
    (pa : P.natAbs ≤ 2^(p+(p+(p+k+2))))
    (pb : b.natAbs ≤ 2^(p+(p+k+1)))
    (pc : c.natAbs ≤ 2^(p+(k+1))) :
    let l := if f then c else rn p c
    let z := P-rn p P+rn p b
    let g := b-rn p b+l
    let d := z-rn p z+rn p g
    let H := rn p z+rn p d
    H.natAbs < 2^(p+(p+k+3)) ∧
    (rn p H - (P-rn p P+b)).natAbs < 7*2^(p+k) := by
  intro l z g d H
  have p0 : 0 < p := by omega
  have ea := capRN p0 pa
  have eb := capRN p0 pb
  have ec := capRN p0 pc
  have el : (l-c).natAbs ≤ 2^k ∧ l.natAbs ≤ 2^(p+(k+1)) := by
    rw [Nat.pow_succ] at ec
    cases f <;> simp only [l,Bool.false_eq_true,↓reduceIte] <;> omega
  have hz : z.natAbs ≤ 2^(p+(p+k+2)) := by
    unfold z
    rw [show p+(p+k+2) = p+(p+k+1)+1 by omega,Nat.pow_succ]
    rw [show p+(p+k+2) = p+(p+k+1)+1 by omega,Nat.pow_succ] at ea
    omega
  have hg : g.natAbs ≤ 2^(p+(k+2)) := by
    unfold g
    rw [show p+(k+2)=p+(k+1)+1 by omega,Nat.pow_succ]
    rw [show p+k+1=p+(k+1) by omega] at eb
    omega
  have eg := capRN p0 hg
  have ez := capRN p0 hz
  have hd : d.natAbs ≤ 2^(p+(k+3)) := by
    unfold d
    rw [show p+k+2=p+(k+2) by omega] at ez
    rw [show p+(k+3)=p+(k+2)+1 by omega,Nat.pow_succ]
    omega
  have ed := capRN p0 hd
  have n : 64 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have u := Nat.mul_le_mul_right (2^k) n
  have w := Nat.mul_le_mul_right (2^(p+k)) n
  rw [←Nat.pow_add] at u w
  have n0 := Nat.pow_pos (n:=k) (by decide : 0 < 2)
  have sm : H.natAbs < 2^(p+(p+k+3)) := by
    have t := ez.2;have r := ed.2
    rw [←Nat.add_assoc,Nat.pow_succ,Nat.pow_succ] at t
    rw [←Nat.add_assoc,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ] at r ⊢
    exact Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _) (by omega)
  have er := (capRN p0 (Nat.le_of_lt sm)).1
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ] at er
  have dg := eg.1;have dd := ed.1
  rw [Nat.pow_succ,Nat.pow_succ] at dg
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ] at dd
  have bc : c.natAbs ≤ 2^(p+k)*2 := by rw [←Nat.add_assoc,Nat.pow_succ] at pc;exact pc
  have id : rn p H-(P-rn p P+b) = -(H-rn p H)-(d-rn p d)-(g-rn p g)+l := by
    unfold H d g z;omega
  clear pa pb pc ea eb ec ez ed eg hz hg hd
  refine ⟨sm,?_⟩
  rw [id];omega

private theorem easy {D U M : Nat}
    (du : 64*D ≤ U) (um : 64*U ≤ M) (pos : 0 < D)
    (lo : M ≤ A.natAbs) (pl : M ≤ P.natAbs)
    (all : (P-A).natAbs ≤ 2*U)
    (small : P.natAbs < 2*M → (P-A).natAbs ≤ U ∧
      (b.natAbs+7*D ≤ 2*U ∨ (P-A).natAbs ≤ 49*D))
    (base : P.natAbs < 2*M ∨ 2*M ≤ A.natAbs)
    (near : P.natAbs ≤ M+3*U → b.natAbs ≤ U+3*D)
    (bb : b.natAbs ≤ 2*U) (e : (V-(P-A+b)).natAbs < 7*D) :
    Room M U A V := by
  have bound : V.natAbs < (P-A).natAbs + b.natAbs + 7*D := by omega
  have top (l : P.natAbs < 2*M) : V.natAbs < 3*U := by
    have := small l
    omega
  refine ⟨lo,by omega,fun h => top (by omega),fun d => ⟨?_,?_,?_⟩⟩
  · intro h; have := near (by omega);omega
  · intro h; have t := (small (by omega)).1
    have := near (by omega);omega
  · intro h
    by_cases u : P.natAbs < 2*M
    · exact top u
    omega

theorem gateRoom (hp : 6 ≤ p) (f : Bool)
    (pa : P.natAbs ≤ 2^(p+(p+(p+k+2))))
    (pl : 2^(p+(p+(p+k))) ≤ P.natAbs)
    (pb : b.natAbs ≤ 2^(p+(p+k+1))) (weakB : b.natAbs*2^p ≤ P.natAbs)
    (pc : c.natAbs ≤ 2^(p+(k+1)))
    (near : P.natAbs < 2*2^(p+(p+(p+k))) → 2*2^(p+(p+k)) < b.natAbs+7*2^(p+k) →
      (P-rn p P).natAbs ≤ 49*2^(p+k)) :
    let z := P-rn p P+rn p b
    let d := z-rn p z+rn p (b-rn p b+(if f then c else rn p c))
    let H := rn p z+rn p d
    Room (2^(p+(p+(p+k)))) (2^(p+(p+k))) (rn p P) (rn p H) := by
  have n : 64 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have u := Nat.mul_le_mul_right (2^(p+k)) n
  have m := Nat.mul_le_mul_right (2^(p+(p+k))) n
  rw [←Nat.pow_add] at u m
  have pos : 0 < p := by omega
  have lower (l : Nat) (h : 2^(p+l) ≤ P.natAbs) : 2^(p+l) ≤ (rn p P).natAbs :=
    rn_lower pos (y:=↑(2^(p+l):Nat)) (rn_edge _ pos (by rw [Int.natAbs_ofNat])) h
  refine easy u m (Nat.pow_pos (by decide)) (lower _ pl) pl ?_ ?_ ?_ ?_ ?_
    (coarse hp f pa pb pc).2
  · have v := (capRN pos pa).1
    rw [←Nat.add_assoc,Nat.pow_succ,Nat.pow_succ] at v;omega
  · intro h
    have hh : P.natAbs ≤ 2^(p+(p+(p+k)+1)) := by rw [←Nat.add_assoc,Nat.pow_succ];omega
    have v := (capRN pos hh).1
    rw [Nat.pow_succ] at v
    exact ⟨by omega,by
      by_cases l : b.natAbs+7*2^(p+k) ≤ 2*2^(p+(p+k))
      · exact Or.inl l
      exact Or.inr (near h (by omega))⟩
  · by_cases t : P.natAbs < 2*2^(p+(p+(p+k)))
    · exact Or.inl t
    have l := lower (p+(p+k)+1) (by rw [←Nat.add_assoc,Nat.pow_succ];omega)
    rw [←Nat.add_assoc,Nat.pow_succ] at l;omega
  · intro h
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n:=p))
    rw [Nat.add_mul,Nat.mul_assoc 3,Nat.mul_comm (2^(p+(p+k))) (2^p),Nat.mul_comm (2^(p+k)) (2^p),
        ←Nat.pow_add,←Nat.pow_add];omega
  · rw [←Nat.add_assoc,Nat.pow_succ] at pb;omega
#print axioms gateRoom
end Six
