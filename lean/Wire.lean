import Tables
namespace Six.Wire
open Binary
def Reach (move : List Int → List (List Int)) : Nat → List Int → Prop
  | 0, l => ∃ split, l = start split
  | n+1, l => Reach move n l ∨ ∃ m, Reach move n m ∧ l ∈ move m

def Includes (move : List Int → List (List Int)) (n : Nat) (table : List (List Int)) :=
  ∀ l, Reach move n l → l ∈ table

private theorem extend {move n a b} (h : Includes move n a) (v : Covers move a b)
    (sub : a.all (fun l => b.contains l) = true) : Includes move (n+1) b := by
  intro l hl
  rw [Reach] at hl
  rcases hl with hl|⟨m,hm,he⟩
  · exact List.contains_iff_mem.mp (List.all_eq_true.mp sub l (h _ hl))
  exact v _ (h m hm) l he

theorem depth : Includes (next 8) 4 D4 := by
  have a : Includes (next 8) 0 D0 := by
    rintro l ⟨s,rfl⟩
    cases s <;> decide +kernel
  exact extend (extend (extend (extend a cD1 (by decide +kernel)) cD2 (by decide +kernel))
    cD3 (by decide +kernel)) cD4 (by decide +kernel)

theorem size : Includes step 5 S5 := by
  have a : Includes step 0 S0 := by
    rintro l ⟨s,rfl⟩
    cases s <;> decide +kernel
  exact extend (extend (extend (extend (extend a cS1 (by decide +kernel)) cS2 (by decide +kernel))
    cS3 (by decide +kernel)) cS4 (by decide +kernel)) cS5 (by decide +kernel)

theorem wireEight (l : List Int) (r : Reach (next 8) 4 l ∨ Reach step 5 l)
    (X Y Z : Int) (x : X ∈ l) (y : Y ∈ l) (z : Z ∈ l)
    (wx : Word 8 X) (wy : Word 8 Y) (xy : weak 8 X Y) (yz : weak 8 Y Z) :
    14*(firstTarget 8 3).natAbs < (X+Y+Z-firstTarget 8 3).natAbs*2^24 := by
  apply Nat.lt_of_not_ge
  intro ok
  obtain ⟨a,b,_⟩ := forceProbe (k:=3) (by decide) wx wy xy yz (Or.inl ok)
  change X = hi at a
  change Y = mid at b
  subst X Y
  have pass : good l = true := by
    unfold good
    rw [List.contains_iff_mem.mpr x,List.contains_iff_mem.mpr y]
    exact List.any_eq_true.mpr ⟨Z,z,decide_eq_true ok⟩
  have fail : (!good l) = true := by
    rcases r with r|r
    · exact List.all_eq_true.mp noD4 l (depth _ r)
    exact List.all_eq_true.mp noS5 l (size _ r)
  simp [pass] at fail

theorem legal : Word 8 (3*2^26) ∧ Word 8 (-2^18-3*2^11) ∧ Word 8 (3*2^6-1) ∧
    Word 8 506 ∧ strong 8 (3*2^26) (-2^18-3*2^11) ∧ strong 8 (-2^18-3*2^11) (3*2^6-1) ∧
    ((3*2^26)+(-2^18-3*2^11)+(3*2^6-1))*506 = firstTarget 8 3 := by decide +kernel

example : 14*(firstTarget 8 3).natAbs <
    (102005473280+(-134217728)+(-487424)-firstTarget 8 3).natAbs*2^24 := by
  have r : Reach (next 8) 4 (start true) := by
    simp only [Reach]
    exact .inl (.inl (.inl (.inl ⟨true,rfl⟩)))
  apply wireEight _ (.inl r)
  all_goals decide +kernel
#print axioms legal
#print axioms wireEight
end Six.Wire
