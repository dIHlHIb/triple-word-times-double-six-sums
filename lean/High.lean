import Crossing
namespace Six
open Binary Twelve
set_option maxHeartbeats 1000000
variable {p k : Nat} {A H V X Y Z : Int}

-- If the move ends exactly on a competing midpoint, the two distances
-- from A sum to 2|V|. The boundary cases need directional bounds.
structure Room (M U : Nat) (A V : Int) : Prop where
  low : M ≤ A.natAbs
  all : 2*V.natAbs < 9*U
  below : A.natAbs < 2*M → V.natAbs < 3*U
  down : (A+V).natAbs < A.natAbs →
    (A.natAbs = M → 2*V.natAbs < 3*U) ∧
    (A.natAbs = M+2*U → 2*V.natAbs < 5*U) ∧
    (A.natAbs = 2*M → V.natAbs < 3*U)

private theorem tie {M U : Nat} (h : Room M U A V)
    (ne : A ≠ X) (nz : X ≠ Z) (az : A ≠ Z)
    (far : 64*U ≤ M)
    (gap : ∀ a b, (a=A ∨ a=X ∨ a=Z) → (b=A ∨ b=X ∨ b=Z) → a ≠ b →
      U ≤ (a-b).natAbs ∧
      (M ≤ a.natAbs → M ≤ b.natAbs → 2*U ≤ (a-b).natAbs) ∧
      (2*M ≤ a.natAbs → 2*M ≤ b.natAbs → 4*U ≤ (a-b).natAbs))
    (edge : (A.natAbs = M ∨ M+2*U ≤ A.natAbs) ∧
      (A.natAbs = M+2*U ∨ A.natAbs ≤ M ∨ M+4*U ≤ A.natAbs) ∧
      (A.natAbs ≤ 2*M ∨ 2*M+4*U ≤ A.natAbs))
    (mid : 2*(A+V) = X+Z) (near : (A+V-X).natAbs ≤ V.natAbs) : False := by
  have ax := gap A X (by simp) (by simp) ne
  have ax' := gap A Z (by simp) (by simp) az
  have xz := gap X Z (by simp) (by simp) nz
  obtain ⟨lo,all,below,down⟩ := h
  -- Both offsets point in the same direction.
  have dir : (A.natAbs < X.natAbs ∧ A.natAbs < Z.natAbs ∧
      X.natAbs+Z.natAbs=2*A.natAbs+2*V.natAbs) ∨
    (X.natAbs < A.natAbs ∧ Z.natAbs < A.natAbs ∧
      X.natAbs+Z.natAbs+2*V.natAbs=2*A.natAbs ∧ (A+V).natAbs < A.natAbs) := by
    clear ax ax' xz edge below down nz
    omega
  have distances : (A-X).natAbs = (A.natAbs-X.natAbs)+(X.natAbs-A.natAbs) ∧
      (A-Z).natAbs = (A.natAbs-Z.natAbs)+(Z.natAbs-A.natAbs) ∧
      (X-Z).natAbs = (X.natAbs-Z.natAbs)+(Z.natAbs-X.natAbs) := by
    clear ax ax' xz edge below down nz dir
    have sep (a b : Int) (same : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) :
        (a-b).natAbs=(a.natAbs-b.natAbs)+(b.natAbs-a.natAbs) := by
      clear mid near ne az; omega
    exact ⟨sep _ _ (by omega),sep _ _ (by omega),sep _ _ (by omega)⟩
  clear mid near gap ne nz az
  generalize A.natAbs = a, X.natAbs = x, Z.natAbs = z, V.natAbs = v, (A+V).natAbs = w,
    (A-X).natAbs = d, (A-Z).natAbs = e, (X-Z).natAbs = f at *
  have total (k : Nat) (h : k ≤ d) (i : k ≤ e) (j : k ≤ f)
      (u : a < x ∧ a < z ∨ x < a ∧ z < a) : 3*k ≤ d+e := by
    clear ax ax' xz dir down below edge
    omega
  rcases dir with up|dn
  · have top := total (2*U) (ax.2.1 lo (by omega)) (ax'.2.1 lo (by omega))
      (xz.2.1 (by omega) (by omega)) (.inl ⟨up.1,up.2.1⟩)
    by_cases b : a < 2*M
    · have := below b;clear ax ax' xz edge;omega
    have l : 2*M ≤ a := by omega
    have := total (4*U) (ax.2.2 l (by omega)) (ax'.2.2 l (by omega))
      (xz.2.2 (by omega) (by omega)) (.inl ⟨up.1,up.2.1⟩)
    clear ax ax' xz edge;omega
  have dd := down dn.2.2.2
  clear down
  have m1 := total U ax.1 ax'.1 xz.1 (.inr ⟨dn.1,dn.2.1⟩)
  have m2 (l : M ≤ x) (r : M ≤ z) := total (2*U) (ax.2.1 lo l)
    (ax'.2.1 lo r) (xz.2.1 l r) (.inr ⟨dn.1,dn.2.1⟩)
  have m4 (l : 2*M ≤ x) (r : 2*M ≤ z) := total (4*U) (ax.2.2 (by omega) l)
    (ax'.2.2 (by omega) r) (xz.2.2 l r) (.inr ⟨dn.1,dn.2.1⟩)
  have dist : d=a-x ∧ e=a-z ∧ d+e=2*v ∧ (f=x-z ∨ f=z-x) := by
    clear ax ax' xz edge dd below;omega
  clear distances
  by_cases b : a ≤ 2*M
  · have sm : v < 3*U := by omega
    clear m4 below
    by_cases l : x < M
    · have aux := ax'.2.1 lo; clear ax ax'
      have := xz.1;clear xz;omega
    have aux := ax.2.1 lo (by omega);clear ax ax'
    have := xz.1;clear xz;omega
  have l : 2*M+4*U ≤ a := by omega
  have lx : M ≤ x := by omega
  have lz : M ≤ z := by omega
  have ax4 := ax.2.2 (by omega)
  have az4 := ax'.2.2 (by omega)
  have := xz.2.1 lx lz
  clear ax ax' xz
  omega

private theorem separate {l : Nat} (_hp : 0 < p)
    (wa : Word p A) (wx : Word p X) (ne : A ≠ X)
    (ha : 2^(p+l) ≤ 2*A.natAbs) (hx : 2^(p+l) ≤ 2*X.natAbs) :
    2^l ≤ (A-X).natAbs :=
  grid_sep (Int.dvd_sub (aboveGrid wa ha) (aboveGrid wx hx)) (by omega)

theorem stable (hp : 6 ≤ p) (hk : 0 < k)
    (wa : Word p A) (v : V = rn p H) (x : X = rn p (A+V)) (y : Y = rn p (A+H-X))
    (h : Room (2^(p+(p+k))) (2^(p+k)) A V)
    (sm : H.natAbs < 2^(p+(k+3))) : strong p X Y := by
  have pos : 0 < p := by omega
  by_cases eq : A = X
  · rw [show A+H-X = H by omega,←v] at y
    unfold strong;rw [y,←eq,←x,eq]
  have wx : Word p X := by rw [x];exact idempotent pos _
  have near := nearest_word pos wa (A+V)
  rw [←x,show A+V-A=V by omega] at near
  unfold strong
  apply Classical.byContradiction;intro bad
  obtain ⟨z,wz,nz,empty,dir⟩ := closest p X _ (idempotent pos _) (Ne.symm bad)
  have rz := nearest_word pos wz (A+V)
  rw [←x] at rz
  have ry := nearest_word pos wx (X+Y)
  rw [show X+Y-X=Y by omega] at ry
  have boundY := nearest_word pos (show Word p 0 from rn_zero p) (A+H-X)
  rw [←y] at boundY
  let U := 2^(p+k)
  let M := 2^(p+(p+k))
  have far : 64*U ≤ M := by
    unfold U M;rw [Nat.pow_add 2 p (p+k)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hp)
  have sh := shift_lt pos sm
  have ww := mesh p H
  rw [←v] at ww
  have mh := Nat.pow_le_pow_right (by decide : 0 < 2) (show shift p H+2 ≤ p+k by omega)
  rw [Nat.pow_succ,Nat.pow_succ] at mh
  change _ ≤ U at mh
  have lo : M ≤ A.natAbs := h.low
  have hh : 2*V.natAbs < 9*U := h.all
  have yz : (X < z ∧ z ≤ X+2*Y) ∨ (X+2*Y ≤ z ∧ z < X) := by
    clear ww rz near boundY hh lo; omega
  clear ry dir
  have lx : M ≤ 2*X.natAbs := by omega
  have lz : M ≤ 2*z.natAbs := by
    clear rz
    have xy : Y.natAbs ≤ 10*U := by clear yz lx; omega
    clear ww boundY
    omega
  have gapZ : U ≤ (z-X).natAbs := separate pos wz wx (Ne.symm nz) lz lx
  obtain ⟨j,d⟩ := (gap pos wx wz nz).2 empty
  have fine : shift p H + 2 ≤ j := by
    apply Nat.le_of_not_gt; intro e
    have := Nat.pow_le_pow_right (by decide : 0 < 2) e
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ] at this
    have := Nat.pow_pos (n:=j) (by decide : 0 < 2); omega
  have ax := Int.dvd_sub (aboveGrid (l:=p+k) wa (by unfold M at lo;omega)) (aboveGrid wx lx)
  have close : 2*(A+H-X-Y).natAbs ≤ (A+H-X).natAbs := by
    have f := relative p (A+H-X)
    rw [←y] at f
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ p by omega))) f
  have mid := atMid hp d eq (grid_weaken ax (by omega)) v y near
    (by clear boundY hh lo lx lz near;omega) (by clear ww close boundY hh lo lx lz rz;omega) fine
  have rnear := near
  clear rz near
  have sign : 2*(A+V)=X+z := by clear lx lz lo hh rnear;omega
  clear boundY close
  by_cases az : A = z
  · have jk : p+1 ≤ j := by
      apply Nat.le_of_not_gt;intro e
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ p+k by omega)
      rw [Nat.pow_succ] at this
      unfold U at gapZ;omega
    obtain ⟨l,hl⟩ : ∃ l, j=p+l+1 := ⟨j-p-1,by omega⟩
    rw [hl,Nat.pow_succ] at mid d
    have m : shift p H ≤ l+1 := by
      apply shift_lt pos
      rw [←Nat.add_assoc,Nat.pow_succ]
      omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) m
    rw [Nat.pow_succ] at this
    have ey := edge_cap hp (k:=l) (x:=A+H-X) (by omega)
    rw [←y] at ey
    exact bad (by rw [show X+Y=A+V by omega,←x])
  clear mid d ww yz gapZ
  apply tie (U:=U) (M:=M) h eq nz az far
  · intro a b ha hb ne
    have w (t : Int) (e : t=A ∨ t=X ∨ t=z) : Word p t ∧ M ≤ 2*t.natAbs := by
      rcases e with rfl|rfl|rfl <;> exact ⟨by assumption,by omega⟩
    obtain ⟨a',al⟩ := w _ ha
    obtain ⟨b',bl⟩ := w _ hb
    refine ⟨separate pos a' b' ne al bl,?_,?_⟩
    · intro la lb
      have f : 2^(p+(p+k+1)) = M*2 := by rw [←Nat.add_assoc,Nat.pow_succ]
      have := separate (l:=p+k+1) pos a' b' ne (by omega) (by omega)
      rw [Nat.pow_succ] at this;unfold U;omega
    intro la lb
    have f : 2^(p+(p+k+2)) = M*2*2 := by rw [←Nat.add_assoc,Nat.pow_succ,Nat.pow_succ]
    have := separate (l:=p+k+2) pos a' b' ne (by omega) (by omega)
    rw [Nat.pow_succ,Nat.pow_succ] at this;unfold U;omega
  · have step (l : Nat) (hl : 2^(p+l) ≤ 2*A.natAbs) :
        2^l ∣ A.natAbs := Int.natAbs_dvd_natAbs.mpr (aboveGrid wa hl)
    have da := step (p+k+1) (by rw [←Nat.add_assoc,Nat.pow_succ];unfold M at lo;omega)
    have dm : 2^(p+k+1) ∣ M := Nat.pow_dvd_pow _ (by omega)
    have dg := Nat.dvd_sub da dm
    have dv := Nat.dvd_sub dg (Nat.dvd_refl _)
    rw [Nat.pow_succ] at dg dv
    have := fun h => Nat.le_of_dvd h dg
    have := fun h => Nat.le_of_dvd h dv
    refine ⟨by unfold U;omega,by unfold U;omega,?_⟩
    by_cases b : A.natAbs ≤ 2*M
    · exact .inl b
    have da' := step (p+k+2) (by rw [←Nat.add_assoc,Nat.pow_succ,Nat.pow_succ];unfold M at b;omega)
    have dm' : 2^(p+k+2) ∣ 2*M := by unfold M;rw [Nat.mul_comm,←Nat.pow_succ];exact Nat.pow_dvd_pow _ (by omega)
    have := Nat.le_of_dvd (show 0 < A.natAbs-2*M by omega) (Nat.dvd_sub da' dm')
    rw [Nat.pow_succ,Nat.pow_succ] at this;unfold U;omega
  · exact sign
  · exact rnear
end Six
