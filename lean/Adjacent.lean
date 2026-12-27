import Room
namespace Six
open Binary
set_option maxHeartbeats 600000

def Good (p : Nat) (t : Int × Int × Int) :=
  Word p t.1 ∧ Word p t.2.1 ∧ Word p t.2.2 ∧ strong p t.1 t.2.1 ∧ strong p t.2.1 t.2.2

theorem normalized {p i j k : Nat} (hp : 6 ≤ p) (f : Bool) {x a b y : Int}
    (wx : Word p x) (wy : Word p y) (_hk : 0 < k) (sum : i+j=p+k)
    (hx : 2^(p+i) ≤ x.natAbs ∧ x.natAbs < 2^(p+i+1))
    (hy : 2^(p+j) ≤ y.natAbs ∧ y.natAbs < 2^(p+j+1))
    (ha : a.natAbs ≤ 2^i) (hb : b.natAbs*2^p ≤ a.natAbs) :
    Good p (gates p f (x*y) (a*y) (b*y)) := by
  have pl := Nat.mul_le_mul hx.1 hy.1
  have pu := Nat.mul_le_mul (Nat.le_of_lt hx.2) (Nat.le_of_lt hy.2)
  have au := Nat.mul_le_mul ha (Nat.le_of_lt hy.2)
  have ab := Nat.mul_le_mul_right y.natAbs ha
  have bu := Nat.mul_le_mul_right y.natAbs hb
  rw [Nat.mul_right_comm,←Int.natAbs_mul,←Int.natAbs_mul] at bu
  rw [←Nat.pow_add,show p+i+(p+j) = p+(p+(p+k)) by omega,←Int.natAbs_mul] at pl
  rw [←Nat.pow_add,show p+i+1+(p+j+1) = p+(p+(p+k+2)) by omega,←Int.natAbs_mul] at pu
  rw [←Nat.pow_add,show i+(p+j+1)=p+(p+k+1) by omega,←Int.natAbs_mul] at au
  have bb : (b*y).natAbs ≤ 2^(p+(k+1)) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n:=p))
    rw [←Nat.pow_add,show p+(k+1)+p=p+(p+k+1) by omega];omega
  have weakA := Nat.mul_le_mul_right (2^p) ab
  rw [Nat.mul_right_comm (2^i),←Nat.pow_add,Nat.add_comm i p,←Int.natAbs_mul] at weakA
  have r := gateRoom hp f pu pl au (Nat.le_trans weakA
    (by rw [Int.natAbs_mul];exact Nat.mul_le_mul_right _ hx.1)) bb
    (fun h l => nearTwo hp wx wy sum hx.1 hy.1 hy.2 (by rw [Int.natAbs_mul] at l;omega) h)
  let A := rn p (x*y)
  let z := x*y-A+rn p (a*y)
  let d := z-rn p z + rn p (a*y-rn p (a*y)+(if f then b*y else rn p (b*y)))
  let H := rn p z+rn p d
  let v := rn p H
  let X := rn p (A+v)
  let u := A+v-X
  let w := H-v
  let Y := rn p (u+w)
  have pos : 0 < p := by omega
  have wa : Word p A := idempotent pos _
  have vw : Word p v := idempotent pos _
  have ww : Word p w := residual pos (idempotent pos _) (idempotent pos _)
  have uw : Word p u := residual pos wa vw
  change Good p (X,Y,u+w-Y)
  refine ⟨idempotent pos _,idempotent pos _,residual pos uw ww,?_,?_⟩
  · have sy : Y = rn p (A+H-X) := by unfold Y;rw [show u+w=A+H-X by unfold u w;omega]
    exact stable hp (by omega : 0 < p+k) wa (V:=v) (X:=X) rfl rfl sy r (coarse hp f pu au bb).1
  change rn p (Y+(u+w-Y)) = Y
  rw [show Y+(u+w-Y)=u+w by omega]

private theorem shrink {p : Nat} (hp : 0 < p) (f : Bool) (a b c : Int) (l : Nat)
    (h : Good p (gates p f (a*2^l) (b*2^l) (c*2^l))) : Good p (gates p f a b c) := by
  have ne : (2:Int)^l ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  have e : gates p f (a*2^l) (b*2^l) (c*2^l) =
      ((gates p f a b c).1*2^l,(gates p f a b c).2.1*2^l,(gates p f a b c).2.2*2^l) := by
    cases f <;> simp only [gates,S,Bool.false_eq_true,↓reduceIte,←Int.add_mul,←Int.sub_mul,rn_scale hp]
  rw [e] at h
  simp only [Good,Word,strong,←Int.add_mul,rn_scale hp] at h
  exact ⟨Int.eq_of_mul_eq_mul_right ne h.1,Int.eq_of_mul_eq_mul_right ne h.2.1,
    Int.eq_of_mul_eq_mul_right ne h.2.2.1,Int.eq_of_mul_eq_mul_right ne h.2.2.2.1,
    Int.eq_of_mul_eq_mul_right ne h.2.2.2.2⟩

theorem adjacent {p : Nat} (hp : 6 ≤ p) (f : Bool) {x a b y : Int}
    (wx : Word p x) (wy : Word p y) (ha : weak p x a) (hb : weak p a b) :
    Good p (gates p f (x*y) (a*y) (b*y)) := by
  by_cases zero : x=0
  · simp [weak,zero] at ha
    simp [weak,ha] at hb
    simp [zero,ha,hb,gates,S,Good,Word,strong,rn_zero]
  by_cases zy : y=0
  · simp [zy,gates,S,Good,Word,strong,rn_zero]
  let n := p+p
  have pos : 0 < p := by omega
  have scale (u : Int) (w : Word p u) : Word p (u*2^n) := by
    unfold Word at *; rw [rn_scale pos,w]
  have high (u : Int) (e : u ≠ 0) :
      2^(p+(p+u.natAbs.log2)) ≤ (u*2^n).natAbs ∧
        (u*2^n).natAbs < 2^(p+(p+u.natAbs.log2)+1) := by
    rw [Int.natAbs_mul,abs_two,show p+(p+u.natAbs.log2)=u.natAbs.log2+n by unfold n;omega,
      show u.natAbs.log2+n+1=u.natAbs.log2+1+n by omega,Nat.pow_add 2 _ n,Nat.pow_add 2 _ n]
    exact ⟨Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega)),
      Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (by decide))⟩
  have aa : (a*2^n).natAbs ≤ 2^(p+x.natAbs.log2) := by
    simp [weak,zero,lg_eq] at ha
    rw [Int.natAbs_mul,abs_two,Nat.pow_add 2 p x.natAbs.log2,show n=p+p by rfl,Nat.pow_add 2 p p,
      ←Nat.mul_assoc,Nat.mul_comm (2^p) (2^x.natAbs.log2)]
    exact Nat.mul_le_mul_right _ ha
  have bb : (b*2^n).natAbs*2^p ≤ (a*2^n).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_mul,Nat.mul_right_comm]
    apply Nat.mul_le_mul_right
    unfold weak at hb; rw [lg_eq] at hb
    split at hb
    · simp [hb]
    exact Nat.le_trans hb (Nat.log2_self_le (by omega))
  have h := normalized hp f (scale x wx) (scale y wy)
    (by omega : 0 < p+x.natAbs.log2+y.natAbs.log2) (by omega) (high x zero) (high y zy) aa bb
  have m (t : Int) : t*2^n*(y*2^n) = t*y*2^(n+n) := by
    have pow (k : Nat) : (2:Int)^(n+k) = 2^n*2^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [←Nat.add_assoc,Int.pow_succ,ih,Int.pow_succ,Int.mul_assoc]
    rw [pow];ac_rfl
  rw [m,m,m] at h
  exact shrink pos _ _ _ _ _ h
#print axioms adjacent
end Six

namespace Six
open Binary
theorem probeGood (f : Bool) :
    Good 8 (gates 8 f ((3*2^26)*506) ((-2^18-3*2^11)*506) ((3*2^6-1)*506)) :=
  adjacent (by decide) f (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
example : Good 6 (gates 6 false (64*0) (1*0) (0*0)) :=
  adjacent (by decide) false (by decide) (by decide) (by decide) (by decide)
#print axioms probeGood
end Six
