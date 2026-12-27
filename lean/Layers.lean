import Roles
namespace Six.Wire
open Binary

def choices : List Int → List (Int × List Int)
  | [] => []
  | x::xs => (x,xs)::(choices xs).map (fun z => (z.1,x::z.2))

-- Unmatched occurrences remain. Every gate gets to keep its residual,
-- even when it consumes the unsplit last product.
def layer (p : Nat) : Nat → List Int → List (List Int)
  | 0, l => [l]
  | _+1, [] => [[]]
  | n+1, a::l =>
    (layer p n l).map (a::·) ++ (choices l).flatMap (fun z =>
      let s := S p a z.1
      (layer p n z.2).map (s.1::s.2::·))

def sort : List Int → List Int
  | [] => []
  | a::l => put a (sort l)
where
  put (a : Int) : List Int → List Int
    | [] => [a]
    | b::l => if a ≤ b then a::b::l else b::put a l

def next (p : Nat) (l : List Int) := (layer p l.length l).map sort

def start (split : Bool) :=
  let a := (3*2^26:Int)*506
  let b := (-2^18-3*2^11:Int)*506
  let c := (3*2^6-1:Int)*506
  sort ([rn 8 a,a-rn 8 a,rn 8 b,b-rn 8 b] ++
    if split then [rn 8 c,c-rn 8 c] else [c])

def hi : Int := 3*2^35-12*2^27
def mid : Int := 2*2^27-2*2^19
def good (l : List Int) : Bool :=
  l.contains hi && l.contains mid && l.any (fun z =>
    decide ((hi+mid+z-firstTarget 8 3).natAbs*2^24 ≤ 14*(firstTarget 8 3).natAbs))

-- Each row of the certificate covers all choices.
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def single (p : Nat) : List Int → List (List Int)
  | [] => [[]]
  | a::l => (single p l).map (a::·) ++ (choices l).map (fun z =>
      let s := S p a z.1
      s.1::s.2::z.2)

def step (l : List Int) := (single 8 l).map sort

def checkRow (move : List Int → List (List Int)) (l : List Int) (table : List (List Int)) :=
  (move l).all (fun m => table.contains m)

def Covers (move : List Int → List (List Int)) (a b : List (List Int)) :=
  ∀ l ∈ a, ∀ m ∈ move l, m ∈ b

theorem checked {move b} {a : List (List Int)} (ok : a.all (fun l => checkRow move l b) = true) :
    Covers move a b := by
  intro l hl m hm
  have t := List.all_eq_true.mp ok l hl
  exact List.contains_iff_mem.mp (List.all_eq_true.mp t m hm)

end Six.Wire
