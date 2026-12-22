module

public import Lean

@[expose] public section

namespace Erdos64.M9

/-! ## Exact graph, path and torso contract -/

abbrev Vertex := Fin 29
open scoped List

structure Graph where
  Adj : Vertex → Vertex → Prop
  symm : ∀ ⦃u v⦄, Adj u v → Adj v u
  loopless : ∀ v, ¬ Adj v v
  decAdj : DecidableRel Adj

instance (J : Graph) : DecidableRel J.Adj := J.decAdj

/-- The list contains all vertices traversed before the final target. -/
def To (A : Vertex → Vertex → Prop) : List Vertex → Vertex → Prop
  | [], _ => True
  | a :: as, d => A a (as.headD d) ∧ To A as d

/-- A path with distinct vertices, including the final target. -/
def Path (A : Vertex → Vertex → Prop) (u v : Vertex) (xs : List Vertex) : Prop :=
  xs.headD v = u ∧ To A xs v ∧ (xs ++ [v]).Nodup

def PathLength (A : Vertex → Vertex → Prop) (u v : Vertex) (n : Nat) : Prop :=
  ∃ xs, Path A u v xs ∧ xs.length = n

/-- Undirected simple cycle. The list has one entry per vertex and per edge. -/
def CycleLength (A : Vertex → Vertex → Prop) (n : Nat) : Prop :=
  ∃ a : Vertex, ∃ xs : List Vertex,
    3 ≤ n ∧ (a :: xs).length = n ∧ (a :: xs).Nodup ∧ To A (a :: xs) a

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (finList n).map Fin.succ

def degree (J : Graph) (v : Vertex) : Nat :=
  ((finList 29).filter (fun w => decide (J.Adj v w))).length

def XLength (n : Nat) : Prop := n = 1 ∨ (5 ≤ n ∧ n ≤ 9) ∨ (13 ≤ n ∧ n ≤ 25)

def RLength (n : Nat) : Prop := (5 ≤ n ∧ n ≤ 8) ∨ (13 ≤ n ∧ n ≤ 24)

/-- Exact 29-vertex contract; the three ports are parameters, not fixed labels. -/
structure J29 (J : Graph) (x y r : Vertex) : Prop where
  xyDistinct : x ≠ y
  xrDistinct : x ≠ r
  yrDistinct : y ≠ r
  xDegree : degree J x = 2
  yDegree : degree J y = 2
  rDegree : degree J r = 2
  ordinaryDegree : ∀ v, v ≠ x → v ≠ y → v ≠ r → 3 ≤ degree J v
  noC4 : ¬ CycleLength J.Adj 4
  noC8 : ¬ CycleLength J.Adj 8
  noC16 : ¬ CycleLength J.Adj 16
  xyLengths : ∀ n, PathLength J.Adj x y n → XLength n
  rxLengths : ∀ n, PathLength J.Adj r x n → RLength n
  ryLengths : ∀ n, PathLength J.Adj r y n → RLength n

def WithoutXY (J : Graph) (x y : Vertex) (u v : Vertex) : Prop :=
  J.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))

def ShortestLength (A : Vertex → Vertex → Prop) (u v : Vertex) (n : Nat) : Prop :=
  PathLength A u v n ∧ ∀ k, PathLength A u v k → n ≤ k

/-- If the alternate x--y geodesic exists in the exact J29 torso with xy present,
its number of edges cannot be nine. No connectivity or cubicity premise is used. -/
theorem shortest_withoutXY_ne_nine {J : Graph} {x y r : Vertex}
    (hJ : J29 J x y r) (hxy : J.Adj x y) {n : Nat}
    (hmin : ShortestLength (WithoutXY J x y) x y n) : n ≠ 9 := by
  sorry

end Erdos64.M9
