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

/-! ## Path operations and the anchor -/

theorem to_append {A : Vertex → Vertex → Prop} {xs ys : List Vertex} {d : Vertex}
    (h : To A xs (ys.headD d)) (z : To A ys d) : To A (xs ++ ys) d := by
  induction xs with
  | nil => exact z
  | cons a as ih =>
    refine ⟨?_, ih h.2⟩
    cases as <;> exact h.1

theorem to_mono {A B : Vertex → Vertex → Prop} {xs : List Vertex} {d : Vertex}
    (f : ∀ u v, A u v → B u v) (h : To A xs d) : To B xs d := by
  induction xs with
  | nil => trivial
  | cons a as ih => exact ⟨f _ _ h.1, ih h.2⟩

theorem withoutXY_symm {J : Graph} {x y u v : Vertex}
    (h : WithoutXY J x y u v) : WithoutXY J x y v u := by
  refine ⟨J.symm h.1, ?_⟩
  rintro (⟨a, b⟩ | ⟨a, b⟩)
  · exact h.2 (Or.inr ⟨b, a⟩)
  · exact h.2 (Or.inl ⟨b, a⟩)

theorem headD_append_aux (xs ys : List Vertex) (v : Vertex) :
    (xs ++ ys).headD v = xs.headD (ys.headD v) := by
  cases xs <;> rfl

theorem to_append_iff {A : Vertex → Vertex → Prop} {xs ys : List Vertex} {d : Vertex} :
    To A (xs ++ ys) d ↔ To A xs (ys.headD d) ∧ To A ys d := by
  induction xs with
  | nil => simp [To]
  | cons a as ih =>
    change A a ((as ++ ys).headD d) ∧ To A (as ++ ys) d ↔
      (A a (as.headD (ys.headD d)) ∧ To A as (ys.headD d)) ∧ To A ys d
    rw [headD_append_aux, ih, and_assoc]

theorem to_reverse_extend {A : Vertex → Vertex → Prop}
    (sym : ∀ u v, A u v → A v u) {xs : List Vertex} {v w : Vertex}
    (h : To A xs v) (e : A (xs.headD v) w) : To A (v :: xs.reverse) w := by
  induction xs generalizing w with
  | nil => exact ⟨e, trivial⟩
  | cons a as ih =>
    rw [List.reverse_cons, ← List.cons_append]
    exact to_append (ih h.2 (sym _ _ h.1)) ⟨e, trivial⟩

theorem path_reverse {A : Vertex → Vertex → Prop} {u v : Vertex} {xs : List Vertex}
    (sym : ∀ a b, A a b → A b a) (h : Path A u v xs) :
    ∃ ys, Path A v u ys ∧ ys.length = xs.length := by
  rcases h with ⟨head, walk, nd⟩
  cases xs with
  | nil =>
    change v = u at head
    subst u
    exact ⟨[], ⟨rfl, trivial, by simp⟩, rfl⟩
  | cons a as =>
    change a = u at head
    subst u
    refine ⟨v :: as.reverse, ⟨rfl, to_reverse_extend sym walk.2 (sym _ _ walk.1), ?_⟩, by simp⟩
    have rev : ((a :: as) ++ [v]).reverse = (v :: as.reverse) ++ [a] := by
      simp [List.reverse_append, List.reverse_cons]
    rw [← rev, List.Nodup, List.pairwise_reverse]
    exact nd.imp (fun neq => Ne.symm neq)

theorem path_split {A : Vertex → Vertex → Prop} {u v a : Vertex} {ls rs : List Vertex}
    (h : Path A u v (ls ++ a :: rs)) : Path A u a ls ∧ Path A a v (a :: rs) := by
  rcases h with ⟨head, route, nd⟩
  have hh := to_append_iff.mp route
  have hn := List.pairwise_append.mp (show (ls ++ (a :: rs ++ [v])).Nodup by
    simpa only [List.append_assoc] using nd)
  refine ⟨⟨?_, hh.1, ?_⟩, ⟨rfl, hh.2, hn.2.1⟩⟩
  · simpa only [headD_append_aux, List.headD_cons] using head
  · apply List.pairwise_append.mpr
    refine ⟨hn.1, by simp, ?_⟩
    intro b hb c hc
    have eq : c = a := by simpa using hc
    subst c
    exact hn.2.2 b hb a (by simp)

theorem mem_split_aux {a : Vertex} {xs : List Vertex} (h : a ∈ xs) :
    ∃ ls rs, xs = ls ++ a :: rs := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with (rfl | hm)
    · exact ⟨[], bs, rfl⟩
    · obtain ⟨ls, rs, eq⟩ := ih hm
      exact ⟨b :: ls, rs, by simp only [List.cons_append, ← eq]⟩

theorem anchor_avoids_r {J : Graph} {x y r : Vertex} (hJ : J29 J x y r)
    {xs : List Vertex} (h : Path (WithoutXY J x y) x y xs) (hn : xs.length = 9) :
    r ∉ xs ++ [y] := by
  intro hr
  rcases List.mem_append.mp hr with hm | hy
  · obtain ⟨ls, rs, heq⟩ := mem_split_aux hm
    subst xs
    have pp := path_split h
    have s : ∀ u v, WithoutXY J x y u v → J.Adj u v := fun _ _ z => z.1
    have one : Path J.Adj x r ls := ⟨pp.1.1, to_mono s pp.1.2.1, pp.1.2.2⟩
    obtain ⟨rev, pr, hrev⟩ := path_reverse (fun _ _ e => J.symm e) one
    have hx := hJ.rxLengths rev.length ⟨rev, pr, rfl⟩
    have hy := hJ.ryLengths (r :: rs).length ⟨r :: rs,
      ⟨pp.2.1, to_mono s pp.2.2.1, pp.2.2.2⟩, rfl⟩
    rw [List.length_append] at hn
    unfold RLength at hx hy
    omega
  · exact hJ.yrDistinct (by simpa [eq_comm] using hy)

theorem finList_mem {n : Nat} (i : Fin n) : i ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases Fin.eq_zero_or_eq_succ i with (rfl | ⟨j, rfl⟩)
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (ih j))

theorem finList_length (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finList, ih]

theorem finList_nodup (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, List.pairwise_map.mpr (ih.imp (fun h eq => h (Fin.succ_inj.mp eq)))⟩
    intro hh
    obtain ⟨a, _, ea⟩ := List.mem_map.mp hh
    exact Fin.succ_ne_zero a ea

/-! ## Splicing an oreja into the anchor and closing a cycle -/

theorem headD_mem_append (l : List Vertex) (d : Vertex) : l.headD d ∈ l ++ [d] := by
  cases l <;> simp

theorem append_headD_sublist (l : List Vertex) (d : Vertex) :
    [l.headD d] <+ l ++ [d] := by
  cases l with
  | nil => exact List.Sublist.refl _
  | cons a as => exact List.Sublist.cons_cons _ (List.nil_sublist _)

theorem path_splice {A : Vertex → Vertex → Prop} {x y a : Vertex}
    {ls ms rs os : List Vertex} (h : Path A x y (ls ++ (a :: ms) ++ rs))
    (hnew : To A (a :: os) (rs.headD y)) (hos : os.Nodup)
    (outside : ∀ o ∈ os, o ∉ (ls ++ (a :: ms) ++ rs) ++ [y]) :
    Path A x y (ls ++ (a :: os) ++ rs) := by
  rcases h with ⟨head, walk, nd⟩
  have hl := (to_append_iff (xs := ls) (ys := (a :: ms) ++ rs)).mp
    (by simpa only [List.append_assoc] using walk)
  have hr := (to_append_iff.mp hl.2).2
  refine ⟨?_, to_append (to_append (by simpa using hl.1) hnew) hr, ?_⟩
  · simpa only [List.append_assoc, headD_append_aux, List.headD_cons] using head
  have leftSub : ls ++ [a] <+ (ls ++ (a :: ms) ++ rs) ++ [y] := by
    have seg : [a] <+ a :: ms := List.Sublist.cons_cons _ (List.nil_sublist _)
    simpa only [List.append_nil] using (((seg.append_left ls).append (List.nil_sublist rs)).append (List.nil_sublist [y]))
  have rightSub : rs ++ [y] <+ (ls ++ (a :: ms) ++ rs) ++ [y] := by
    exact (List.sublist_append_right (ls ++ a :: ms) rs).append_right [y]
  have oldSplit : ((ls ++ [a]) ++ (rs ++ [y])).Nodup := by
    apply List.Nodup.sublist _ nd
    have seg : [a] <+ a :: ms := List.Sublist.cons_cons _ (List.nil_sublist _)
    simpa only [List.append_assoc] using ((seg.append_left ls).append_right (rs ++ [y]))
  have hs := List.pairwise_append.mp oldSplit
  rw [show (ls ++ (a :: os) ++ rs) ++ [y] = (ls ++ [a]) ++ os ++ (rs ++ [y]) by
    simp only [List.append_assoc, List.singleton_append]]
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨hs.1, hos, ?_⟩, hs.2.1, ?_⟩
  · intro p hp o ho e
    exact outside o ho (e ▸ leftSub.subset hp)
  · intro p hp q hq e
    rcases List.mem_append.mp hp with hp | hp
    · exact hs.2.2 p hp q hq e
    · exact outside p hp (e.symm ▸ rightSub.subset hq)

theorem anchor_no_chord {J : Graph} {x y a : Vertex} {ls ms rs : List Vertex}
    (hmin : ∀ k, PathLength (WithoutXY J x y) x y k → 9 ≤ k)
    (h : Path (WithoutXY J x y) x y (ls ++ (a :: ms) ++ rs))
    (hn : (ls ++ (a :: ms) ++ rs).length = 9) (hm : ms ≠ []) :
    ¬ WithoutXY J x y a (rs.headD y) := by
  intro e
  have pp := path_splice h (os := []) (show To _ [a] (rs.headD y) from ⟨e, trivial⟩)
    (by simp) (by simp)
  have le := hmin _ ⟨_, pp, rfl⟩
  cases ms with
  | nil => exact hm rfl
  | cons z zs => simp only [List.length_append, List.length_cons, List.length_nil] at hn le; omega

theorem anchor_section {A : Vertex → Vertex → Prop} {x y a : Vertex}
    {ls ms rs : List Vertex} (h : Path A x y (ls ++ (a :: ms) ++ rs)) :
    Path A a (rs.headD y) (a :: ms) := by
  rcases h with ⟨_, walk, nd⟩
  have htail := ((to_append_iff (xs := ls) (ys := (a :: ms) ++ rs)).mp
    (by simpa only [List.append_assoc] using walk)).2
  refine ⟨rfl, (to_append_iff.mp htail).1, ?_⟩
  apply List.Nodup.sublist _ nd
  have hsub := (append_headD_sublist rs y).append_left (a :: ms)
  have hsub' := hsub.trans (List.sublist_append_right ls ((a :: ms) ++ (rs ++ [y])))
  simpa only [List.append_assoc] using hsub'

theorem ear_short_arc_cycle {J : Graph} {a b : Vertex} {ms os : List Vertex}
    (h : Path J.Adj a b (a :: ms)) (e : Path J.Adj a b (a :: os))
    (disjoint : ∀ v ∈ ms, v ∉ os) (hs : 3 ≤ (a :: ms).length + (a :: os).length) :
    CycleLength J.Adj ((a :: ms).length + (a :: os).length) := by
  let ts := ms ++ (b :: os.reverse)
  refine ⟨a, ts, hs, by simp [ts]; omega, ?_, ?_⟩
  · rw [show a :: ts = (a :: ms ++ [b]) ++ os.reverse by simp [ts, List.append_assoc]]
    apply List.pairwise_append.mpr
    refine ⟨h.2.2, ?_, ?_⟩
    · change os.reverse.Nodup
      rw [List.Nodup, List.pairwise_reverse]
      have nos := (List.nodup_cons.mp e.2.2).2
      have nod := (List.pairwise_append.mp nos).1
      exact nod.imp (fun hn => Ne.symm hn)
    · intro v hv w hw heq
      subst w
      rw [List.mem_reverse] at hw
      rcases List.mem_cons.mp hv with hva | hv
      · subst v
        exact (List.nodup_cons.mp e.2.2).1 (by simp [hw])
      · rcases List.mem_append.mp hv with hm | hb
        · exact disjoint v hm hw
        · simp only [List.mem_singleton] at hb
          subst v
          have aNo := (List.nodup_cons.mp e.2.2).2
          exact (List.pairwise_append.mp aNo).2.2 b hw b (by simp) rfl
  · change To J.Adj ((a :: ms) ++ (b :: os.reverse)) a
    exact to_append h.2.1 (to_reverse_extend (fun _ _ z => J.symm z)
      e.2.1.2 (J.symm e.2.1.1))

def OrderedOn (xs : List Vertex) (y a b : Vertex) : Prop :=
  ∃ ls ms rs : List Vertex, xs = ls ++ (a :: ms) ++ rs ∧ rs.headD y = b

theorem ordered_on_either {xs : List Vertex} {y a b : Vertex}
    (ha : a ∈ xs ++ [y]) (hb : b ∈ xs ++ [y]) (hne : a ≠ b) :
    OrderedOn xs y a b ∨ OrderedOn xs y b a := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.mem_singleton] at ha hb
    exact (hne (ha.trans hb.symm)).elim
  | cons c cs ih =>
    change a ∈ c :: cs ++ [y] at ha
    change b ∈ c :: cs ++ [y] at hb
    rcases List.mem_cons.mp ha with (rfl | haTail)
    · left
      have hbc : b ∈ cs ++ [y] := (List.mem_cons.mp hb).resolve_left (Ne.symm hne)
      rcases List.mem_append.mp hbc with hbs | hby
      · obtain ⟨ls, rs, eq⟩ := mem_split_aux hbs
        exact ⟨[], ls, b :: rs, by rw [eq]; rfl, rfl⟩
      · have eq : b = y := by simpa using hby
        exact ⟨[], cs, [], by simp, eq.symm⟩
    · rcases List.mem_cons.mp hb with (rfl | hb)
      · right
        rcases List.mem_append.mp haTail with has | hay
        · obtain ⟨ls, rs, eq⟩ := mem_split_aux has
          exact ⟨[], ls, a :: rs, by rw [eq]; rfl, rfl⟩
        · have eq : a = y := by simpa using hay
          exact ⟨[], cs, [], by simp, eq.symm⟩
      · rcases ih haTail hb with ⟨ls, ms, rs, eq, he⟩ | ⟨ls, ms, rs, eq, he⟩
        · exact Or.inl ⟨c :: ls, ms, rs, congrArg (c :: ·) eq, he⟩
        · exact Or.inr ⟨c :: ls, ms, rs, congrArg (c :: ·) eq, he⟩

theorem withoutXY_of_left {J : Graph} {x y u v : Vertex} (h : J.Adj u v)
    (hx : u ≠ x) (hy : u ≠ y) : WithoutXY J x y u v :=
  ⟨h, fun z => z.elim (fun p => hx p.1) (fun p => hy p.1)⟩

theorem withoutXY_of_right {J : Graph} {x y u v : Vertex} (h : J.Adj u v)
    (hx : v ≠ x) (hy : v ≠ y) : WithoutXY J x y u v :=
  ⟨h, fun z => z.elim (fun p => hy p.2) (fun p => hx p.2)⟩

theorem outside_to_withoutXY {J : Graph} {x y b : Vertex} {os : List Vertex}
    (e : To J.Adj os b) (outside : ∀ u ∈ os, u ≠ x ∧ u ≠ y) :
    To (WithoutXY J x y) os b := by
  induction os with
  | nil => trivial
  | cons u us ih =>
    have hu := outside u (by simp)
    exact ⟨withoutXY_of_left e.1 hu.1 hu.2, ih e.2
      (fun v hv => outside v (List.mem_cons_of_mem _ hv))⟩

theorem ear_to_withoutXY {J : Graph} {x y a b : Vertex} {os : List Vertex}
    (e : To J.Adj (a :: os) b) (ho : os ≠ []) (outside : ∀ u ∈ os, u ≠ x ∧ u ≠ y) :
    To (WithoutXY J x y) (a :: os) b := by
  cases os with
  | nil => exact (ho rfl).elim
  | cons u us =>
    have hu := outside u (by simp)
    exact ⟨withoutXY_of_right e.1 hu.1 hu.2, outside_to_withoutXY e.2 outside⟩

theorem path_start_mem {A : Vertex → Vertex → Prop} {x y : Vertex} {xs : List Vertex}
    (h : Path A x y xs) : x ∈ xs ++ [y] := by
  rw [← h.1]
  exact headD_mem_append xs y

theorem ear_replacement {J : Graph} {x y a : Vertex} {ls ms rs os : List Vertex}
    (anchor : Path (WithoutXY J x y) x y (ls ++ (a :: ms) ++ rs))
    (len : (ls ++ (a :: ms) ++ rs).length = 9)
    (hmin : ∀ k, PathLength (WithoutXY J x y) x y k → 9 ≤ k)
    (ear : Path J.Adj a (rs.headD y) (a :: os)) (ho : os ≠ [])
    (outside : ∀ o ∈ os, o ∉ (ls ++ (a :: ms) ++ rs) ++ [y]) :
    (a :: ms).length ≤ (a :: os).length ∧
      PathLength J.Adj x y (9 - (a :: ms).length + (a :: os).length) := by
  have hm := path_start_mem anchor
  have sy : y ∈ (ls ++ a :: ms ++ rs) ++ [y] := by simp
  have free := ear_to_withoutXY ear.2.1 ho (fun o m =>
    ⟨fun eq => outside o m (eq.symm ▸ hm), fun eq => outside o m (eq.symm ▸ sy)⟩)
  have nd := (List.pairwise_append.mp (List.nodup_cons.mp ear.2.2).2).1
  have newpath := path_splice anchor free nd outside
  have hlen : (ls ++ (a :: os) ++ rs).length = 9 - (a :: ms).length + (a :: os).length := by
    simp only [List.length_append, List.length_cons] at len ⊢
    omega
  have long := hmin _ ⟨_, newpath, hlen⟩
  refine ⟨?_, ⟨_, ⟨newpath.1, to_mono (fun _ _ e => e.1) newpath.2.1, newpath.2.2⟩, hlen⟩⟩
  simp only [List.length_append, List.length_cons] at len long ⊢
  omega

theorem ear_arc_forbid {J : Graph} {x y r a : Vertex} {ls ms rs os : List Vertex}
    (hJ : J29 J x y r) (anchor : Path (WithoutXY J x y) x y (ls ++ (a :: ms) ++ rs))
    (ear : Path J.Adj a (rs.headD y) (a :: os))
    (outside : ∀ o ∈ os, o ∉ (ls ++ (a :: ms) ++ rs) ++ [y]) :
    (a :: os).length + (a :: ms).length ≠ 4 ∧ (a :: os).length + (a :: ms).length ≠ 8 := by
  have p := anchor_section anchor
  have pJ : Path J.Adj a (rs.headD y) (a :: ms) :=
    ⟨p.1, to_mono (fun _ _ e => e.1) p.2.1, p.2.2⟩
  have dis : ∀ v ∈ ms, v ∉ os := by
    intro v vm vo
    exact outside v vo (by simp [vm])
  constructor <;> intro e
  · exact hJ.noC4 ((Nat.add_comm _ _ ▸ e) ▸ ear_short_arc_cycle pJ ear dis (by omega))
  · exact hJ.noC8 ((Nat.add_comm _ _ ▸ e) ▸ ear_short_arc_cycle pJ ear dis (by omega))

theorem short_stem_bounds {d i : Nat} (hd₁ : 1 ≤ d) (hd₄ : d ≤ 4)
    (hx : RLength (d + i)) (hx' : RLength (d + i + 1))
    (hy : RLength (d + (9 - i))) (hy' : RLength (d + (9 - i) + 1))
    (hi : i ≤ 9) : d ≤ 2 ∧ (i = 4 ∨ i = 5) := by
  unfold RLength at hx hx' hy hy'
  omega

theorem ear_two_impossible {g : Nat} (hg : 1 ≤ g) (shortest : g ≤ 2)
    (allowed : XLength (9 - g + 2)) (noC4 : 2 + g ≠ 4) : False := by
  unfold XLength at allowed
  omega

theorem ear_three_gap {g : Nat} (hg : 1 ≤ g) (shortest : g ≤ 3)
    (allowed : XLength (9 - g + 3)) (noC4 : 3 + g ≠ 4) : g = 3 := by
  unfold XLength at allowed
  omega

theorem ear_four_impossible {g : Nat} (hg : 1 ≤ g) (shortest : g ≤ 4)
    (allowed : XLength (9 - g + 4)) (noC8 : 4 + g ≠ 8) : False := by
  unfold XLength at allowed
  omega

/-! ## Anchor labels and contact constraints -/

def position (a : Vertex) : List Vertex → Nat
  | [] => 0
  | b :: bs => if a = b then 0 else 1 + position a bs

theorem position_at {a : Vertex} (ls rs : List Vertex) (nd : (ls ++ a :: rs).Nodup) :
    position a (ls ++ a :: rs) = ls.length := by
  induction ls with
  | nil => simp [position]
  | cons b bs ih =>
    have h := List.nodup_cons.mp nd
    have ne : a ≠ b := fun eq => h.1 (eq ▸ (by simp : a ∈ bs ++ a :: rs))
    simp [position, ne, ih h.2, Nat.add_comm]

theorem ordered_on_gap {a b y : Vertex} {ls ms rs : List Vertex}
    (nd : ((ls ++ (a :: ms) ++ rs) ++ [y]).Nodup) (h : rs.headD y = b) :
    position b ((ls ++ (a :: ms) ++ rs) ++ [y]) =
      position a ((ls ++ (a :: ms) ++ rs) ++ [y]) + (a :: ms).length := by
  have pa : position a ((ls ++ (a :: ms) ++ rs) ++ [y]) = ls.length := by
    simpa only [List.append_assoc, List.cons_append] using
      position_at (a := a) ls (ms ++ rs ++ [y]) (by simpa only [List.append_assoc, List.cons_append] using nd)
  have hr : ∃ bs, rs ++ [y] = b :: bs := by
    cases rs with
    | nil => exact ⟨[], by simpa using h⟩
    | cons u us => exact ⟨us ++ [y], by simp only [List.cons_append]; rw [← h]; rfl⟩
  obtain ⟨bs, heq⟩ := hr
  have all : ((ls ++ (a :: ms) ++ rs) ++ [y]) = (ls ++ (a :: ms)) ++ b :: bs := by
    rw [List.append_assoc, heq]
  calc
    _ = (ls ++ (a :: ms)).length := by rw [all]; exact position_at _ _ (all ▸ nd)
    _ = _ := by rw [pa, List.length_append]

/-- A simple ear with chosen left-to-right orientation, reduced to numerical tests. -/
theorem ordered_ear_data {J : Graph} {x y r a b : Vertex} {xs os : List Vertex}
    (hJ : J29 J x y r) (shortest : ShortestLength (WithoutXY J x y) x y 9)
    (anchor : Path (WithoutXY J x y) x y xs) (len : xs.length = 9)
    (hord : OrderedOn xs y a b) (ear : Path J.Adj a b (a :: os)) (ho : os ≠ [])
    (outside : ∀ o ∈ os, o ∉ xs ++ [y]) :
    ∃ g : Nat, 1 ≤ g ∧ g ≤ (a :: os).length ∧
      position b (xs ++ [y]) = position a (xs ++ [y]) + g ∧
      XLength (9 - g + (a :: os).length) ∧
      (a :: os).length + g ≠ 4 ∧ (a :: os).length + g ≠ 8 := by
  obtain ⟨ls, ms, rs, heq, hend⟩ := hord
  subst xs
  rw [← hend] at ear
  have rp := ear_replacement anchor len shortest.2 ear ho outside
  have cf := ear_arc_forbid hJ anchor ear outside
  exact ⟨(a :: ms).length, by simp, rp.1, ordered_on_gap anchor.2.2 hend,
    hJ.xyLengths _ rp.2, cf.1, cf.2⟩

theorem outside_unique_anchor {J : Graph} {x y r c a b : Vertex} {xs : List Vertex}
    (hJ : J29 J x y r) (shortest : ShortestLength (WithoutXY J x y) x y 9)
    (anchor : Path (WithoutXY J x y) x y xs) (len : xs.length = 9)
    (out : c ∉ xs ++ [y]) (ha : a ∈ xs ++ [y]) (hb : b ∈ xs ++ [y])
    (ea : J.Adj c a) (eb : J.Adj c b) : a = b := by
  by_cases hne : a = b
  · exact hne
  exfalso
  have bad : ∀ u v, u ∈ xs ++ [y] → v ∈ xs ++ [y] → u ≠ v →
      J.Adj c u → J.Adj c v → OrderedOn xs y u v → False := by
    intro u v hu hv ne eu ev ord
    have uc : u ≠ c := fun eq => out (eq ▸ hu)
    have cv : c ≠ v := fun eq => out (eq.symm ▸ hv)
    have e : Path J.Adj u v [u, c] := ⟨rfl, ⟨J.symm eu, ev, trivial⟩, by simp [uc, cv, ne]⟩
    obtain ⟨g, gpos, gle, _, xok, c4, _⟩ :=
      ordered_ear_data hJ shortest anchor len ord e (by simp) (by
        intro o hm
        have eq : o = c := by simpa using hm
        rwa [eq])
    exact ear_two_impossible gpos gle xok c4
  rcases ordered_on_either ha hb hne with ord | ord
  · exact bad a b ha hb hne ea eb ord
  · exact bad b a hb ha (Ne.symm hne) eb ea ord

def neighbors (J : Graph) (v : Vertex) : List Vertex :=
  (finList 29).filter (fun w => decide (J.Adj v w))

theorem mem_neighbors {J : Graph} {u v : Vertex} : v ∈ neighbors J u ↔ J.Adj u v := by
  simp [neighbors, List.mem_filter, finList_mem]

theorem nodup_neighbors (J : Graph) (u : Vertex) : (neighbors J u).Nodup :=
  List.Nodup.sublist (List.filter_sublist ..) (finList_nodup 29)

theorem length_le_of_nodup_subset {l m : List Vertex} (nd : l.Nodup)
    (hs : ∀ a ∈ l, a ∈ m) : l.length ≤ m.length := by
  induction l generalizing m with
  | nil => simp
  | cons a as ih =>
    have had := List.nodup_cons.mp nd
    have ham := hs a (by simp)
    have hsub : ∀ b ∈ as, b ∈ m.erase a := by
      intro b hb
      have hne : b ≠ a := fun eq => had.1 (eq ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hs b (List.mem_cons_of_mem _ hb))
    have hl := ih had.2 hsub
    rw [List.length_erase_of_mem ham] at hl
    have mpos : 0 < m.length := by cases m <;> simp_all
    simp only [List.length_cons]
    omega

theorem degree_two_exhausts {J : Graph} {u a b v : Vertex}
    (hd : degree J u = 2) (hne : a ≠ b) (ha : J.Adj u a) (hb : J.Adj u b) (hv : J.Adj u v) :
    v = a ∨ v = b := by
  by_cases ea : v = a
  · exact Or.inl ea
  by_cases eb : v = b
  · exact Or.inr eb
  exfalso
  have le := length_le_of_nodup_subset (l := [a, b, v]) (m := neighbors J u)
    (by simp [hne, Ne.symm ea, Ne.symm eb]) (by simp [mem_neighbors, ha, hb, hv])
  change (neighbors J u).length = 2 at hd
  simp only [List.length_cons, List.length_nil] at le
  omega

def Contact (J : Graph) (ring : List Vertex) (c : Vertex) : Prop :=
  c ∉ ring ∧ ∃ a ∈ ring, J.Adj c a

theorem no_common_contact_neighbor {J : Graph} {x y r c d v : Vertex} {xs : List Vertex}
    (hJ : J29 J x y r) (shortest : ShortestLength (WithoutXY J x y) x y 9)
    (anchor : Path (WithoutXY J x y) x y xs) (len : xs.length = 9)
    (hv : v ∉ xs ++ [y]) (hc : Contact J (xs ++ [y]) c) (hd : Contact J (xs ++ [y]) d)
    (evc : J.Adj v c) (evd : J.Adj v d) : c = d := by
  by_cases ncd : c = d
  · exact ncd
  exfalso
  obtain ⟨oc, a, ha, ca⟩ := hc
  obtain ⟨od, b, hb, db⟩ := hd
  have cv : c ≠ v := fun eq => J.loopless v (eq ▸ evc)
  have vd : v ≠ d := fun eq => J.loopless d (eq ▸ evd)
  have ac : a ≠ c := fun eq => oc (eq ▸ ha)
  have av : a ≠ v := fun eq => hv (eq ▸ ha)
  have ad : a ≠ d := fun eq => od (eq ▸ ha)
  by_cases eq : a = b
  · subst b
    exact hJ.noC4 ⟨a, [c,v,d], by decide, rfl, by simp [ac,av,ad,cv,ncd,vd],
      ⟨J.symm ca, J.symm evc, evd, db, trivial⟩⟩
  have bc : b ≠ c := fun e => oc (e ▸ hb)
  have bv : b ≠ v := fun e => hv (e ▸ hb)
  have bd : b ≠ d := fun e => od (e ▸ hb)
  have bad : ∀ a' b' c' d', OrderedOn xs y a' b' →
      Path J.Adj a' b' [a',c',v,d'] →
      c' ∉ xs ++ [y] → d' ∉ xs ++ [y] → False := by
    intro a' b' c' d' ord e oc' od'
    have outside : ∀ o ∈ [c', v, d'], o ∉ xs ++ [y] := by
      intro o m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> assumption
    obtain ⟨g, gpos, gle, _, xok, _, c8⟩ :=
      ordered_ear_data hJ shortest anchor len ord e (by simp) outside
    exact ear_four_impossible gpos gle xok c8
  rcases ordered_on_either ha hb eq with ord | ord
  · exact bad a b c d ord ⟨rfl, ⟨J.symm ca, J.symm evc, evd, db, trivial⟩,
      by simp [ac,av,ad,eq,cv,ncd,vd,Ne.symm bc,Ne.symm bv,Ne.symm bd]⟩ oc od
  · exact bad b a d c ord ⟨rfl, ⟨J.symm db, J.symm evd, evc, ca, trivial⟩,
      by simp [bc,bv,bd,Ne.symm eq,Ne.symm cv,Ne.symm ncd,Ne.symm vd,Ne.symm ac,Ne.symm av,Ne.symm ad]⟩ od oc

theorem contact_matching_labels {J : Graph} {x y r c d a b : Vertex} {xs : List Vertex}
    (hJ : J29 J x y r) (shortest : ShortestLength (WithoutXY J x y) x y 9)
    (anchor : Path (WithoutXY J x y) x y xs) (len : xs.length = 9)
    (oc : c ∉ xs ++ [y]) (od : d ∉ xs ++ [y]) (ha : a ∈ xs ++ [y]) (hb : b ∈ xs ++ [y])
    (ca : J.Adj c a) (db : J.Adj d b) (cd : J.Adj c d) :
    position a (xs ++ [y]) = position b (xs ++ [y]) ∨
    position a (xs ++ [y]) + 3 = position b (xs ++ [y]) ∨
    position b (xs ++ [y]) + 3 = position a (xs ++ [y]) := by
  by_cases eq : a = b
  · exact Or.inl (congrArg (fun w => position w (xs ++ [y])) eq)
  have ncd : c ≠ d := fun e => J.loopless d (e ▸ cd)
  have ac : a ≠ c := fun e => oc (e ▸ ha)
  have ad : a ≠ d := fun e => od (e ▸ ha)
  have bc : b ≠ c := fun e => oc (e ▸ hb)
  have bd : b ≠ d := fun e => od (e ▸ hb)
  have aux : ∀ a' b' c' d', OrderedOn xs y a' b' →
      Path J.Adj a' b' [a',c',d'] →
      c' ∉ xs ++ [y] → d' ∉ xs ++ [y] →
      position a' (xs ++ [y]) + 3 = position b' (xs ++ [y]) := by
    intro a' b' c' d' ord e oc' od'
    have outside : ∀ o ∈ [c', d'], o ∉ xs ++ [y] := by
      intro o m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> assumption
    obtain ⟨g, gpos, gle, he, xok, c4, _⟩ :=
      ordered_ear_data hJ shortest anchor len ord e (by simp) outside
    have hg := ear_three_gap gpos gle xok c4
    simpa only [hg] using he.symm
  rcases ordered_on_either ha hb eq with ord | ord
  · refine Or.inr (Or.inl (aux a b c d ord ?_ oc od))
    exact ⟨rfl, ⟨J.symm ca, cd, db, trivial⟩, by simp [ac,ad,eq,ncd,Ne.symm bc,Ne.symm bd]⟩
  · refine Or.inr (Or.inr (aux b a d c ord ?_ od oc))
    exact ⟨rfl, ⟨J.symm db, J.symm cd, ca, trivial⟩,
      by simp [bc,bd,Ne.symm eq,Ne.symm ncd,Ne.symm ac,Ne.symm ad]⟩

/-! ## The four paths from a short stem -/

theorem path_append {A : Vertex → Vertex → Prop} {u v w : Vertex} {xs ys : List Vertex}
    (p : Path A u v xs) (q : Path A v w ys) (dis : ∀ a ∈ xs, a ∉ ys ++ [w]) :
    Path A u w (xs ++ ys) := by
  refine ⟨?_, to_append (q.1.symm ▸ p.2.1) q.2.1, ?_⟩
  · rw [headD_append_aux, q.1, p.1]
  · rw [List.append_assoc]
    exact List.pairwise_append.mpr ⟨(List.pairwise_append.mp p.2.2).1, q.2.2,
      fun a ha b hb e => dis a ha (e.symm ▸ hb)⟩

theorem path_extend {A : Vertex → Vertex → Prop} {u v w : Vertex} {xs : List Vertex}
    (p : Path A u v xs) (e : A v w) (h : w ∉ xs ++ [v]) :
    Path A u w (xs ++ [v]) := by
  apply path_append p (show Path A v w [v] from ⟨rfl, ⟨e, trivial⟩, ?_⟩)
  · intro b hb hm
    rcases List.mem_cons.mp hm with eq | hm
    · exact (List.pairwise_append.mp p.2.2).2.2 b hb v (by simp) eq
    · have eq : b = w := by simpa using hm
      exact h (eq ▸ List.mem_append_left _ hb)
  · have ne : v ≠ w := fun eq => h (eq ▸ (by simp : v ∈ xs ++ [v]))
    simp [ne]

theorem path_to_graph {J : Graph} {x y u v : Vertex} {xs : List Vertex}
    (h : Path (WithoutXY J x y) u v xs) : Path J.Adj u v xs :=
  ⟨h.1, to_mono (fun _ _ e => e.1) h.2.1, h.2.2⟩

theorem stem_short {J : Graph} {x y r a : Vertex} {ls rs ss : List Vertex}
    (hJ : J29 J x y r) (hxy : J.Adj x y)
    (anc : Path (WithoutXY J x y) x y (ls ++ a :: rs))
    (len : (ls ++ a :: rs).length = 9) (ax : a ≠ x)
    (stem : Path J.Adj r a ss) (outside : ∀ b ∈ ss, b ∉ (ls ++ a :: rs) ++ [y])
    (hd₁ : 1 ≤ ss.length) (hd₄ : ss.length ≤ 4) :
    ss.length ≤ 2 ∧
      (position a ((ls ++ a :: rs) ++ [y]) = 4 ∨ position a ((ls ++ a :: rs) ++ [y]) = 5) := by
  cases ls with
  | nil => exact (ax anc.1).elim
  | cons z qs =>
    have zx : z = x := anc.1
    subst z
    have cut := path_split (path_to_graph anc)
    have nd := anc.2.2
    have xn : x ∉ (qs ++ a :: rs) ++ [y] := (List.nodup_cons.mp nd).1
    have ndp := cut.1.2.2
    have rev : Path J.Adj a x (a :: qs.reverse) := by
      refine ⟨rfl, to_reverse_extend (fun _ _ e => J.symm e) cut.1.2.1.2
        (J.symm cut.1.2.1.1), ?_⟩
      have eq : ((x :: qs) ++ [a]).reverse = (a :: qs.reverse) ++ [x] := by simp
      rw [← eq, List.Nodup, List.pairwise_reverse]
      exact ndp.imp (fun e => Ne.symm e)
    have noYL : y ∉ (a :: qs.reverse) ++ [x] := by
      intro hy
      have hmem : y = a ∨ y ∈ qs ∨ y = x := by simp [List.mem_append] at hy; exact hy
      have hm : y ∈ (x :: qs) ++ a :: rs := by
        rcases hmem with e | m | e
        · simp [e]
        · simp [m]
        · simp [e]
      exact (List.pairwise_append.mp nd).2.2 y hm y (by simp) rfl
    have noXR : x ∉ (a :: rs) ++ [y] :=
      fun hm => xn (by simp only [List.append_assoc]; exact List.mem_append_right _ hm)
    have rev' := path_extend rev hxy noYL
    have right' := path_extend cut.2 (J.symm hxy) noXR
    have leftSub : ∀ b ∈ (a :: qs.reverse) ++ [x], b ∈ ((x :: qs) ++ a :: rs) ++ [y] := by
      intro b hb
      have hmem : b = a ∨ b ∈ qs ∨ b = x := by
        simpa [List.mem_append, or_assoc] using hb
      rcases hmem with e | m | e
      · simp [e]
      · simp [m]
      · simp [e]
    have rightSub : ∀ b ∈ (a :: rs) ++ [y], b ∈ ((x :: qs) ++ a :: rs) ++ [y] := by
      intro b hb
      rw [List.append_assoc]
      exact List.mem_append_right _ hb
    have lx := path_append stem rev (fun b hb hm => outside b hb (leftSub b hm))
    have ly := path_append stem rev' (fun b hb hm => outside b hb (by
      rcases List.mem_append.mp hm with hm | hm
      · exact leftSub b hm
      · exact List.mem_append_right _ hm))
    have ry := path_append stem cut.2 (fun b hb hm => outside b hb (rightSub b hm))
    have rx := path_append stem right' (fun b hb hm => outside b hb (by
      rcases List.mem_append.mp hm with hm | hm
      · exact rightSub b hm
      · have eq : b = x := by simpa using hm
        subst b
        simp))
    have hx := hJ.rxLengths _ ⟨_, lx, rfl⟩
    have hx' := hJ.rxLengths _ ⟨_, rx, rfl⟩
    have hy := hJ.ryLengths _ ⟨_, ry, rfl⟩
    have hy' := hJ.ryLengths _ ⟨_, ly, rfl⟩
    have eq : (a :: rs).length = 9 - (x :: qs).length := by
      rw [List.length_append] at len
      omega
    have hp : position a (((x :: qs) ++ a :: rs) ++ [y]) = (x :: qs).length := by
      simpa only [List.append_assoc, List.cons_append] using
        position_at (a := a) (x :: qs) (rs ++ [y]) (by simpa only [List.append_assoc, List.cons_append] using nd)
    rw [hp]
    have d4 := short_stem_bounds (i := (x :: qs).length) hd₁ hd₄
    apply d4
    · simpa [Nat.add_comm] using hx
    · simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hy'
    · simpa only [List.length_append, eq] using hy
    · simpa only [List.length_append, List.length_singleton, eq, Nat.add_assoc] using hx'
    · rw [List.length_append] at len
      omega

theorem mem_position_unique {l : List Vertex} {a b : Vertex} (ha : a ∈ l) (hb : b ∈ l)
    (eq : position a l = position b l) : a = b := by
  induction l with
  | nil => simp at ha
  | cons u us ih =>
    by_cases ea : a = u <;> by_cases eb : b = u
    · exact ea.trans eb.symm
    · simp [position, ea, eb] at eq <;> omega
    · simp [position, ea, eb] at eq <;> omega
    · have p : position a us = position b us := by simp [position, ea, eb] at eq; exact eq
      exact ih ((List.mem_cons.mp ha).resolve_left ea) ((List.mem_cons.mp hb).resolve_left eb) p

theorem adjacent_anchor_positions {J : Graph} {x y a b : Vertex} {xs : List Vertex}
    (shortest : ShortestLength (WithoutXY J x y) x y 9)
    (anc : Path (WithoutXY J x y) x y xs) (len : xs.length = 9)
    (ha : a ∈ xs ++ [y]) (hb : b ∈ xs ++ [y]) (ax : a ≠ x) (ay : a ≠ y)
    (e : J.Adj a b) :
    position a (xs ++ [y]) + 1 = position b (xs ++ [y]) ∨
    position b (xs ++ [y]) + 1 = position a (xs ++ [y]) := by
  have ne : a ≠ b := fun eq => J.loopless b (eq ▸ e)
  have e' := withoutXY_of_left e ax ay
  have aux : ∀ a b, OrderedOn xs y a b → WithoutXY J x y a b →
      position a (xs ++ [y]) + 1 = position b (xs ++ [y]) := by
    intro u v ord uv
    obtain ⟨ls, ms, rs, eq, hend⟩ := ord
    subst xs
    rw [← hend] at uv
    have empty : ms = [] := by
      by_cases he : ms = []
      · exact he
      · exact (anchor_no_chord shortest.2 anc len he uv).elim
    have data := ordered_on_gap anc.2.2 hend
    simpa [empty] using data.symm
  rcases ordered_on_either ha hb ne with o | o
  · exact Or.inl (aux _ _ o e')
  · exact Or.inr (aux _ _ o (withoutXY_symm e'))

theorem list_end_split {l : List Vertex} (h : l ≠ []) : ∃ q p, l = q ++ [p] := by
  induction l with
  | nil => exact (h rfl).elim
  | cons u us ih =>
    cases us with
    | nil => exact ⟨[],u,rfl⟩
    | cons v vs =>
      obtain ⟨q,p,eq⟩ := ih (by simp)
      exact ⟨u :: q,p,congrArg (u :: ·) eq⟩

theorem interior_has_contact {J : Graph} {x y r a : Vertex} {ls rs : List Vertex}
    (hJ : J29 J x y r) (shortest : ShortestLength (WithoutXY J x y) x y 9)
    (anc : Path (WithoutXY J x y) x y (ls ++ a :: rs))
    (len : (ls ++ a :: rs).length = 9) (hn : ls ≠ []) :
    ∃ c, Contact J ((ls ++ a :: rs) ++ [y]) c ∧ J.Adj c a := by
  let ring := (ls ++ a :: rs) ++ [y]
  have ha : a ∈ ring := by simp [ring]
  have hr := anchor_avoids_r hJ anc len
  have ar : a ≠ r := fun eq => hr (eq ▸ ha)
  have ay : a ≠ y := fun eq => (List.pairwise_append.mp anc.2.2).2.2 a
    (by simp) y (by simp) eq
  have ax : a ≠ x := by
    intro eq
    cases ls with
    | nil => exact hn rfl
    | cons p ps =>
      have xp : p = x := anc.1
      exact (List.nodup_cons.mp anc.2.2).1 (by rw [xp, ← eq]; simp)
  obtain ⟨qs, p, hls⟩ := list_end_split hn
  let q := rs.headD y
  have hp : p ∈ ring := by simp [ring, hls]
  have hq : q ∈ ring := by
    simp only [ring, List.append_assoc, List.cons_append]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (headD_mem_append rs y))
  have apos : position a ring = ls.length := by
    simpa only [ring, List.append_assoc, List.cons_append] using
      position_at (a := a) ls (rs ++ [y]) (by simpa only [List.append_assoc, List.cons_append] using anc.2.2)
  have ppos : position p ring = qs.length := by
    have split : ring = qs ++ p :: (a :: rs ++ [y]) := by
      simp [ring, hls, List.append_assoc]
    rw [split]
    exact position_at _ _ (split ▸ anc.2.2)
  have qpos : position q ring = ls.length + 1 := by
    have path : Path (WithoutXY J x y) x y (ls ++ [a] ++ rs) := by
      simpa only [List.append_assoc, List.singleton_append] using anc
    have hg := ordered_on_gap (a := a) (b := q) (ms := []) path.2.2 rfl
    have e : position q ring = position a ring + 1 := by
      simpa only [ring, List.append_assoc, List.singleton_append, List.length_cons, List.length_nil, Nat.zero_add] using hg
    rwa [apos] at e
  have plen : ls.length = qs.length + 1 := by simp [hls]
  have outAdj : ∀ b, J.Adj a b → b ∈ ring → b = p ∨ b = q := by
    intro b e hb
    rcases adjacent_anchor_positions shortest anc len ha hb ax ay e with he | he
    · right
      change position a ring + 1 = position b ring at he
      exact mem_position_unique hb hq (by omega)
    · left
      change position b ring + 1 = position a ring at he
      exact mem_position_unique hb hp (by omega)
  have deg := hJ.ordinaryDegree a ax ay ar
  by_cases ex : ∃ c, c ∉ ring ∧ J.Adj a c
  · obtain ⟨c, co, ec⟩ := ex
    exact ⟨c, ⟨co,a,ha,J.symm ec⟩, J.symm ec⟩
  · exfalso
    have sub : ∀ b ∈ neighbors J a, b ∈ [p, q] := by
      intro b hb
      have e := mem_neighbors.mp hb
      have bIn : b ∈ ring := by
        by_cases h : b ∈ ring
        · exact h
        · exact (ex ⟨b,h,e⟩).elim
      simpa using outAdj b e bIn
    have le := length_le_of_nodup_subset (nodup_neighbors J a) sub
    change 3 ≤ (neighbors J a).length at deg
    simp at le
    omega

theorem no_external_at_start {J : Graph} {x y c : Vertex} {xs : List Vertex}
    (dx : degree J x = 2) (xy : J.Adj x y)
    (anc : Path (WithoutXY J x y) x y xs) (len : 2 ≤ xs.length)
    (oc : c ∉ xs ++ [y]) : ¬ J.Adj x c := by
  intro xc
  cases xs with
  | nil => simp at len
  | cons a as =>
    cases as with
    | nil => simp at len
    | cons b bs =>
      have ax : a = x := anc.1
      subst a
      have by' : b ≠ y := fun eq => (List.pairwise_append.mp anc.2.2).2.2 b (by simp) y (by simp) eq
      rcases degree_two_exhausts dx (Ne.symm by') xy anc.2.1.1.1 xc with eq | eq
      · exact oc (eq.symm ▸ (by simp : y ∈ (x :: b :: bs) ++ [y]))
      · exact oc (eq.symm ▸ (by simp : b ∈ (x :: b :: bs) ++ [y]))

theorem no_external_at_end {J : Graph} {x y c : Vertex} {xs : List Vertex}
    (dy : degree J y = 2) (xy : J.Adj x y)
    (anc : Path (WithoutXY J x y) x y xs) (len : 2 ≤ xs.length)
    (oc : c ∉ xs ++ [y]) : ¬ J.Adj y c := by
  cases xs with
  | nil => simp at len
  | cons a as =>
    have ax : a = x := anc.1
    subst a
    let A := WithoutXY J x y
    have sym : ∀ u v, A u v → A v u := fun _ _ e => withoutXY_symm e
    have hp : Path A y x (y :: as.reverse) := by
      refine ⟨rfl, to_reverse_extend sym anc.2.1.2 (sym _ _ anc.2.1.1), ?_⟩
      have rev : ((x :: as) ++ [y]).reverse = (y :: as.reverse) ++ [x] := by simp
      rw [← rev, List.Nodup, List.pairwise_reverse]
      exact anc.2.2.imp (fun h => Ne.symm h)
    have hp' : Path (WithoutXY J y x) y x (y :: as.reverse) := by
      refine ⟨hp.1, to_mono ?_ hp.2.1, hp.2.2⟩
      exact fun _ _ e => ⟨e.1, fun bad => e.2 (bad.elim Or.inr Or.inl)⟩
    apply no_external_at_start dy (J.symm xy) hp'
    · simpa using len
    · simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using oc

theorem split_at_position {l : List Vertex} {i : Nat} (h : i < l.length) :
    ∃ ls a rs, l = ls ++ a :: rs ∧ ls.length = i := by
  induction l generalizing i with
  | nil => simp at h
  | cons a as ih =>
    cases i with
    | zero => exact ⟨[],a,as,rfl,rfl⟩
    | succ i =>
      obtain ⟨ls,u,rs,eq,hlen⟩ := ih (i := i) (by simpa using h)
      exact ⟨a :: ls,u,rs,congrArg (a :: ·) eq,by simp [hlen]⟩

theorem all_eight_labels {J : Graph} {x y r : Vertex} {xs : List Vertex}
    (hJ : J29 J x y r) (shortest : ShortestLength (WithoutXY J x y) x y 9)
    (anc : Path (WithoutXY J x y) x y xs) (len : xs.length = 9) {i : Nat} (lo : 1 ≤ i) (hi : i ≤ 8) :
    ∃ c a, c ∉ xs ++ [y] ∧ a ∈ xs ++ [y] ∧ J.Adj c a ∧ position a (xs ++ [y]) = i := by
  obtain ⟨ls,a,rs,p,hl⟩ := split_at_position (l := xs) (i := i) (by omega)
  subst xs
  have ne : ls ≠ [] := fun e => by simp [e] at hl; omega
  obtain ⟨c, hc, ca⟩ := interior_has_contact hJ shortest anc len ne
  refine ⟨c,a,hc.1,by simp,ca,?_⟩
  rw [← hl]
  simpa only [List.append_assoc, List.cons_append] using
    position_at (a := a) ls (rs ++ [y]) (by simpa only [List.append_assoc, List.cons_append] using anc.2.2)

/-! ## Contact incidence bounds -/

def exterior (ring : List Vertex) : List Vertex := (finList 29).filter (fun v => decide (v ∉ ring))

def touches (J : Graph) (l : List Vertex) (v : Vertex) : Bool :=
  l.any fun a => decide (J.Adj v a)

def contacts (J : Graph) (ring : List Vertex) : List Vertex :=
  (exterior ring).filter (touches J ring)

def noncontacts (J : Graph) (ring : List Vertex) : List Vertex :=
  (exterior ring).filter fun v => !(touches J ring v)

def attached (J : Graph) (ring : List Vertex) : List Vertex :=
  (exterior ring).filter (touches J (contacts J ring))

def matched (J : Graph) (ring : List Vertex) : List Vertex :=
  (contacts J ring).filter (touches J (contacts J ring))

def assigned (J : Graph) (ring : List Vertex) : List Vertex :=
  (noncontacts J ring).filter (touches J (contacts J ring))

def exteriorNeighbors (J : Graph) (ring : List Vertex) (v : Vertex) : List Vertex :=
  (neighbors J v).filter fun w => decide (w ∉ ring)

theorem mem_exterior {ring : List Vertex} {v : Vertex} : v ∈ exterior ring ↔ v ∉ ring := by
  simp [exterior, finList_mem]

theorem touches_spec {J : Graph} {l : List Vertex} {v : Vertex} :
    touches J l v = true ↔ ∃ a ∈ l, J.Adj v a := by
  simp [touches, List.any_eq_true]

theorem mem_contacts {J : Graph} {ring : List Vertex} {v : Vertex} :
    v ∈ contacts J ring ↔ Contact J ring v := by
  simp [contacts, List.mem_filter, mem_exterior, touches_spec, Contact]

theorem mem_noncontacts {J : Graph} {ring : List Vertex} {v : Vertex} :
    v ∈ noncontacts J ring ↔ v ∉ ring ∧ ¬Contact J ring v := by
  simp only [noncontacts, List.mem_filter, mem_exterior, Bool.not_eq_true', ← Bool.not_eq_true, touches_spec, Contact]
  exact ⟨fun h => ⟨h.1, fun z => h.2 z.2⟩, fun h => ⟨h.1, fun h' => h.2 ⟨h.1,h'⟩⟩⟩

theorem mem_exteriorNeighbors {J : Graph} {ring : List Vertex} {v w : Vertex} :
    w ∈ exteriorNeighbors J ring v ↔ J.Adj v w ∧ w ∉ ring := by
  simp [exteriorNeighbors, mem_neighbors]

theorem mem_attached {J : Graph} {ring : List Vertex} {v : Vertex} :
    v ∈ attached J ring ↔ v ∉ ring ∧ ∃ c ∈ contacts J ring, J.Adj v c := by
  simp [attached, mem_exterior, touches_spec]

theorem mem_matched {J : Graph} {ring : List Vertex} {v : Vertex} :
    v ∈ matched J ring ↔ Contact J ring v ∧ ∃ c ∈ contacts J ring, J.Adj v c := by
  simp [matched, mem_contacts, touches_spec]

theorem mem_assigned {J : Graph} {ring : List Vertex} {v : Vertex} :
    v ∈ assigned J ring ↔ (v ∉ ring ∧ ¬Contact J ring v) ∧ ∃ c ∈ contacts J ring, J.Adj v c := by
  simp [assigned, mem_noncontacts, touches_spec]

theorem filter_partition_length {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun a => !(p a))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih => cases h : p a <;> simp [List.filter, h] <;> omega

theorem exterior_length {ring : List Vertex} (nd : ring.Nodup) :
    (exterior ring).length + ring.length = 29 := by
  let found := (finList 29).filter (fun v => decide (v ∈ ring))
  have iff : ∀ v, v ∈ found ↔ v ∈ ring := by intro v; simp [found, finList_mem]
  have lf : found.length = ring.length := Nat.le_antisymm
    (length_le_of_nodup_subset (List.Nodup.sublist (List.filter_sublist ..) (finList_nodup 29))
      (fun v hv => (iff v).mp hv))
    (length_le_of_nodup_subset nd (fun v hv => (iff v).mpr hv))
  have hl := filter_partition_length (fun v => decide (v ∉ ring)) (finList 29)
  rw [finList_length] at hl
  have eq : ((finList 29).filter (fun v => !decide (v ∉ ring))) = found := by
    apply congrArg (fun f : Vertex → Bool => (finList 29).filter f)
    funext v
    by_cases h : v ∈ ring <;> simp [h]
  rw [eq, lf] at hl
  exact hl

theorem contact_partition_length (J : Graph) (ring : List Vertex) :
    (contacts J ring).length + (noncontacts J ring).length = (exterior ring).length :=
  filter_partition_length _ _

theorem attached_partition_length (J : Graph) (ring : List Vertex) :
    (matched J ring).length + (assigned J ring).length = (attached J ring).length := by
  have h := filter_partition_length (touches J ring) (attached J ring)
  simp only [matched, assigned, contacts, noncontacts, attached, List.filter_filter] at h ⊢
  simpa only [Bool.and_comm] using h

theorem length_exteriorNeighbors_of_contact {J : Graph} {ring : List Vertex} {c : Vertex}
    (hc : Contact J ring c)
    (uniq : ∀ a b, a ∈ ring → b ∈ ring → J.Adj c a → J.Adj c b → a = b) :
    (exteriorNeighbors J ring c).length + 1 = degree J c := by
  let intern := (neighbors J c).filter (fun v => decide (v ∈ ring))
  have inter : ∀ v, v ∈ intern ↔ J.Adj c v ∧ v ∈ ring := by
    intro v; simp [intern, mem_neighbors]
  obtain ⟨_, a, hma, ca⟩ := hc
  have ia := (inter a).mpr ⟨ca,hma⟩
  have snd : intern.length = 1 := Nat.le_antisymm
    (length_le_of_nodup_subset (m := [a]) (List.Nodup.sublist (List.filter_sublist ..) (nodup_neighbors J c))
      (fun v hv => by
        have ⟨cv,hv'⟩ := (inter v).mp hv
        simp [uniq _ _ hv' hma cv ca]))
    (length_le_of_nodup_subset (l := [a]) (by simp) (by simp [ia]))
  have pf := filter_partition_length (fun v => decide (v ∉ ring)) (neighbors J c)
  have eq : ((neighbors J c).filter (fun v => !decide (v ∉ ring))) = intern := by
    apply congrArg (fun f : Vertex → Bool => (neighbors J c).filter f)
    funext v
    by_cases h : v ∈ ring <;> simp [h]
  rw [eq, snd] at pf
  exact pf

/-- Exterior-neighbor lists of the contacts, concatenated. -/
def incidenceList (J : Graph) (ring : List Vertex) : List Vertex → List Vertex
  | [] => []
  | c :: cs => exteriorNeighbors J ring c ++ incidenceList J ring cs

theorem mem_incidenceList {J : Graph} {ring cs : List Vertex} {v : Vertex} :
    v ∈ incidenceList J ring cs ↔ ∃ c ∈ cs, J.Adj c v ∧ v ∉ ring := by
  induction cs with
  | nil => simp [incidenceList]
  | cons c cs ih =>
    rw [incidenceList, List.mem_append, mem_exteriorNeighbors, ih]
    constructor
    · intro h
      rcases h with ⟨e, o⟩ | ⟨b,m,e,o⟩
      · exact ⟨c,by simp,e,o⟩
      · exact ⟨b,List.mem_cons_of_mem _ m,e,o⟩
    · rintro ⟨b,m,e,o⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact Or.inl ⟨e,o⟩
      · exact Or.inr ⟨b,m,e,o⟩

theorem incidenceList_nodup {J : Graph} {ring cs : List Vertex} (nd : cs.Nodup)
    (sc : ∀ c ∈ cs, Contact J ring c)
    (uniq : ∀ v c d, v ∉ ring → Contact J ring c → Contact J ring d →
      J.Adj v c → J.Adj v d → c = d) : (incidenceList J ring cs).Nodup := by
  induction cs with
  | nil => exact List.Pairwise.nil
  | cons c cs ih =>
    have nd' := List.nodup_cons.mp nd
    have hc := sc c (by simp)
    change (exteriorNeighbors J ring c ++ incidenceList J ring cs).Nodup
    apply List.pairwise_append.mpr
    refine ⟨List.Nodup.sublist (List.filter_sublist ..) (nodup_neighbors J c),
      ih nd'.2 (fun b hb => sc b (List.mem_cons_of_mem _ hb)), ?_⟩
    intro u hu v hv eq
    subst v
    obtain ⟨cu, ho⟩ := mem_exteriorNeighbors.mp hu
    obtain ⟨d, dm, du, _⟩ := mem_incidenceList.mp hv
    have e := uniq _ _ _ ho hc (sc d (List.mem_cons_of_mem _ dm)) (J.symm cu) (J.symm du)
    exact nd'.1 (e.symm ▸ dm)

theorem incidence_length_lower {J : Graph} {x y r : Vertex} {ring cs : List Vertex}
    (hJ : J29 J x y r) (nd : cs.Nodup) (sc : ∀ c ∈ cs, Contact J ring c)
    (inside : x ∈ ring ∧ y ∈ ring)
    (un : ∀ c a b, Contact J ring c → a ∈ ring → b ∈ ring → J.Adj c a → J.Adj c b → a = b) :
    2 * cs.length ≤ (incidenceList J ring cs).length + (if r ∈ cs then 1 else 0) := by
  induction cs with
  | nil => simp [incidenceList]
  | cons c cs ih =>
    have nd' := List.nodup_cons.mp nd
    have hc := sc c (by simp)
    have ihBound := ih nd'.2 (fun c hc => sc c (List.mem_cons_of_mem _ hc))
    have ncx : c ≠ x := fun eq => hc.1 (eq.symm ▸ inside.1)
    have ncy : c ≠ y := fun eq => hc.1 (eq.symm ▸ inside.2)
    have z := length_exteriorNeighbors_of_contact hc (fun a b => un c a b hc)
    change 2 * (cs.length + 1) ≤
      (exteriorNeighbors J ring c ++ incidenceList J ring cs).length + (if r ∈ c :: cs then 1 else 0)
    rw [List.length_append]
    by_cases cr : c = r
    · subst c
      have dr := hJ.rDegree
      simp [nd'.1] at ihBound
      simp
      omega
    · have d := hJ.ordinaryDegree c ncx ncy cr
      simpa only [List.mem_cons, Ne.symm cr, false_or] using
        (show 2 * (cs.length + 1) ≤ (exteriorNeighbors J ring c).length +
          (incidenceList J ring cs).length + (if r ∈ cs then 1 else 0) from by omega)

theorem contacts_nodup (J : Graph) (ring : List Vertex) : (contacts J ring).Nodup :=
  ((List.filter_sublist ..).trans (List.filter_sublist ..)).nodup (finList_nodup 29)

theorem noncontacts_nodup (J : Graph) (ring : List Vertex) : (noncontacts J ring).Nodup :=
  ((List.filter_sublist ..).trans (List.filter_sublist ..)).nodup (finList_nodup 29)

theorem counting_bound {J : Graph} {x y r : Vertex} {xs : List Vertex}
    (hJ : J29 J x y r) (shortest : ShortestLength (WithoutXY J x y) x y 9)
    (anc : Path (WithoutXY J x y) x y xs) (len : xs.length = 9) :
    2 * (contacts J (xs ++ [y])).length ≤ (matched J (xs ++ [y])).length +
      (assigned J (xs ++ [y])).length + (if r ∈ contacts J (xs ++ [y]) then 1 else 0) := by
  let ring := xs ++ [y]
  let cs := contacts J ring
  have sc : ∀ c ∈ cs, Contact J ring c := fun _ h => mem_contacts.mp h
  have nd := contacts_nodup J ring
  have h := incidence_length_lower hJ nd sc ⟨path_start_mem anc, by simp [ring]⟩
    (fun _ _ _ hc => outside_unique_anchor hJ shortest anc len hc.1)
  have d := incidenceList_nodup nd sc (fun _ _ _ => no_common_contact_neighbor hJ shortest anc len)
  have le := length_le_of_nodup_subset (m := attached J ring) d (fun v hv => by
    obtain ⟨c, cm, e, o⟩ := mem_incidenceList.mp hv
    exact mem_attached.mpr ⟨o,c,cm,J.symm e⟩)
  have same := attached_partition_length J ring
  change 2 * cs.length ≤ (matched J ring).length + (assigned J ring).length + (if r ∈ cs then 1 else 0)
  simp only [cs]
  omega

theorem exterior_nineteen {J : Graph} {x y : Vertex} {xs : List Vertex}
    (anc : Path (WithoutXY J x y) x y xs) (len : xs.length = 9) :
    (exterior (xs ++ [y])).length = 19 := by
  have h := exterior_length anc.2.2
  simp [len] at h
  omega

noncomputable def anchorOf (J : Graph) (ring : List Vertex) (c : Vertex) : Vertex :=
  letI := Classical.propDecidable (Contact J ring c)
  if h : Contact J ring c then Classical.choose h.2 else c

theorem anchorOf_spec {J : Graph} {ring : List Vertex} {c : Vertex} (hc : Contact J ring c) :
    anchorOf J ring c ∈ ring ∧ J.Adj c (anchorOf J ring c) := by
  unfold anchorOf
  rw [dite_eq_left hc]
  exact Classical.choose_spec hc.2

noncomputable def label (J : Graph) (ring : List Vertex) (c : Vertex) : Nat :=
  position (anchorOf J ring c) ring

theorem position_le {l : List Vertex} {a : Vertex} (ha : a ∈ l) : position a l < l.length := by
  induction l with
  | nil => simp at ha
  | cons u us ih =>
    by_cases e : a = u
    · simp [position,e]
    · have hl := ih ((List.mem_cons.mp ha).resolve_left e)
      simp [position,e]; omega

theorem label_occupied {J : Graph} {x y r : Vertex} {xs : List Vertex}
    (hJ : J29 J x y r) (shortest : ShortestLength (WithoutXY J x y) x y 9)
    (anc : Path (WithoutXY J x y) x y xs) (len : xs.length = 9) {i : Nat} (lo : 1 ≤ i) (hi : i ≤ 8) :
    ∃ c ∈ contacts J (xs ++ [y]), label J (xs ++ [y]) c = i := by
  obtain ⟨c,a,oc,ha,ca,p⟩ := all_eight_labels hJ shortest anc len lo hi
  have hc := show Contact J (xs ++ [y]) c from ⟨oc,a,ha,ca⟩
  have z := anchorOf_spec hc
  have eq := outside_unique_anchor hJ shortest anc len oc z.1 ha z.2 ca
  exact ⟨c,mem_contacts.mpr hc,by simpa only [label,eq] using p⟩

theorem label_in_range {J : Graph} {x y r c : Vertex} {xs : List Vertex}
    (hJ : J29 J x y r) (hxy : J.Adj x y)
    (anc : Path (WithoutXY J x y) x y xs) (len : xs.length = 9) (hc : Contact J (xs ++ [y]) c) :
    1 ≤ label J (xs ++ [y]) c ∧ label J (xs ++ [y]) c ≤ 8 := by
  let a := anchorOf J (xs ++ [y]) c
  have z := anchorOf_spec hc
  have xl : position x (xs ++ [y]) = 0 := by
    cases xs with
    | nil => simp at len
    | cons u us =>
      have e : u = x := anc.1
      simp [e, position]
  have yl : position y (xs ++ [y]) = 9 := (position_at xs [] anc.2.2).trans len
  have la := position_le z.1
  have rx := no_external_at_start hJ.xDegree hxy anc (by omega) hc.1
  have ry := no_external_at_end hJ.yDegree hxy anc (by omega) hc.1
  have nx : a ≠ x := fun e => rx (J.symm (show J.Adj c a from z.2) |> fun h => e ▸ h)
  have ny : a ≠ y := fun e => ry (J.symm (show J.Adj c a from z.2) |> fun h => e ▸ h)
  have np : position a (xs ++ [y]) ≠ 0 := fun e => nx (mem_position_unique z.1 (path_start_mem anc) (e.trans xl.symm))
  have n9 : position a (xs ++ [y]) ≠ 9 := fun e => ny (mem_position_unique z.1 (by simp) (e.trans yl.symm))
  change 1 ≤ position a (xs ++ [y]) ∧ position a (xs ++ [y]) ≤ 8
  change position a (xs ++ [y]) < (xs ++ [y]).length at la
  simp [len] at la
  omega

theorem label_match {J : Graph} {x y r c d : Vertex} {xs : List Vertex}
    (hJ : J29 J x y r) (shortest : ShortestLength (WithoutXY J x y) x y 9)
    (anc : Path (WithoutXY J x y) x y xs) (len : xs.length = 9)
    (hc : Contact J (xs ++ [y]) c) (hd : Contact J (xs ++ [y]) d) (e : J.Adj c d) :
    label J (xs ++ [y]) c = label J (xs ++ [y]) d ∨
      label J (xs ++ [y]) c + 3 = label J (xs ++ [y]) d ∨
      label J (xs ++ [y]) d + 3 = label J (xs ++ [y]) c := by
  have ac := anchorOf_spec hc
  have ad := anchorOf_spec hd
  exact contact_matching_labels hJ shortest anc len hc.1 hd.1 ac.1 ad.1 ac.2 ad.2 e

/-! ## Matching parity and grouping by labels -/

theorem matched_even {l : List Vertex} {A : Vertex → Vertex → Prop}
    (nd : l.Nodup) (sym : ∀ a b, A a b → A b a) (irr : ∀ a, ¬ A a a)
    (closed : ∀ a ∈ l, ∃ b ∈ l, A a b)
    (uniq : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, A a b → A a c → b = c) :
    ∃ n, l.length = 2 * n := by
  cases l with
  | nil => exact ⟨0,rfl⟩
  | cons a as =>
    obtain ⟨b,bm,ab⟩ := closed a (by simp)
    have ba : b ≠ a := fun e => irr a (e ▸ ab)
    have bm' := (List.mem_cons.mp bm).resolve_left ba
    let rest := as.erase b
    have restMem : ∀ u ∈ rest, u ∈ a :: as := fun _ hu => List.mem_cons_of_mem _ (List.mem_of_mem_erase hu)
    have restNe : ∀ u ∈ rest, u ≠ a ∧ u ≠ b := fun u hu =>
      ⟨fun e => (List.nodup_cons.mp nd).1 (e ▸ List.mem_of_mem_erase hu),
        (List.Nodup.mem_erase_iff (List.nodup_cons.mp nd).2 |>.mp hu).1⟩
    have restClosed : ∀ u ∈ rest, ∃ v ∈ rest, A u v := by
      intro u hu
      obtain ⟨v,vm,uv⟩ := closed u (restMem u hu)
      have nu := restNe u hu
      have va : v ≠ a := fun e => nu.2 (uniq a (by simp) u (restMem u hu) b bm (e ▸ sym u v uv) ab)
      have vb : v ≠ b := fun e => nu.1
        (uniq b bm u (restMem u hu) a (by simp) (e ▸ sym u v uv) (sym a b ab))
      exact ⟨v,(List.mem_erase_of_ne vb).mpr ((List.mem_cons.mp vm).resolve_left va),uv⟩
    have rlen : rest.length = as.length - 1 := List.length_erase_of_mem bm'
    have lt : rest.length < (a :: as).length := by simp only [List.length_cons]; omega
    obtain ⟨n, eq⟩ := matched_even ((List.nodup_cons.mp nd).2.erase b) sym irr restClosed
      (fun a am b bm c cm => uniq a (restMem a am) b (restMem b bm) c (restMem c cm))
    have aspos : 0 < as.length := by cases as <;> simp_all
    refine ⟨n+1,?_⟩
    simp only [List.length_cons]
    change rest.length = 2 * n at eq
    omega
termination_by l.length

/-- Partition class for the label triples (1,4,7), (2,5,8), and pair (3,6). -/
def groupId (a : Nat) : Nat := (a - 1) % 3

theorem equal_groupId {i j : Nat} (i0 : 1 ≤ i) (i8 : i ≤ 8) (j0 : 1 ≤ j) (j8 : j ≤ 8)
    (adj : i = j ∨ i + 3 = j ∨ j + 3 = i) : groupId i = groupId j := by
  unfold groupId
  omega

noncomputable def groupList (L : Vertex → Nat) (l : List Vertex) (i : Nat) : List Vertex :=
  l.filter (fun c => decide (groupId (L c) = i))

theorem mem_groupList {L : Vertex → Nat} {l : List Vertex} {i : Nat} {c : Vertex} :
    c ∈ groupList L l i ↔ c ∈ l ∧ groupId (L c) = i := by
  simp [groupList]

theorem groupList_nodup {L : Vertex → Nat} {l : List Vertex} (nd : l.Nodup) (i : Nat) :
    (groupList L l i).Nodup := List.Nodup.sublist (List.filter_sublist ..) nd

theorem groupList_length_sum (L : Vertex → Nat) (l : List Vertex) :
    (groupList L l 0).length + (groupList L l 1).length + (groupList L l 2).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have z : groupId (L a) < 3 := Nat.mod_lt _ (by decide)
    have e : groupId (L a) = 0 ∨ groupId (L a) = 1 ∨ groupId (L a) = 2 := by omega
    rcases e with e | e | e <;> simp [groupList, List.filter, e] <;> unfold groupList at ih <;> omega

theorem stem_short_by_member {J : Graph} {x y r a : Vertex} {xs ss : List Vertex}
    (hJ : J29 J x y r) (hxy : J.Adj x y)
    (anc : Path (WithoutXY J x y) x y xs) (len : xs.length = 9) (ha : a ∈ xs ++ [y])
    (stem : Path J.Adj r a ss) (outside : ∀ b ∈ ss, b ∉ xs ++ [y])
    (hd₁ : 1 ≤ ss.length) (hd₄ : ss.length ≤ 4) :
    ss.length ≤ 2 ∧ (position a (xs ++ [y]) = 4 ∨ position a (xs ++ [y]) = 5) := by
  have hne : ss ≠ [] := fun e => by simp [e] at hd₁
  obtain ⟨pr,c,eq⟩ := list_end_split hne
  have co : c ∉ xs ++ [y] := outside c (by rw [eq]; simp)
  have ca : J.Adj c a := by
    have ww := stem.2.1
    rw [eq] at ww
    exact (to_append_iff.mp ww).2.1
  have ax : a ≠ x := fun e => no_external_at_start hJ.xDegree hxy anc (by omega) co
    (J.symm (e ▸ ca))
  have ay : a ≠ y := fun e => no_external_at_end hJ.yDegree hxy anc (by omega) co
    (J.symm (e ▸ ca))
  have ha' := (List.mem_append.mp ha).resolve_right (fun e => ay (by simpa using e))
  obtain ⟨ls,rs,q⟩ := mem_split_aux ha'
  subst xs
  exact stem_short hJ hxy anc len ax stem outside hd₁ hd₄

theorem short_stem_label {J : Graph} {x y r c : Vertex} {xs ss : List Vertex}
    (hJ : J29 J x y r) (hxy : J.Adj x y)
    (anc : Path (WithoutXY J x y) x y xs) (len : xs.length = 9)
    (hc : Contact J (xs ++ [y]) c)
    (stem : Path J.Adj r (anchorOf J (xs ++ [y]) c) ss) (outside : ∀ b ∈ ss, b ∉ xs ++ [y])
    (hd₁ : 1 ≤ ss.length) (hd₄ : ss.length ≤ 4) :
    ss.length ≤ 2 ∧ (label J (xs ++ [y]) c = 4 ∨ label J (xs ++ [y]) c = 5) :=
  stem_short_by_member hJ hxy anc len (anchorOf_spec hc).1 stem outside hd₁ hd₄

theorem stem_from_exterior_path {J : Graph} {ring : List Vertex} {r c : Vertex} {ss : List Vertex}
    (hc : Contact J ring c) (pref : Path J.Adj r c ss)
    (out : ∀ z ∈ ss, z ∉ ring) :
    Path J.Adj r (anchorOf J ring c) (ss ++ [c]) ∧ ∀ z ∈ ss ++ [c], z ∉ ring := by
  have ac := anchorOf_spec hc
  have notMem : anchorOf J ring c ∉ ss ++ [c] := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact out _ h ac.1
    · have e : anchorOf J ring c = c := by simpa using h
      exact hc.1 (e ▸ ac.1)
  refine ⟨path_extend pref ac.2 notMem, ?_⟩
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact out v hv
  · have e : v = c := by simpa using hv
    exact e.symm ▸ hc.1

theorem path_zero (A : Vertex → Vertex → Prop) (a : Vertex) : Path A a a [] :=
  ⟨rfl,trivial,by simp⟩

theorem path_one {J : Graph} {a b : Vertex} (e : J.Adj a b) : Path J.Adj a b [a] := by
  have ne : a ≠ b := fun eq => J.loopless b (eq ▸ e)
  exact ⟨rfl,⟨e,trivial⟩,by simp [ne]⟩

theorem path_two {J : Graph} {a b c : Vertex} (ab : J.Adj a b) (bc : J.Adj b c) (ne : a ≠ c) :
    Path J.Adj a c [a,b] := by
  exact path_extend (path_one ab) bc (by
    have bn : c ≠ b := fun e => J.loopless b (e ▸ bc)
    simp [Ne.symm ne,bn])

theorem path_three {J : Graph} {a b c d : Vertex} (ab : J.Adj a b) (bc : J.Adj b c) (cd : J.Adj c d)
    (ac : a ≠ c) (ad : a ≠ d) (bd : b ≠ d) : Path J.Adj a d [a,b,c] := by
  exact path_extend (path_two ab bc ac) cd (by
    have dn : d ≠ c := fun e => J.loopless c (e ▸ cd)
    simp [Ne.symm ad,Ne.symm bd,dn])

theorem all_of_size_eq {small big : List Vertex} (nd : small.Nodup)
    (sub : ∀ a ∈ small, a ∈ big) (eq : small.length = big.length) : ∀ a ∈ big, a ∈ small := by
  intro a ab
  by_cases am : a ∈ small
  · exact am
  · exfalso
    have le := length_le_of_nodup_subset (m := big.erase a) nd (fun b bm =>
      (List.mem_erase_of_ne (show b ≠ a from fun e => am (e ▸ bm))).mpr (sub b bm))
    rw [List.length_erase_of_mem ab] at le
    have pos : 0 < big.length := by cases big <;> simp_all
    omega

theorem smaller_if_missing {small big : List Vertex} (nd : small.Nodup)
    (sub : ∀ a ∈ small, a ∈ big) {v : Vertex} (vb : v ∈ big) (vs : v ∉ small) :
    small.length + 1 ≤ big.length := by
  have le := length_le_of_nodup_subset nd sub
  by_cases eq : small.length = big.length
  · exact (vs (all_of_size_eq nd sub eq v vb)).elim
  · omega

structure MatchData (L : Vertex → Nat) (A : Vertex → Vertex → Prop) (C M : List Vertex) : Prop where
  cnd : C.Nodup
  mnd : M.Nodup
  sub : ∀ c ∈ M, c ∈ C
  irref : ∀ c, ¬ A c c
  sym : ∀ a b, A a b → A b a
  range : ∀ c ∈ C, 1 ≤ L c ∧ L c ≤ 8
  cover : ∀ i, 1 ≤ i → i ≤ 8 → ∃ c ∈ C, L c = i
  closed : ∀ c ∈ M, ∃ d ∈ M, A c d
  uniq : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, A a b → A a c → b = c
  labels : ∀ a ∈ C, ∀ b ∈ C, A a b → L a = L b ∨ L a + 3 = L b ∨ L b + 3 = L a

namespace MatchData
variable {L : Vertex → Nat} {A : Vertex → Vertex → Prop} {C M : List Vertex}
variable (D : MatchData L A C M)
include D

theorem groupSub (i : Nat) : ∀ c ∈ groupList L M i, c ∈ groupList L C i := by
  intro c hc
  obtain ⟨hm,hg⟩ := mem_groupList.mp hc
  exact mem_groupList.mpr ⟨D.sub c hm,hg⟩

theorem groupUpper (i : Nat) : (groupList L M i).length ≤ (groupList L C i).length :=
  length_le_of_nodup_subset (groupList_nodup D.mnd i) (D.groupSub i)

theorem groupFull {i : Nat} (eq : (groupList L M i).length = (groupList L C i).length)
    {c : Vertex} (hc : c ∈ C) (cg : groupId (L c) = i) : c ∈ M :=
  (mem_groupList.mp (all_of_size_eq (groupList_nodup D.mnd i) (D.groupSub i) eq c (mem_groupList.mpr ⟨hc,cg⟩))).1

theorem groupClosed {i : Nat} {c : Vertex} (h : c ∈ groupList L M i) :
    ∃ d ∈ groupList L M i, A c d := by
  have cm := mem_groupList.mp h
  obtain ⟨d,dm,e⟩ := D.closed c cm.1
  have hcc := D.sub c cm.1
  have hdc := D.sub d dm
  have cr := D.range c hcc
  have dr := D.range d hdc
  have eq := equal_groupId cr.1 cr.2 dr.1 dr.2 (D.labels c hcc d hdc e)
  exact ⟨d,mem_groupList.mpr ⟨dm,eq.symm.trans cm.2⟩,e⟩

theorem groupEven (i : Nat) : ∃ m, (groupList L M i).length = 2 * m :=
  matched_even (groupList_nodup D.mnd i) D.sym D.irref (fun _ hc => D.groupClosed hc)
    (fun a ha b hb c hc => D.uniq a (mem_groupList.mp (D.groupSub _ a ha)).1
      b (mem_groupList.mp (D.groupSub _ b hb)).1 c (mem_groupList.mp (D.groupSub _ c hc)).1)

theorem three_reps (i : Nat) (hi : i = 1 ∨ i = 2) :
    ∃ l m h, l ∈ groupList L C (i-1) ∧ m ∈ groupList L C (i-1) ∧ h ∈ groupList L C (i-1) ∧
      L l = i ∧ L m = i+3 ∧ L h = i+6 := by
  obtain ⟨l,lm,el⟩ := D.cover i (by omega) (by omega)
  obtain ⟨m,mm,em⟩ := D.cover (i+3) (by omega) (by omega)
  obtain ⟨h,hm,eh⟩ := D.cover (i+6) (by omega) (by omega)
  refine ⟨l,m,h,mem_groupList.mpr ⟨lm,?_⟩,mem_groupList.mpr ⟨mm,?_⟩,
    mem_groupList.mpr ⟨hm,?_⟩,el,em,eh⟩ <;> unfold groupId <;> omega

theorem groupLowerThree (i : Nat) (hi : i = 1 ∨ i = 2) : 3 ≤ (groupList L C (i-1)).length := by
  obtain ⟨l,m,h,lm,mm,hm,el,em,eh⟩ := D.three_reps i hi
  have lm' : l ≠ m := fun e => by rw [e] at el; omega
  have lh : l ≠ h := fun e => by rw [e] at el; omega
  have mh : m ≠ h := fun e => by rw [e] at em; omega
  exact length_le_of_nodup_subset (l := [l,m,h]) (by simp [lm',lh,mh]) (by simp [lm,mm,hm])

theorem groupLowerTwo : 2 ≤ (groupList L C 2).length := by
  obtain ⟨l,lm,el⟩ := D.cover 3 (by decide) (by decide)
  obtain ⟨h,hm,eh⟩ := D.cover 6 (by decide) (by decide)
  have lh : l ≠ h := fun e => by rw [e] at el; omega
  have hl : l ∈ groupList L C 2 := mem_groupList.mpr ⟨lm,by rw [el]; decide⟩
  have hh : h ∈ groupList L C 2 := mem_groupList.mpr ⟨hm,by rw [eh]; decide⟩
  exact length_le_of_nodup_subset (l := [l,h]) (by simp [lh]) (by simp [hl,hh])

theorem groupThreeUnmatched {i : Nat} (hi : i = 1 ∨ i = 2) {m : Vertex} (mc : m ∈ C) (ml : L m = i+3)
    (size : (groupList L C (i-1)).length = 3) (notm : m ∉ M) :
    (groupList L M (i-1)).length = 0 := by
  obtain ⟨l,_,h,lm,_,hm,el,_,eh⟩ := D.three_reps i hi
  have mm : m ∈ groupList L C (i-1) := mem_groupList.mpr ⟨mc,by unfold groupId; omega⟩
  have lm' : l ≠ m := fun e => by rw [e] at el; omega
  have lh : l ≠ h := fun e => by rw [e] at el; omega
  have mh : m ≠ h := fun e => by rw [e] at ml; omega
  have all := all_of_size_eq (small := [l,m,h]) (big := groupList L C (i-1))
    (by simp [lm',lh,mh]) (by simp [lm,mm,hm]) (by simpa using size.symm)
  have two : ∀ c ∈ groupList L M (i-1), c = l ∨ c = h := by
    intro c cm
    have z := all c (D.groupSub _ c cm)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at z
    rcases z with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (notm (mem_groupList.mp cm).1).elim
    · exact Or.inr rfl
  have noedge : ¬ A l h := fun e => by
    have z := D.labels l (mem_groupList.mp lm).1 h (mem_groupList.mp hm).1 e
    omega
  have impossible : ∀ c, c ∉ groupList L M (i-1) := by
    intro c cm
    obtain ⟨d,dm,e⟩ := D.groupClosed cm
    rcases two c cm with rfl | rfl <;> rcases two d dm with rfl | rfl
    · exact D.irref _ e
    · exact noedge e
    · exact noedge (D.sym _ _ e)
    · exact D.irref _ e
  generalize hlist : groupList L M (i-1) = G at *
  cases G with
  | nil => rfl
  | cons a as => exact (impossible a (by simp)).elim

theorem groupFourSameMiddle {i : Nat} (hi : i = 1 ∨ i = 2) {p q : Vertex}
    (pc : p ∈ C) (qc : q ∈ C) (pl : L p = i+3) (ql : L q = i+3) (e : A p q)
    (size : (groupList L C (i-1)).length = 4) : (groupList L M (i-1)).length ≤ 2 := by
  obtain ⟨l,_,h,lm,_,hm,el,_,eh⟩ := D.three_reps i hi
  have pM : p ∈ groupList L C (i-1) := mem_groupList.mpr ⟨pc,by unfold groupId; omega⟩
  have qM : q ∈ groupList L C (i-1) := mem_groupList.mpr ⟨qc,by unfold groupId; omega⟩
  have lp : l ≠ p := fun eq => by rw [eq] at el; omega
  have lq : l ≠ q := fun eq => by rw [eq] at el; omega
  have lh : l ≠ h := fun eq => by rw [eq] at el; omega
  have pq : p ≠ q := fun eq => D.irref _ (eq ▸ e)
  have ph : p ≠ h := fun eq => by rw [eq] at pl; omega
  have qh : q ≠ h := fun eq => by rw [eq] at ql; omega
  have all := all_of_size_eq (small := [l,p,q,h]) (big := groupList L C (i-1))
    (by simp [lp,lq,lh,pq,ph,qh]) (by simp [lm,pM,qM,hm]) (by simpa using size.symm)
  have noedge : ¬ A l h := fun e => by
    have z := D.labels l (mem_groupList.mp lm).1 h (mem_groupList.mp hm).1 e
    omega
  have lockP : ∀ c ∈ C, A c p → c = q := fun c cm cp => D.uniq p pc c cm q qc (D.sym _ _ cp) e
  have lockQ : ∀ c ∈ C, A c q → c = p := fun c cm cq => D.uniq q qc c cm p pc (D.sym _ _ cq) (D.sym _ _ e)
  have sub : ∀ c ∈ groupList L M (i-1), c ∈ [p,q] := by
    intro c cm
    have z := all c (D.groupSub _ c cm)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at z
    rcases z with rfl | rfl | rfl | rfl
    · exfalso
      obtain ⟨d,dm,ed⟩ := D.groupClosed cm
      have dz := all d (D.groupSub _ d dm)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at dz
      rcases dz with rfl | rfl | rfl | rfl
      · exact D.irref _ ed
      · exact lq (lockP _ (mem_groupList.mp lm).1 ed)
      · exact lp (lockQ _ (mem_groupList.mp lm).1 ed)
      · exact noedge ed
    · simp
    · simp
    · exfalso
      obtain ⟨d,dm,ed⟩ := D.groupClosed cm
      have dz := all d (D.groupSub _ d dm)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at dz
      rcases dz with rfl | rfl | rfl | rfl
      · exact noedge (D.sym _ _ ed)
      · exact qh (lockP _ (mem_groupList.mp hm).1 ed).symm
      · exact ph (lockQ _ (mem_groupList.mp hm).1 ed).symm
      · exact D.irref _ ed
  exact length_le_of_nodup_subset (groupList_nodup D.mnd _) sub
end MatchData

namespace MatchData
variable {L : Vertex → Nat} {A : Vertex → Vertex → Prop} {C M : List Vertex}
variable (D : MatchData L A C M)
include D

theorem groupThreeCenterMatched {i : Nat} (hi : i = 1 ∨ i = 2) {c : Vertex} (hc : c ∈ C) (cl : L c = i+3)
    (size : (groupList L C (i-1)).length = 3) (used : 0 < (groupList L M (i-1)).length) : c ∈ M := by
  by_cases hm : c ∈ M
  · exact hm
  · have z := D.groupThreeUnmatched hi hc cl size hm
    omega

theorem groupSameMiddleLower {i : Nat} (hi : i = 1 ∨ i = 2) {p q : Vertex}
    (pc : p ∈ C) (qc : q ∈ C) (pl : L p = i+3) (ql : L q = i+3) (e : A p q) :
    4 ≤ (groupList L C (i-1)).length := by
  obtain ⟨l,_,h,lm,_,hm,el,_,eh⟩ := D.three_reps i hi
  have pM : p ∈ groupList L C (i-1) := mem_groupList.mpr ⟨pc,by unfold groupId; omega⟩
  have qM : q ∈ groupList L C (i-1) := mem_groupList.mpr ⟨qc,by unfold groupId; omega⟩
  have lp : l ≠ p := fun eq => by rw [eq] at el; omega
  have lq : l ≠ q := fun eq => by rw [eq] at el; omega
  have lh : l ≠ h := fun eq => by rw [eq] at el; omega
  have pq : p ≠ q := fun eq => D.irref _ (eq ▸ e)
  have ph : p ≠ h := fun eq => by rw [eq] at pl; omega
  have qh : q ≠ h := fun eq => by rw [eq] at ql; omega
  exact length_le_of_nodup_subset (l := [l,p,q,h]) (by simp [lp,lq,lh,pq,ph,qh]) (by simp [lm,pM,qM,hm])

theorem groupMissing {i : Nat} {r : Vertex} (rc : r ∈ C) (rg : groupId (L r) = i) (rm : r ∉ M) :
    (groupList L M i).length + 1 ≤ (groupList L C i).length :=
  smaller_if_missing (groupList_nodup D.mnd _) (D.groupSub _)
    (mem_groupList.mpr ⟨rc,rg⟩) (fun h => rm (mem_groupList.mp h).1)

/-! ## The cases with eight, nine or ten contacts -/

theorem exterior_port_count {t assigned : Nat} (total : C.length + t = 19) (u : assigned ≤ t)
    (budget : 2 * C.length ≤ M.length + assigned) :
    (∀ c ∈ C, L c = 4 ∨ L c = 5 → c ∈ M) ∧
    ((C.length = 8 ∧ 10 ≤ assigned) ∨ (C.length = 9 ∧ assigned = t)) := by
  have csum := groupList_length_sum L C
  have msum := groupList_length_sum L M
  have g0 := D.groupLowerThree 1 (Or.inl rfl)
  have g1 := D.groupLowerThree 2 (Or.inr rfl)
  simp only [show 1 - 1 = 0 by decide, show 2 - 1 = 1 by decide] at g0 g1
  have g2 := D.groupLowerTwo
  have u0 := D.groupUpper 0
  have u1 := D.groupUpper 1
  have u2 := D.groupUpper 2
  obtain ⟨p0,h0⟩ := D.groupEven 0
  obtain ⟨p1,h1⟩ := D.groupEven 1
  obtain ⟨p2,h2⟩ := D.groupEven 2
  have minThree : 3 ≤ p0 + p1 + p2 := by omega
  have minFour : C.length = 9 → 4 ≤ p0 + p1 + p2 := by omega
  have full : ∀ i, i = 0 ∨ i = 1 → ∀ c ∈ C, L c = i+4 → c ∈ M := by
    intro i hi c hc hl
    by_cases sc : C.length = 9
    · have pf := minFour sc
      rcases hi with rfl | rfl
      · by_cases s : (groupList L C 0).length = 3
        · exact D.groupThreeCenterMatched (i := 1) (Or.inl rfl) hc hl s (show 0 < (groupList L M 0).length from by omega)
        · exact D.groupFull (i := 0) (by omega) hc (by rw [hl]; decide)
      · by_cases s : (groupList L C 1).length = 3
        · exact D.groupThreeCenterMatched (i := 2) (Or.inr rfl) hc hl s (show 0 < (groupList L M 1).length from by omega)
        · exact D.groupFull (i := 1) (by omega) hc (by rw [hl]; decide)
    have s8 : C.length = 8 := by omega
    rcases hi with rfl | rfl
    · by_cases s : (groupList L C 0).length = 3
      · exact D.groupThreeCenterMatched (i := 1) (Or.inl rfl) hc hl s (show 0 < (groupList L M 0).length from by omega)
      · exact D.groupFull (i := 0) (by omega) hc (by rw [hl]; decide)
    · by_cases s : (groupList L C 1).length = 3
      · exact D.groupThreeCenterMatched (i := 2) (Or.inr rfl) hc hl s (show 0 < (groupList L M 1).length from by omega)
      · exact D.groupFull (i := 1) (by omega) hc (by rw [hl]; decide)
  refine ⟨fun c hc hl => hl.elim (full 0 (Or.inl rfl) c hc) (full 1 (Or.inr rfl) c hc), ?_⟩
  omega

theorem contact_port_count {t assigned : Nat} {r : Vertex}
    (total : C.length + t = 19) (u : assigned ≤ t)
    (budget : 2 * C.length ≤ M.length + assigned + 1) (rc : r ∈ C) (rl : L r = 4 ∨ L r = 5)
    (same : ∀ c ∈ C, A r c → L c = L r) : C.length = 8 ∧ r ∉ M ∧ assigned = t := by
  have csum := groupList_length_sum L C
  have msum := groupList_length_sum L M
  have g0 := D.groupLowerThree 1 (Or.inl rfl)
  have g1 := D.groupLowerThree 2 (Or.inr rfl)
  simp only [show 1 - 1 = 0 by decide, show 2 - 1 = 1 by decide] at g0 g1
  have g2 := D.groupLowerTwo
  have u0 := D.groupUpper 0
  have u1 := D.groupUpper 1
  have u2 := D.groupUpper 2
  obtain ⟨p0,h0⟩ := D.groupEven 0
  obtain ⟨p1,h1⟩ := D.groupEven 1
  obtain ⟨p2,h2⟩ := D.groupEven 2
  have nrm : r ∉ M := by
    intro rm
    obtain ⟨p,pm,e⟩ := D.closed r rm
    have pc := D.sub p pm
    have pl := same p pc e
    rcases rl with r4 | r5
    · have lb := D.groupSameMiddleLower (i := 1) (Or.inl rfl) rc pc r4 (pl.trans r4) e
      simp only [show 1 - 1 = 0 by decide] at lb
      have eq : (groupList L C 0).length = 4 := by omega
      have ub := D.groupFourSameMiddle (i := 1) (Or.inl rfl) rc pc r4 (pl.trans r4) e eq
      simp only [show 1 - 1 = 0 by decide] at ub
      omega
    · have lb := D.groupSameMiddleLower (i := 2) (Or.inr rfl) rc pc r5 (pl.trans r5) e
      simp only [show 2 - 1 = 1 by decide] at lb
      have eq : (groupList L C 1).length = 4 := by omega
      have ub := D.groupFourSameMiddle (i := 2) (Or.inr rfl) rc pc r5 (pl.trans r5) e eq
      simp only [show 2 - 1 = 1 by decide] at ub
      omega
  have small : C.length ≤ 9 := by
    have hm := smaller_if_missing D.mnd D.sub rc nrm
    omega
  rcases rl with r4 | r5
  · have rg : groupId (L r) = 0 := by rw [r4]; decide
    have gap := D.groupMissing rc rg nrm
    by_cases sz : (groupList L C 0).length = 3
    · have mz := D.groupThreeUnmatched (i := 1) (Or.inl rfl) rc r4 sz nrm
      simp only [show 1 - 1 = 0 by decide] at mz
      exact ⟨by omega,nrm,by omega⟩
    · omega
  · have rg : groupId (L r) = 1 := by rw [r5]; decide
    have gap := D.groupMissing rc rg nrm
    by_cases sz : (groupList L C 1).length = 3
    · have mz := D.groupThreeUnmatched (i := 2) (Or.inr rfl) rc r5 sz nrm
      simp only [show 2 - 1 = 1 by decide] at mz
      exact ⟨by omega,nrm,by omega⟩
    · omega
end MatchData

/-! ## Transfer to the graph and finish the remaining degree contradictions -/

theorem matchDataFrom {J : Graph} {x y r : Vertex} {xs : List Vertex}
    (hJ : J29 J x y r) (hxy : J.Adj x y) (shortest : ShortestLength (WithoutXY J x y) x y 9)
    (anc : Path (WithoutXY J x y) x y xs) (len : xs.length = 9) :
    MatchData (label J (xs ++ [y])) J.Adj (contacts J (xs ++ [y])) (matched J (xs ++ [y])) := by
  let ring := xs ++ [y]
  have cnd := contacts_nodup J ring
  exact {
    cnd := cnd
    mnd := List.Nodup.sublist (List.filter_sublist ..) cnd
    sub := fun _ h => mem_contacts.mpr (mem_matched.mp h).1
    irref := J.loopless
    sym := fun _ _ h => J.symm h
    range := fun _ h => label_in_range hJ hxy anc len (mem_contacts.mp h)
    cover := fun _ hlo hhi => label_occupied hJ shortest anc len hlo hhi
    closed := fun c cm => by
      obtain ⟨cc,d,dm,e⟩ := mem_matched.mp cm
      exact ⟨d,mem_matched.mpr ⟨mem_contacts.mp dm,c,mem_contacts.mpr cc,J.symm e⟩,e⟩
    uniq := fun a ac _ bc _ dc ab ad => no_common_contact_neighbor hJ shortest anc len
      (mem_contacts.mp ac).1 (mem_contacts.mp bc) (mem_contacts.mp dc) ab ad
    labels := fun _ ac _ dc e => label_match hJ shortest anc len (mem_contacts.mp ac) (mem_contacts.mp dc) e
  }

theorem assigned_nodup (J : Graph) (ring : List Vertex) : (assigned J ring).Nodup :=
  List.Nodup.sublist (List.filter_sublist ..) (noncontacts_nodup J ring)

theorem assigned_subset {J : Graph} {ring : List Vertex} {v : Vertex} (vA : v ∈ assigned J ring) :
    v ∈ noncontacts J ring := mem_noncontacts.mpr (mem_assigned.mp vA).1

theorem not_assigned_center {J : Graph} {x y r : Vertex} {xs : List Vertex}
    (hJ : J29 J x y r) (hxy : J.Adj x y)
    (anc : Path (WithoutXY J x y) x y xs) (len : xs.length = 9)
    (allMid : ∀ c ∈ contacts J (xs ++ [y]), label J (xs ++ [y]) c = 4 ∨ label J (xs ++ [y]) c = 5 →
      c ∈ matched J (xs ++ [y])) : r ∉ assigned J (xs ++ [y]) := by
  intro ra
  obtain ⟨⟨ro,rnot⟩,c,cc,rc⟩ := mem_assigned.mp ra
  have hc := mem_contacts.mp cc
  have s2 := stem_from_exterior_path hc (path_one rc) (fun v hv => by
    have eq : v = r := by simpa using hv
    exact eq.symm ▸ ro)
  have mid := (short_stem_label hJ hxy anc len hc s2.1 s2.2 (show 1 ≤ 2 from by decide) (show 2 ≤ 4 from by decide)).2
  obtain ⟨_,d,dc,cd⟩ := mem_matched.mp (allMid c cc mid)
  have hd := mem_contacts.mp dc
  have ne : r ≠ d := fun eq => rnot (eq.symm ▸ hd)
  have s3 := stem_from_exterior_path hd (path_two rc cd ne) (fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> first | exact ro | exact hc.1)
  have z := (short_stem_label hJ hxy anc len hd s3.1 s3.2 (show 1 ≤ 3 from by decide) (show 3 ≤ 4 from by decide)).1
  exact (by decide : ¬ (3 ≤ 2)) z

theorem outside_port_finish {J : Graph} {x y r : Vertex} {xs : List Vertex}
    (hJ : J29 J x y r) (hxy : J.Adj x y)
    (anc : Path (WithoutXY J x y) x y xs) (len : xs.length = 9)
    (rn : r ∈ noncontacts J (xs ++ [y])) (ra : r ∉ assigned J (xs ++ [y]))
    (bound : 10 ≤ (assigned J (xs ++ [y])).length) (nt : (noncontacts J (xs ++ [y])).length = 11) : False := by
  let ring := xs ++ [y]
  let ns := noncontacts J ring
  let aa := assigned J ring
  have ax : ∀ c ∈ aa, c ∈ ns.erase r := fun c cm =>
    (List.mem_erase_of_ne (show c ≠ r from fun e => ra (e ▸ cm))).mpr (assigned_subset cm)
  have al := length_le_of_nodup_subset (assigned_nodup J ring) ax
  have el : (ns.erase r).length = 10 := by rw [List.length_erase_of_mem rn]; exact congrArg (· - 1) nt
  have alc : aa.length = (ns.erase r).length := Nat.le_antisymm al (el.symm ▸ bound)
  have all := all_of_size_eq (assigned_nodup J ring) ax alc
  have deg : (neighbors J r).length = 2 := hJ.rDegree
  have hv : ∃ v, J.Adj r v := by
    generalize hh : neighbors J r = l at deg
    cases l with
    | nil => simp at deg
    | cons v vs => exact ⟨v,mem_neighbors.mp (hh.symm ▸ List.mem_cons_self)⟩
  obtain ⟨v,rv⟩ := hv
  have rn' := mem_noncontacts.mp rn
  have vo : v ∉ ring := fun h => rn'.2 ⟨rn'.1,v,h,rv⟩
  have nvc : ¬Contact J ring v := fun vc => ra (mem_assigned.mpr ⟨rn',v,mem_contacts.mpr vc,rv⟩)
  have vn : v ∈ ns := mem_noncontacts.mpr ⟨vo,nvc⟩
  have vne : v ≠ r := fun e => J.loopless r (e ▸ rv)
  have va := all v ((List.mem_erase_of_ne vne).mpr vn)
  obtain ⟨_,c,cc,vc⟩ := mem_assigned.mp va
  have hc := mem_contacts.mp cc
  have ne : r ≠ c := fun e => rn'.2 (e.symm ▸ hc)
  have s3 := stem_from_exterior_path hc (path_two rv vc ne) (fun b hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> first | exact rn'.1 | exact vo)
  have z := (short_stem_label hJ hxy anc len hc s3.1 s3.2 (show 1 ≤ 3 from by decide) (show 3 ≤ 4 from by decide)).1
  exact (by decide : ¬ (3 ≤ 2)) z

theorem contact_port_finish {J : Graph} {x y r : Vertex} {xs : List Vertex}
    (hJ : J29 J x y r) (hxy : J.Adj x y) (shortest : ShortestLength (WithoutXY J x y) x y 9)
    (anc : Path (WithoutXY J x y) x y xs) (len : xs.length = 9)
    (rc : r ∈ contacts J (xs ++ [y])) (rm : r ∉ matched J (xs ++ [y]))
    (sat : (assigned J (xs ++ [y])).length = (noncontacts J (xs ++ [y])).length) : False := by
  let ring := xs ++ [y]
  let ns := noncontacts J ring
  let aa := assigned J ring
  let C := contacts J ring
  have all : ∀ v ∈ ns, v ∈ aa := all_of_size_eq (assigned_nodup J ring) (fun _ h => assigned_subset h) sat
  have hr := mem_contacts.mp rc
  have z := length_exteriorNeighbors_of_contact hr (fun _ _ => outside_unique_anchor hJ shortest anc len hr.1)
  rw [hJ.rDegree] at z
  let rn := exteriorNeighbors J ring r
  have zl : rn.length = 1 := by change rn.length + 1 = 2 at z; omega
  have one : ∃ u, rn = [u] := by
    cases e : rn with
    | nil => simp [e] at zl
    | cons u us =>
      cases us with
      | nil => exact ⟨u,rfl⟩
      | cons z zs => simp [e] at zl
  obtain ⟨u,e⟩ := one
  have um : u ∈ rn := by simp [e]
  have ⟨ru,uo⟩ := mem_exteriorNeighbors.mp um
  have rUn : ∀ c ∈ C, ¬J.Adj r c := fun c cm ec => rm (mem_matched.mpr ⟨hr,c,cm,ec⟩)
  have unc : ¬Contact J ring u := fun uc => rUn u (mem_contacts.mpr uc) ru
  have ux : u ≠ x := fun h => uo (h.symm ▸ path_start_mem anc)
  have uy : u ≠ y := fun h => uo (h.symm ▸ (by simp [ring] : y ∈ ring))
  have ur : u ≠ r := fun h => J.loopless r (h ▸ ru)
  have deg := hJ.ordinaryDegree u ux uy ur
  have next : ∃ v, J.Adj u v ∧ v ≠ r := by
    by_cases ex : ∃ v, J.Adj u v ∧ v ≠ r
    · exact ex
    · exfalso
      have sub : ∀ v ∈ neighbors J u, v ∈ [r] := by
        intro v vm
        by_cases vr : v = r
        · simp [vr]
        · exact (ex ⟨v,mem_neighbors.mp vm,vr⟩).elim
      have le := length_le_of_nodup_subset (nodup_neighbors J u) sub
      change 3 ≤ (neighbors J u).length at deg
      simp at le
      omega
  obtain ⟨v,uv,vr⟩ := next
  have vo : v ∉ ring := fun h => unc ⟨uo,v,h,uv⟩
  have vnc : ¬Contact J ring v := fun vc => vr
    (no_common_contact_neighbor hJ shortest anc len uo vc hr uv (J.symm ru))
  have vn : v ∈ ns := mem_noncontacts.mpr ⟨vo,vnc⟩
  obtain ⟨_,c,cc,vc⟩ := mem_assigned.mp (all v vn)
  have hc := mem_contacts.mp cc
  have cr : c ≠ r := by
    intro eq
    subst c
    have vm : v ∈ rn := mem_exteriorNeighbors.mpr ⟨J.symm vc,vo⟩
    have vu : v = u := by simpa [e] using vm
    exact J.loopless u (vu ▸ uv)
  have uc : u ≠ c := fun eq => unc (eq.symm ▸ hc)
  have s4 := stem_from_exterior_path hc (path_three ru uv vc (Ne.symm vr) (Ne.symm cr) uc) (fun b hb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> first | exact hr.1 | exact uo | exact vo)
  have bad := (short_stem_label hJ hxy anc len hc s4.1 s4.2 (show 1 ≤ 4 from by decide) (show 4 ≤ 4 from by decide)).1
  exact (by decide : ¬ (4 ≤ 2)) bad

/-- If the alternate x--y geodesic exists in the exact J29 torso with xy present,
its number of edges cannot be nine. No connectivity or cubicity premise is used. -/
theorem shortest_withoutXY_ne_nine {J : Graph} {x y r : Vertex}
    (hJ : J29 J x y r) (hxy : J.Adj x y) {n : Nat}
    (hmin : ShortestLength (WithoutXY J x y) x y n) : n ≠ 9 := by
  intro hn
  subst n
  obtain ⟨xs,anc,len⟩ := hmin.1
  let ring := xs ++ [y]
  let C := contacts J ring
  let T := noncontacts J ring
  let M := matched J ring
  let U := assigned J ring
  let L := label J ring
  have D : MatchData L J.Adj C M := matchDataFrom hJ hxy hmin anc len
  have rOut : r ∉ ring := anchor_avoids_r hJ anc len
  have total : C.length + T.length = 19 := (contact_partition_length J ring).trans (exterior_nineteen anc len)
  have up : U.length ≤ T.length := length_le_of_nodup_subset (assigned_nodup J ring) (fun _ => assigned_subset)
  have budget : 2 * C.length ≤ M.length + U.length + (if r ∈ C then 1 else 0) := counting_bound hJ hmin anc len
  by_cases rc : r ∈ C
  · have hr := mem_contacts.mp rc
    have stem1 := stem_from_exterior_path hr (path_zero J.Adj r) (by simp)
    have mid : L r = 4 ∨ L r = 5 := (short_stem_label hJ hxy anc len hr stem1.1 stem1.2
      (show 1 ≤ 1 from by decide) (show 1 ≤ 4 from by decide)).2
    have same : ∀ c ∈ C, J.Adj r c → L c = L r := by
      intro c cc e
      have hc := mem_contacts.mp cc
      have stem2 := stem_from_exterior_path hc (path_one e) (fun v hv => by
        have eq : v = r := by simpa using hv
        exact eq.symm ▸ rOut)
      have cm : L c = 4 ∨ L c = 5 := (short_stem_label hJ hxy anc len hc stem2.1 stem2.2
        (show 1 ≤ 2 from by decide) (show 2 ≤ 4 from by decide)).2
      have lim := D.labels r rc c cc e
      omega
    rw [ite_eq_left rc] at budget
    obtain ⟨_,rm,sat⟩ := D.contact_port_count total up budget rc mid same
    exact contact_port_finish hJ hxy hmin anc len rc rm sat
  · rw [ite_eq_right rc, Nat.add_zero] at budget
    obtain ⟨allMid,rest⟩ := D.exterior_port_count total up budget
    have rn : r ∈ T := mem_noncontacts.mpr ⟨rOut,fun h => rc (mem_contacts.mpr h)⟩
    have ra : r ∉ U := not_assigned_center hJ hxy anc len allMid
    rcases rest with ⟨s8,lo⟩ | ⟨_,sat⟩
    · exact outside_port_finish hJ hxy anc len rn ra lo (by omega : T.length = 11)
    · exact ra (all_of_size_eq (assigned_nodup J ring) (fun _ => assigned_subset) sat r rn)

#print axioms shortest_withoutXY_ne_nine

end Erdos64.M9
