import Lean

namespace BeersBotnan

/-- The ten possible edges of a simple graph on five labeled vertices. -/
def edgeTable : List (Nat × Nat) :=
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]

abbrev Graph := BitVec 10

def hasEdge (g : Graph) (u v : Nat) : Bool :=
  (edgeTable.zipIdx).any fun ((a,b), i) =>
    ((u == a && v == b) || (u == b && v == a)) && g.getLsbD i

def edgeCount (g : Graph) : Nat :=
  ((List.range 10).filter g.getLsbD).length

/-- The mod-two simplicial boundary of an edge chain. -/
def edgeBoundary (c : Graph) : BitVec 5 :=
  edgeTable.zipIdx.foldl (fun acc ((a,b), i) =>
    if c.getLsbD i then acc ^^^ ((1 : BitVec 5) <<< a) ^^^ ((1 : BitVec 5) <<< b)
    else acc) 0

/-- Binary edge chains supported on the graph whose boundary is zero. -/
def IsCycle (g c : Graph) : Prop := g &&& c = c ∧ edgeBoundary c = 0

instance (g c : Graph) : Decidable (IsCycle g c) :=
  inferInstanceAs (Decidable (_ = _ ∧ _ = _))

/-- Cycle masks of the complete graph. The kernel independently checks the table. -/
private def completeGraphCycles : List Graph :=
  [0, 19, 37, 54, 73, 90, 108, 127, 134, 149, 163, 176,
   207, 220, 234, 249, 266, 281, 303, 316, 323, 336, 358, 373,
   396, 415, 425, 442, 453, 470, 480, 499, 524, 543, 553, 570,
   581, 598, 608, 627, 650, 665, 687, 700, 707, 720, 742, 757,
   774, 789, 803, 816, 847, 860, 874, 889, 896, 915, 933, 950,
   969, 986, 1004, 1023]

private theorem completeGraphCyclesChecked :
    ((List.range 1024).all fun i =>
      let c : Graph := BitVec.ofNat 10 i
      completeGraphCycles.contains c == (edgeBoundary c == 0)) = true := by
  decide +kernel

private theorem mem_completeGraphCycles (c : Graph) :
    c ∈ completeGraphCycles ↔ edgeBoundary c = 0 := by
  have h := List.all_eq_true.mp completeGraphCyclesChecked c.toNat
    (List.mem_range.mpr c.isLt)
  have hc : BitVec.ofNat 10 c.toNat = c := by simp
  simp only [hc, beq_iff_eq] at h
  rw [← List.contains_iff_mem, h]
  exact beq_iff_eq

def cycles (g : Graph) : List Graph :=
  completeGraphCycles.filter fun c => g &&& c == c

theorem mem_cycles (g c : Graph) : c ∈ cycles g ↔ IsCycle g c := by
  simp [cycles, mem_completeGraphCycles, IsCycle, and_comm]

/-- The edge-coordinate vector of the edge between two specified vertices. -/
def edgeChain (u v : Nat) : Graph :=
  edgeTable.zipIdx.foldl (fun acc ((a,b), i) =>
    if u == a && v == b then acc ||| ((1 : Graph) <<< i) else acc) 0

/-- Each entry is the simplicial boundary of a triangle of the clique complex. -/
def triangleBoundaries (g : Graph) : List Graph :=
  (List.range 5).flatMap fun u =>
    (List.range 5).flatMap fun v =>
      ((List.range 5).filter fun w =>
        u < v && v < w && hasEdge g u v && hasEdge g u w && hasEdge g v w).map fun w =>
        edgeChain u v ^^^ edgeChain u w ^^^ edgeChain v w

/-- All sums of subsets of the given chains over the field with two elements. -/
def binarySpan : List Graph → List Graph
  | [] => [0]
  | t :: ts =>
    let sums := binarySpan ts
    sums ++ sums.map (· ^^^ t)

private theorem zero_mem_binarySpan (ts : List Graph) : (0 : Graph) ∈ binarySpan ts := by
  induction ts with
  | nil => simp [binarySpan]
  | cons t ts ih => exact List.mem_append_left _ ih

private theorem mem_binarySpan_cons (t x : Graph) (ts : List Graph) :
    x ∈ binarySpan (t :: ts) ↔
      x ∈ binarySpan ts ∨ x ^^^ t ∈ binarySpan ts := by
  have cancel (a : Graph) : a ^^^ t ^^^ t = a := by
    rw [BitVec.xor_assoc]
    simp
  simp only [binarySpan, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨a, ha, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa only [cancel] using ha)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨x ^^^ t, h, cancel x⟩

private theorem xor_mem_binarySpan (ts : List Graph) (x y : Graph)
    (hx : x ∈ binarySpan ts) (hy : y ∈ binarySpan ts) :
    x ^^^ y ∈ binarySpan ts := by
  induction ts generalizing x y with
  | nil =>
    simp [binarySpan] at hx hy
    simp [binarySpan, hx, hy]
  | cons t ts ih =>
    rw [mem_binarySpan_cons] at hx hy ⊢
    have leftMove : x ^^^ t ^^^ y = x ^^^ y ^^^ t := by
      rw [BitVec.xor_assoc, BitVec.xor_comm t y, ← BitVec.xor_assoc]
    have bothMove : (x ^^^ t) ^^^ (y ^^^ t) = x ^^^ y := by
      rw [← BitVec.xor_assoc (x ^^^ t), leftMove, BitVec.xor_assoc (x ^^^ y)]
      simp
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (ih x y hx hy)
    · exact Or.inr (by simpa only [BitVec.xor_assoc] using ih x (y ^^^ t) hx hy)
    · exact Or.inr (by simpa only [leftMove] using ih (x ^^^ t) y hx hy)
    · exact Or.inl (by simpa only [bothMove] using ih (x ^^^ t) (y ^^^ t) hx hy)

/-- A 1-boundary is a binary linear combination of triangle boundaries. -/
def IsBoundary (g c : Graph) : Prop := c ∈ binarySpan (triangleBoundaries g)

instance (g c : Graph) : Decidable (IsBoundary g c) :=
  inferInstanceAs (Decidable (_ ∈ _))

abbrev Cycle (g : Graph) := { c : Graph // IsCycle g c }

private def cycleSetoid (g : Graph) : Setoid (Cycle g) where
  r c d := IsBoundary g (c.val ^^^ d.val)
  iseqv := {
    refl := by
      intro c
      change c.val ^^^ c.val ∈ binarySpan (triangleBoundaries g)
      simpa using zero_mem_binarySpan (triangleBoundaries g)
    symm := by
      intro c d h
      show IsBoundary g (d.val ^^^ c.val)
      rwa [BitVec.xor_comm]
    trans := by
      intro a b c hab hbc
      have h := xor_mem_binarySpan _ _ _ hab hbc
      have e : (a.val ^^^ b.val) ^^^ (b.val ^^^ c.val) = a.val ^^^ c.val := by
        rw [← BitVec.xor_assoc, BitVec.xor_assoc a.val]
        simp
      show IsBoundary g (a.val ^^^ c.val)
      simpa only [IsBoundary, e] using h }

 /-- First simplicial homology of the clique complex over the two-element field,
viewed as cycles modulo triangle boundaries. -/
def FirstHomology (g : Graph) := Quotient (cycleSetoid g)

def zeroCycle (g : Graph) : Cycle g := ⟨0, by
  constructor
  · simp
  · decide +kernel⟩

def homologyClass (g : Graph) (c : Cycle g) : FirstHomology g :=
  Quotient.mk (cycleSetoid g) c

/-- Cycles are covered by the zero homology class and the class of `a`. -/
def Covers (g a : Graph) : Prop :=
  IsCycle g a ∧ ∀ c, IsCycle g c → IsBoundary g c ∨ IsBoundary g (c ^^^ a)

theorem quotient_covered (g a : Graph) (h : Covers g a) :
    ∀ x : FirstHomology g,
      x = homologyClass g (zeroCycle g) ∨ x = homologyClass g ⟨a, h.1⟩ := by
  intro x
  refine Quotient.inductionOn x ?_
  intro c
  rcases h.2 c.val c.property with h0 | ha
  · left
    apply Quotient.sound
    change IsBoundary g (c.val ^^^ 0)
    simpa using h0
  · exact Or.inr (Quotient.sound ha)

def checkCover (g : Graph) : Bool :=
  let boundaries := binarySpan (triangleBoundaries g)
  let zs := cycles g
  zs.any fun a => zs.all fun c => boundaries.contains c || boundaries.contains (c ^^^ a)

theorem cover_of_check (g : Graph) (h : checkCover g = true) : ∃ a, Covers g a := by
  simp only [checkCover, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, mem_cycles] at h
  exact h

/-- Does the cut contain every edge between its two parts? -/
def completeAcross (g : Graph) (p : BitVec 5) : Bool :=
  edgeTable.all fun (a,b) =>
    p.getLsbD a == p.getLsbD b || hasEdge g a b

def hasSpanningCompleteBipartite (g : Graph) : Prop :=
  ∃ p : BitVec 5, p ≠ 0 ∧ p ≠ 31 ∧ completeAcross g p = true

/-- The five-cycle in cyclic order 0, 1, 2, 3, 4. -/
def pentagon : Graph := 665

def boundAt (code : Nat) : Bool :=
  let g : Graph := BitVec.ofNat 10 code
  edgeCount g != 5 || checkCover g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedBound : ((List.range 1024).all boundAt) = true := by
  decide +kernel

private theorem graphOfCode (g : Graph) : BitVec.ofNat 10 g.toNat = g := by
  simp

theorem homology_spanned_by_one (g : Graph) (h : edgeCount g = 5) :
    ∃ a, Covers g a := by
  apply cover_of_check
  have hg := List.all_eq_true.mp checkedBound g.toNat (List.mem_range.mpr g.isLt)
  simpa [boundAt, graphOfCode, h] using hg

private theorem checkedCuts :
    ((List.range 30).all fun i => !completeAcross pentagon (BitVec.ofNat 5 (i+1))) = true := by
  decide +kernel

private theorem pentagon_no_spanning :
    ¬ hasSpanningCompleteBipartite pentagon := by
  rintro ⟨p, hp0, hp31, hp⟩
  have hlt := p.isLt
  have h0 : p.toNat ≠ 0 := by
    intro h
    apply hp0
    apply BitVec.eq_of_toNat_eq
    exact h
  have h31 : p.toNat ≠ 31 := by
    intro h
    apply hp31
    apply BitVec.eq_of_toNat_eq
    exact h
  have hi : p.toNat - 1 < 30 := by omega
  have he : p.toNat - 1 + 1 = p.toNat := by omega
  have hc := List.all_eq_true.mp checkedCuts (p.toNat - 1) (List.mem_range.mpr hi)
  simp [he, BitVec.ofNat_toNat, hp] at hc

/-- Among all five-edge graphs the first homology is spanned by one class.
The pentagon has a nonzero class and no spanning complete bipartite subgraph. -/
theorem conjecture_three_counterexample :
    ∃ g : Graph, edgeCount g = 5 ∧
      (∃ c, IsCycle g c ∧ ¬ IsBoundary g c) ∧
      (∀ h : Graph, edgeCount h = 5 → ∃ a, Covers h a) ∧
      ¬ hasSpanningCompleteBipartite g := by
  refine ⟨pentagon, ?_, ⟨pentagon, ?_, ?_⟩, homology_spanned_by_one, pentagon_no_spanning⟩
  all_goals decide +kernel

/-- A statement in the homology quotient itself. The witness has two distinct
classes and every competitor has at most two classes. -/
theorem extremal_flag_homology_counterexample :
    ∃ g : Graph, edgeCount g = 5 ∧ ¬ hasSpanningCompleteBipartite g ∧
      (∃ x y : FirstHomology g, x ≠ y) ∧
      (∀ h : Graph, edgeCount h = 5 →
        ∃ y : FirstHomology h, ∀ x : FirstHomology h,
          x = homologyClass h (zeroCycle h) ∨ x = y) := by
  obtain ⟨g, hg, ⟨c, hc, hn⟩, hmax, hspanning⟩ := conjecture_three_counterexample
  refine ⟨g, hg, hspanning, ⟨homologyClass g ⟨c, hc⟩, homologyClass g (zeroCycle g), ?_⟩, ?_⟩
  · intro h
    have hz : IsBoundary g (c ^^^ 0) :=
      @Quotient.exact _ (cycleSetoid g) ⟨c, hc⟩ (zeroCycle g) h
    exact hn (by simpa using hz)
  · intro h hh
    obtain ⟨a, ha⟩ := hmax h hh
    exact ⟨homologyClass h ⟨a, ha.1⟩, quotient_covered h a ha⟩

#print axioms extremal_flag_homology_counterexample

end BeersBotnan
