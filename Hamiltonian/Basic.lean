/-!
# Basic Finite Simple Graphs and Hamiltonian Cycles

Self-contained Lean 4 formalization of finite simple graphs on `Fin n`,
vertex degrees, edge addition, missing-edge measure, and Hamiltonian paths/cycles.
-/

namespace Hamiltonian

/-- A finite simple undirected graph on `n` vertices `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {u v : Fin n}, adj u v → adj v u
  loopless : ∀ (v : Fin n), ¬ adj v v
  decAdj : DecidableRel adj

attribute [instance] SimpleGraph.decAdj

namespace SimpleGraph

variable {n : Nat}

/-- Degree of vertex `v` in `G`. -/
def deg (G : SimpleGraph n) (v : Fin n) : Nat :=
  (List.finRange n).countP (fun u => decide (G.adj v u))

/-- Add an undirected edge `{u, v}` (for `u ≠ v`) to `G`. -/
def addEdge (G : SimpleGraph n) (u v : Fin n) (huv : u ≠ v) : SimpleGraph n where
  adj a b := G.adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  symm := by
    intro a b h
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (G.symm h)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  loopless := by
    intro a h
    rcases h with h | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact G.loopless a h
    · exact huv h2
    · exact huv h2.symm
  decAdj a b := inferInstance

/-- Ordered pairs of distinct non-adjacent vertices; serves as a well-founded descent measure. -/
def missingEdges (G : SimpleGraph n) : Nat :=
  ((List.finRange n).flatMap fun a =>
    (List.finRange n).map fun b => (a, b)).countP
    (fun p => decide (p.1 ≠ p.2 ∧ ¬ G.adj p.1 p.2))

/-- A Hamiltonian path: a duplicate-free list of all `n` vertices where consecutive vertices are adjacent. -/
structure IsHamPath (G : SimpleGraph n) (p : List (Fin n)) : Prop where
  nodup : p.Nodup
  length_eq : p.length = n
  adj_step : ∀ (i : Nat) (hi : i + 1 < p.length), G.adj p[i] p[i + 1]

/-- A Hamiltonian cycle: a Hamiltonian path whose last vertex is adjacent to its first vertex. -/
structure IsHamCycle (G : SimpleGraph n) (p : List (Fin n)) : Prop extends IsHamPath G p where
  adj_wrap : ∀ (h0 : 0 < p.length), G.adj p[p.length - 1] p[0]

/-- `G` is Hamiltonian if it admits a Hamiltonian cycle. -/
def IsHamiltonian (G : SimpleGraph n) : Prop :=
  ∃ p : List (Fin n), G.IsHamCycle p

theorem countP_mono {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons]
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases q a <;> omega
    · have hq := h a (List.mem_cons_self) hp
      simp [hq]
      omega

theorem countP_strict_mono {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (x₀ : α) (hx₀ : x₀ ∈ l) (hp₀ : p x₀ = false) (hq₀ : q x₀ = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil => cases hx₀
  | cons a t ih =>
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hx₀ with rfl | hmem
    · have ht := countP_mono t p q (fun x hx => h x (List.mem_cons_of_mem x₀ hx))
      simp [hp₀, hq₀]
      omega
    · have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx)) hmem
      cases hp : p a
      · cases q a <;> simp <;> omega
      · have hq := h a (List.mem_cons_self) hp
        simp [hq]
        omega

theorem deg_le_addEdge (G : SimpleGraph n) (u v : Fin n) (huv : u ≠ v) (w : Fin n) :
    G.deg w ≤ (G.addEdge u v huv).deg w := by
  apply countP_mono
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  exact Or.inl hx

theorem missingEdges_addEdge_lt (G : SimpleGraph n) (u v : Fin n) (huv : u ≠ v)
    (hnadj : ¬ G.adj u v) :
    (G.addEdge u v huv).missingEdges < G.missingEdges := by
  unfold missingEdges
  refine countP_strict_mono _ _ _ ?_ (u, v) ?_ ?_ ?_
  · intro x _ hx
    simp only [decide_eq_true_eq] at hx ⊢
    exact ⟨hx.1, fun h => hx.2 (Or.inl h)⟩
  · simp
  · simp [addEdge]
  · simp [huv, hnadj]

theorem missingEdges_eq_zero_imp (G : SimpleGraph n) (h0 : G.missingEdges = 0)
    {a b : Fin n} (hab : a ≠ b) : G.adj a b := by
  apply Decidable.byContradiction
  intro hnadj
  unfold missingEdges at h0
  have hmem : (a, b) ∈ ((List.finRange n).flatMap fun x =>
      (List.finRange n).map fun y => (x, y)) := by
    simp
  have hpos : 0 < ((List.finRange n).flatMap fun x =>
      (List.finRange n).map fun y => (x, y)).countP
      (fun p => decide (p.1 ≠ p.2 ∧ ¬ G.adj p.1 p.2)) := by
    rw [List.countP_pos_iff]
    exact ⟨(a, b), hmem, by simp [hab, hnadj]⟩
  omega

theorem isHamCycle_addEdge (G : SimpleGraph n) (u v : Fin n) (huv : u ≠ v)
    {p : List (Fin n)} (hp : G.IsHamCycle p) :
    (G.addEdge u v huv).IsHamCycle p where
  nodup := hp.nodup
  length_eq := hp.length_eq
  adj_step i hi := Or.inl (hp.adj_step i hi)
  adj_wrap h0 := Or.inl (hp.adj_wrap h0)

/-- Every complete graph on `n ≥ 3` vertices is Hamiltonian (`List.finRange n`). -/
theorem complete_isHamiltonian (G : SimpleGraph n) (hn : 3 ≤ n) (h0 : G.missingEdges = 0) :
    G.IsHamiltonian := by
  refine ⟨List.finRange n, ?_⟩
  refine
    { nodup := List.nodup_finRange n
      length_eq := List.length_finRange
      adj_step := ?_
      adj_wrap := ?_ }
  · intro i hi
    apply missingEdges_eq_zero_imp G h0
    simp only [List.getElem_finRange]
    intro heq
    have := congrArg Fin.val heq
    simp only [Fin.val_cast] at this
    omega
  · intro hpos
    apply missingEdges_eq_zero_imp G h0
    simp only [List.getElem_finRange]
    intro heq
    have := congrArg Fin.val heq
    simp only [Fin.val_cast, List.length_finRange] at this
    omega

end SimpleGraph
end Hamiltonian
