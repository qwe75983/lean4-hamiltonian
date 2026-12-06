import Hamiltonian.BondyChvatal

/-!
# Bondy–Chvátal Full Closure & Uniqueness (1976)

We define the subgraph order `G ≤ H`, Bondy–Chvátal closedness `IsClosed`,
single closure steps `ClosureStep`, and multi-step closure reachability `ClosureReach`.

Main results:
- `closure_exists`: Every finite simple graph `G` reaches a closed supergraph `C`.
- `closureReach_isHamiltonian_iff`: For `n ≥ 3`, closure steps preserve Hamiltonicity.
- `closure_least_closed`: Every closed supergraph `K ≥ G` contains every graph reachable from `G`.
- `closure_unique`: **Unique Normal Form (Order Independence)** — any two closed graphs
  reached from `G` by arbitrary edge-addition orders are equal (`C₁ = C₂`).
- `bondy_chvatal_theorem`: If the closure of `G` (for `n ≥ 3`) is complete, `G` is Hamiltonian.
-/

namespace Hamiltonian

variable {n : Nat}

namespace SimpleGraph

/-- Extensionality for `SimpleGraph n`: two graphs with the same adjacency relation are equal. -/
theorem ext {G H : SimpleGraph n} (h : ∀ u v : Fin n, G.adj u v ↔ H.adj u v) : G = H := by
  cases G with
  | mk adjG symmG loopG decG =>
    cases H with
    | mk adjH symmH loopH decH =>
      have hadj : adjG = adjH := by
        funext u v
        exact propext (h u v)
      subst hadj
      have hdec : decG = decH := Subsingleton.elim decG decH
      subst hdec
      rfl

/-- Subgraph order: every edge of `G` is also an edge of `H`. -/
def Subgraph (G H : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, G.adj u v → H.adj u v

theorem Subgraph.refl (G : SimpleGraph n) : G.Subgraph G :=
  fun _ _ h => h

theorem Subgraph.trans {G H K : SimpleGraph n}
    (h1 : G.Subgraph H) (h2 : H.Subgraph K) : G.Subgraph K :=
  fun u v huv => h2 u v (h1 u v huv)

theorem Subgraph.antisymm {G H : SimpleGraph n}
    (h1 : G.Subgraph H) (h2 : H.Subgraph G) : G = H :=
  SimpleGraph.ext (fun u v => ⟨h1 u v, h2 u v⟩)

theorem deg_mono_of_subgraph {G H : SimpleGraph n} (h : G.Subgraph H) (v : Fin n) :
    G.deg v ≤ H.deg v := by
  apply countP_mono
  intro u _ hu
  simp only [decide_eq_true_eq] at hu ⊢
  exact h v u hu

theorem subgraph_addEdge (G : SimpleGraph n) (u v : Fin n) (huv : u ≠ v) :
    G.Subgraph (G.addEdge u v huv) :=
  fun _ _ h => Or.inl h

/-- A graph `G` is Bondy–Chvátal closed if no missing edge `{u, v}` satisfies `deg u + deg v ≥ n`. -/
def IsClosed (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, u ≠ v → n ≤ G.deg u + G.deg v → G.adj u v

/-- A single Bondy–Chvátal closure step: add one missing edge `{u, v}` with `deg u + deg v ≥ n`. -/
def ClosureStep (G H : SimpleGraph n) : Prop :=
  ∃ (u v : Fin n) (huv : u ≠ v),
    ¬ G.adj u v ∧ n ≤ G.deg u + G.deg v ∧ H = G.addEdge u v huv

/-- Reflexive-transitive closure of `ClosureStep`. -/
inductive ClosureReach : SimpleGraph n → SimpleGraph n → Prop where
  | refl (G : SimpleGraph n) : ClosureReach G G
  | step {G H K : SimpleGraph n} : ClosureStep G H → ClosureReach H K → ClosureReach G K

theorem ClosureReach.subgraph {G H : SimpleGraph n} (h : ClosureReach G H) :
    G.Subgraph H := by
  induction h with
  | refl G => exact Subgraph.refl G
  | step hstep _ ih =>
    obtain ⟨u, v, huv, _, _, rfl⟩ := hstep
    exact (subgraph_addEdge _ u v huv).trans ih

/-- Every sequence of Bondy–Chvátal closure steps preserves Hamiltonicity (for `n ≥ 3`). -/
theorem closureReach_isHamiltonian_iff {G H : SimpleGraph n} (hn : 3 ≤ n)
    (h : ClosureReach G H) : H.IsHamiltonian ↔ G.IsHamiltonian := by
  induction h with
  | refl _ => exact Iff.rfl
  | step hstep _ ih =>
    obtain ⟨u, v, huv, _, hdeg, rfl⟩ := hstep
    exact ih.trans (bondy_chvatal_step _ hn u v huv hdeg)

/-- Every finite simple graph `G` reaches a Bondy–Chvátal closed supergraph `C`. -/
theorem closure_exists (G : SimpleGraph n) :
    ∃ C : SimpleGraph n, ClosureReach G C ∧ C.IsClosed := by
  suffices h : ∀ (m : Nat) (H : SimpleGraph n), H.missingEdges = m →
      ∃ C : SimpleGraph n, ClosureReach H C ∧ C.IsClosed from
    h G.missingEdges G rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H hm
    by_cases hcl : H.IsClosed
    · exact ⟨H, ClosureReach.refl H, hcl⟩
    · -- Since `¬ H.IsClosed`, there exists a missing edge `{u, v}` with `deg u + deg v ≥ n`
      have hex : ∃ u v : Fin n, u ≠ v ∧ ¬ H.adj u v ∧ n ≤ H.deg u + H.deg v := by
        apply Classical.byContradiction
        intro hno
        apply hcl
        intro u v huv hdeg
        apply Decidable.byContradiction
        intro hnadj
        exact hno ⟨u, v, huv, hnadj, hdeg⟩
      obtain ⟨u, v, huv, hnadj, hdeg⟩ := hex
      let H' := H.addEdge u v huv
      have hlt : H'.missingEdges < m := by
        rw [← hm]
        exact H.missingEdges_addEdge_lt u v huv hnadj
      obtain ⟨C, hreach, hC_closed⟩ := ih H'.missingEdges hlt H' rfl
      exact ⟨C, ClosureReach.step ⟨u, v, huv, hnadj, hdeg, rfl⟩ hreach, hC_closed⟩

/-- **Least Closed Supergraph Property**:
    Every Bondy–Chvátal closed supergraph `K ≥ G` contains every graph `H` reachable from `G`. -/
theorem closure_least_closed {G H K : SimpleGraph n}
    (hreach : ClosureReach G H) (hsub : G.Subgraph K) (hK : K.IsClosed) :
    H.Subgraph K := by
  induction hreach with
  | refl _ => exact hsub
  | step hstep _ ih =>
    obtain ⟨u, v, huv, _, hdeg, rfl⟩ := hstep
    have hu := deg_mono_of_subgraph hsub u
    have hv := deg_mono_of_subgraph hsub v
    have hKuv : K.adj u v := hK u v huv (by omega)
    apply ih
    intro a b hab
    rcases hab with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hsub a b hG
    · exact hKuv
    · exact K.symm hKuv

/-- **Bondy–Chvátal Closure Uniqueness (Unique Normal Form / Order Independence)**:
    Any two closed graphs obtained from `G` by arbitrary edge-addition orders are equal. -/
theorem closure_unique {G C₁ C₂ : SimpleGraph n}
    (h1 : ClosureReach G C₁) (hc1 : C₁.IsClosed)
    (h2 : ClosureReach G C₂) (hc2 : C₂.IsClosed) :
    C₁ = C₂ := by
  have h12 : C₁.Subgraph C₂ := closure_least_closed h1 h2.subgraph hc2
  have h21 : C₂.Subgraph C₁ := closure_least_closed h2 h1.subgraph hc1
  exact Subgraph.antisymm h12 h21

/-- **Bondy–Chvátal Theorem (1976)**:
    If a graph `G` on `n ≥ 3` vertices has a complete closure `C` (`C.missingEdges = 0`),
    then `G` is Hamiltonian. -/
theorem bondy_chvatal_theorem {G C : SimpleGraph n} (hn : 3 ≤ n)
    (hreach : ClosureReach G C) (hcomp : C.missingEdges = 0) :
    G.IsHamiltonian :=
  (closureReach_isHamiltonian_iff hn hreach).mp (C.complete_isHamiltonian hn hcomp)

end SimpleGraph
end Hamiltonian
