import Hamiltonian.BondyChvatal

/-!
# Ore's Theorem (1960) and Dirac's Theorem (1952)

Derived cleanly from the Bondy–Chvátal Closure Step Lemma by strong induction
on the number of missing edges `G.missingEdges`.
-/

namespace Hamiltonian

variable {n : Nat}

/-- **Ore's Theorem (1960)**:
    If `G` is a simple graph on `n ≥ 3` vertices such that every pair of distinct
    non-adjacent vertices `u ≠ v` satisfies `deg u + deg v ≥ n`, then `G` is Hamiltonian. -/
theorem ore_theorem (G : SimpleGraph n) (hn : 3 ≤ n)
    (hore : ∀ u v : Fin n, u ≠ v → ¬ G.adj u v → n ≤ G.deg u + G.deg v) :
    G.IsHamiltonian := by
  -- Strong induction on `m = G.missingEdges`
  suffices h : ∀ (m : Nat) (H : SimpleGraph n), H.missingEdges = m →
      (∀ u v : Fin n, u ≠ v → ¬ H.adj u v → n ≤ H.deg u + H.deg v) →
      H.IsHamiltonian from
    h G.missingEdges G rfl hore
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro H hm Hore
    cases m with
    | zero =>
      exact H.complete_isHamiltonian hn hm
    | succ m' =>
      -- Since `H.missingEdges = m' + 1 > 0`, there exists a missing edge `(u, v)`
      have hpos : 0 < H.missingEdges := by omega
      unfold SimpleGraph.missingEdges at hpos
      rw [List.countP_pos_iff] at hpos
      obtain ⟨⟨u, v⟩, _, hcond⟩ := hpos
      simp only [decide_eq_true_eq] at hcond
      obtain ⟨huv, hnadj⟩ := hcond
      -- Add the missing edge `{u, v}`
      let H' := H.addEdge u v huv
      have hlt : H'.missingEdges < m' + 1 := by
        rw [← hm]
        exact H.missingEdges_addEdge_lt u v huv hnadj
      have H'ore : ∀ a b : Fin n, a ≠ b → ¬ H'.adj a b → n ≤ H'.deg a + H'.deg b := by
        intro a b hab hnadj'
        have hnadj_H : ¬ H.adj a b := fun h => hnadj' (Or.inl h)
        have h1 := Hore a b hab hnadj_H
        have ha : H.deg a ≤ H'.deg a := H.deg_le_addEdge u v huv a
        have hb : H.deg b ≤ H'.deg b := H.deg_le_addEdge u v huv b
        omega
      have hH'_ham : H'.IsHamiltonian := ih H'.missingEdges hlt H' rfl H'ore
      have hdeg_uv : n ≤ H.deg u + H.deg v := Hore u v huv hnadj
      exact (bondy_chvatal_step H hn u v huv hdeg_uv).mp hH'_ham

/-- **Dirac's Theorem (1952)**:
    If `G` is a simple graph on `n ≥ 3` vertices such that every vertex `v` has
    `2 * deg v ≥ n` (equivalently `(n + 1) / 2 ≤ deg v` in `Nat`), then `G` is Hamiltonian.
    (Note: `3 ≤ n` avoids small-order convention differences between `IsHamCycle` here and Mathlib.) -/
theorem dirac_theorem (G : SimpleGraph n) (hn : 3 ≤ n)
    (hdirac : ∀ v : Fin n, n ≤ 2 * G.deg v) :
    G.IsHamiltonian := by
  apply ore_theorem G hn
  intro u v _ _
  have hu := hdirac u
  have hv := hdirac v
  omega

end Hamiltonian
