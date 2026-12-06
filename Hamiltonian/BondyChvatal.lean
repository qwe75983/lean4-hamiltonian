import Hamiltonian.CycleOps

/-!
# The Bondy–Chvátal Closure Step Lemma (1976)

If `G` is a simple graph on `n ≥ 3` vertices and `u ≠ v` satisfy `deg u + deg v ≥ n`,
then `G` is Hamiltonian if and only if `G + {u, v}` is Hamiltonian.
-/

namespace Hamiltonian

variable {n : Nat}

/-- Express `p.tail` as mapping `i ↦ p[i + 1]` over `List.finRange (p.length - 1)`. -/
theorem map_finRange_succ_eq_tail {α : Type} (p : List α) (hpos : 0 < p.length) :
    (List.finRange (p.length - 1)).map (fun i : Fin (p.length - 1) => p[i.val + 1]'(by omega)) =
      p.tail := by
  apply List.ext_getElem
  · simp [List.length_tail]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, List.getElem_tail]

/-- Express `p.dropLast` as mapping `i ↦ p[i]` over `List.finRange (p.length - 1)`. -/
theorem map_finRange_eq_dropLast {α : Type} (p : List α) (hpos : 0 < p.length) :
    (List.finRange (p.length - 1)).map (fun i : Fin (p.length - 1) => p[i.val]'(by omega)) =
      p.dropLast := by
  apply List.ext_getElem
  · simp [List.length_dropLast]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, List.getElem_dropLast]

/-- If `p` is a Hamiltonian path in `G` (with `n ≥ 3`) whose endpoints satisfy
    `deg p[0] + deg p[n - 1] ≥ n`, then `G` is Hamiltonian. -/
theorem hamPath_to_isHamiltonian {G : SimpleGraph n} {p : List (Fin n)}
    (hp : G.IsHamPath p) (hn : 3 ≤ n)
    (hdeg : n ≤ G.deg (p[0]'(by rw [hp.length_eq]; omega)) +
                G.deg (p[p.length - 1]'(by rw [hp.length_eq]; omega))) :
    G.IsHamiltonian := by
  have hlen : p.length = n := hp.length_eq
  have hpos : 0 < p.length := by omega
  let v0 : Fin n := p[0]'hpos
  let vend : Fin n := p[p.length - 1]'(by omega)
  let predA : Fin (p.length - 1) → Bool :=
    fun i => decide (G.adj v0 (p[i.val + 1]'(by omega)))
  let predB : Fin (p.length - 1) → Bool :=
    fun i => decide (G.adj (p[i.val]'(by omega)) vend)

  -- Count of `predA` equals `G.deg v0`
  have hcountA : (List.finRange (p.length - 1)).countP predA = G.deg v0 := by
    have hmap :
        (List.finRange (p.length - 1)).countP predA =
        (p.tail).countP (fun x => decide (G.adj v0 x)) := by
      rw [← map_finRange_succ_eq_tail p hpos, List.countP_map]
      rfl
    rw [hmap]
    have hcons : p = v0 :: p.tail := by
      cases p with
      | nil => simp at hpos
      | cons a t => rfl
    have hdeg_p : p.countP (fun x => decide (G.adj v0 x)) = G.deg v0 :=
      countP_eq_deg_of_nodup_length G hp.nodup hlen v0
    have hstep : p.countP (fun x => decide (G.adj v0 x)) =
        (v0 :: p.tail).countP (fun x => decide (G.adj v0 x)) := by
      rw [← hcons]
    rw [← hdeg_p, hstep]
    simp [G.loopless v0]

  -- Count of `predB` equals `G.deg vend`
  have hcountB : (List.finRange (p.length - 1)).countP predB = G.deg vend := by
    have hmap :
        (List.finRange (p.length - 1)).countP predB =
        (p.dropLast).countP (fun x => decide (G.adj vend x)) := by
      rw [← map_finRange_eq_dropLast p hpos, List.countP_map]
      congr 1
      funext i
      simp only [Function.comp_apply, predB]
      by_cases h : G.adj (p[i.val]'(by omega)) vend
      · simp [h, G.symm h]
      · have h' : ¬ G.adj vend (p[i.val]'(by omega)) := fun h2 => h (G.symm h2)
        simp [h, h']
    rw [hmap]
    have hsnoc : p = p.dropLast ++ [vend] := by
      apply List.ext_getElem
      · simp [List.length_dropLast]; omega
      · intro i hi1 hi2
        rw [List.getElem_append]
        by_cases hlt : i < p.dropLast.length
        · simp only [hlt, ↓reduceDIte, List.getElem_dropLast]
        · simp only [hlt, ↓reduceDIte, List.getElem_singleton, vend]
          rw [List.length_dropLast] at hlt
          congr 1
          omega
    have hdeg_p : p.countP (fun x => decide (G.adj vend x)) = G.deg vend :=
      countP_eq_deg_of_nodup_length G hp.nodup hlen vend
    have hstep : p.countP (fun x => decide (G.adj vend x)) =
        (p.dropLast ++ [vend]).countP (fun x => decide (G.adj vend x)) := by
      rw [← hsnoc]
    rw [← hdeg_p, hstep]
    simp [List.countP_append, G.loopless vend]

  -- Pigeonhole on `List.finRange (p.length - 1)` (length = n - 1 < n ≤ deg v0 + deg vend)
  have hdeg' : n ≤ G.deg v0 + G.deg vend := hdeg
  have hlt : (List.finRange (p.length - 1)).length <
      (List.finRange (p.length - 1)).countP predA +
      (List.finRange (p.length - 1)).countP predB := by
    rw [List.length_finRange, hcountA, hcountB]
    omega
  obtain ⟨k, _, hkA, hkB⟩ := pigeonhole_two_preds (List.finRange (p.length - 1)) predA predB hlt
  simp only [predA, predB, decide_eq_true_eq] at hkA hkB
  exact ⟨_, isHamCycle_flipSuffix hp k.val (by omega) hkA hkB⟩

/-- Helper: in a `Nodup` list `q`, equal elements imply equal indices. -/
theorem nodup_getElem_inj {α : Type} {q : List α} (hnd : q.Nodup)
    {i j : Nat} (hi : i < q.length) (hj : j < q.length) (heq : q[i] = q[j]) :
    i = j := by
  induction q generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    have ⟨ha_nt, hnd_t⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq ▸ List.getElem_mem (by simp at hj; omega)) ha_nt
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact absurd (heq.symm ▸ List.getElem_mem (by simp at hi; omega)) ha_nt
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        have := ih hnd_t (by simp at hi; omega) (by simp at hj; omega) heq
        omega

/-- If `q` is a Hamiltonian cycle in `G + {u, v}` whose wrap-around pair `(q[n-1], q[0])`
    is `(u, v)` or `(v, u)`, then `q` is already a Hamiltonian path in `G`! -/
theorem hamPath_of_addEdge_cycle_wrap {G : SimpleGraph n} {u v : Fin n} (huv : u ≠ v)
    {q : List (Fin n)} (hq : (G.addEdge u v huv).IsHamCycle q) (hn : 3 ≤ n)
    (hwrap : (q[q.length - 1]'(by rw [hq.length_eq]; omega) = u ∧
              q[0]'(by rw [hq.length_eq]; omega) = v) ∨
             (q[q.length - 1]'(by rw [hq.length_eq]; omega) = v ∧
              q[0]'(by rw [hq.length_eq]; omega) = u)) :
    G.IsHamPath q := by
  have hlen : q.length = n := hq.length_eq
  refine
    { nodup := hq.nodup
      length_eq := hq.length_eq
      adj_step := ?_ }
  intro i hi
  have hadj := hq.adj_step i hi
  rcases hadj with hG | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hG
  · exfalso
    rcases hwrap with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
    · have hi_last : i = q.length - 1 :=
        nodup_getElem_inj hq.nodup (by omega) (by omega) (h1.trans hw1.symm)
      omega
    · have hi1_last : i + 1 = q.length - 1 :=
        nodup_getElem_inj hq.nodup hi (by omega) (h2.trans hw1.symm)
      have hi_zero : i = 0 :=
        nodup_getElem_inj hq.nodup (by omega) (by omega) (h1.trans hw2.symm)
      omega
  · exfalso
    rcases hwrap with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
    · have hi_zero : i = 0 :=
        nodup_getElem_inj hq.nodup (by omega) (by omega) (h1.trans hw2.symm)
      have hi1_last : i + 1 = q.length - 1 :=
        nodup_getElem_inj hq.nodup hi (by omega) (h2.trans hw1.symm)
      omega
    · have hi_last : i = q.length - 1 :=
        nodup_getElem_inj hq.nodup (by omega) (by omega) (h1.trans hw1.symm)
      omega

/-- **Bondy–Chvátal Closure Step Lemma (1976)**:
    For any simple graph `G` on `n ≥ 3` vertices and distinct `u ≠ v` with `deg u + deg v ≥ n`,
    `G + {u, v}` is Hamiltonian if and only if `G` is Hamiltonian. -/
theorem bondy_chvatal_step (G : SimpleGraph n) (hn : 3 ≤ n)
    (u v : Fin n) (huv : u ≠ v) (hdeg : n ≤ G.deg u + G.deg v) :
    (G.addEdge u v huv).IsHamiltonian ↔ G.IsHamiltonian := by
  constructor
  · intro ⟨p, hp⟩
    have hlen : p.length = n := hp.length_eq
    -- Check if any step edge `(p[i], p[i+1])` is missing in `G`
    by_cases hstep : ∃ i : Fin (p.length - 1), ¬ G.adj (p[i.val]'(by omega)) (p[i.val + 1]'(by omega))
    · obtain ⟨i, hi_nadj⟩ := hstep
      have hadj := hp.adj_step i.val (by omega)
      have hpair : (p[i.val]'(by omega) = u ∧ p[i.val + 1]'(by omega) = v) ∨
                   (p[i.val]'(by omega) = v ∧ p[i.val + 1]'(by omega) = u) := by
        rcases hadj with hG | h1 | h2
        · exact absurd hG hi_nadj
        · exact Or.inl h1
        · exact Or.inr h2
      -- Rotate `p` by `k = i.val + 1` so `(p[i], p[i+1])` becomes the wrap-around edge `(q[n-1], q[0])`
      let q := rotList p (i.val + 1)
      have hq : (G.addEdge u v huv).IsHamCycle q := isHamCycle_rotList hp (i.val + 1) (by omega)
      have hq_len : q.length = p.length := rotList_length p (i.val + 1)
      have hq_0 : q[0]'(by omega) = p[i.val + 1]'(by omega) := by
        simp only [q]
        rw [rotList_getElem p (i.val + 1) (by omega) 0 (by rw [rotList_length]; omega)]
        simp only [Nat.zero_add]
        have hlt : i.val + 1 < p.length := by omega
        simp only [hlt, ↓reduceDIte]
      have hq_last : q[q.length - 1]'(by omega) = p[i.val]'(by omega) := by
        simp only [q]
        rw [rotList_getElem p (i.val + 1) (by omega)
              ((rotList p (i.val + 1)).length - 1) (by rw [rotList_length]; omega)]
        have hge : ¬ ((rotList p (i.val + 1)).length - 1 + (i.val + 1) < p.length) := by
          rw [rotList_length]; omega
        simp only [hge, ↓reduceDIte]
        congr 1
        rw [rotList_length]; omega
      have hwrap : (q[q.length - 1]'(by omega) = u ∧ q[0]'(by omega) = v) ∨
                   (q[q.length - 1]'(by omega) = v ∧ q[0]'(by omega) = u) := by
        rw [hq_last, hq_0]; exact hpair
      have hpath : G.IsHamPath q := hamPath_of_addEdge_cycle_wrap huv hq hn hwrap
      have hdeg_q : n ≤ G.deg (q[0]'(by omega)) + G.deg (q[q.length - 1]'(by omega)) := by
        rcases hwrap with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; omega
        · rw [h1, h2]; omega
      exact hamPath_to_isHamiltonian hpath hn hdeg_q
    · -- All interior steps are in `G`; check the wrap-around edge
      have hall_steps : ∀ (i : Nat) (hi : i + 1 < p.length), G.adj p[i] p[i + 1] := by
        intro i hi
        apply Decidable.byContradiction
        intro hnadj
        exact hstep ⟨⟨i, by omega⟩, hnadj⟩
      by_cases hwrap_G : G.adj (p[p.length - 1]'(by omega)) (p[0]'(by omega))
      · exact ⟨p, { nodup := hp.nodup, length_eq := hp.length_eq, adj_step := hall_steps,
                    adj_wrap := fun _ => hwrap_G }⟩
      · have hadj := hp.adj_wrap (by omega)
        have hwrap : (p[p.length - 1]'(by omega) = u ∧ p[0]'(by omega) = v) ∨
                     (p[p.length - 1]'(by omega) = v ∧ p[0]'(by omega) = u) := by
          rcases hadj with hG | h1 | h2
          · exact absurd hG hwrap_G
          · exact Or.inl h1
          · exact Or.inr h2
        have hpath : G.IsHamPath p :=
          { nodup := hp.nodup, length_eq := hp.length_eq, adj_step := hall_steps }
        have hdeg_p : n ≤ G.deg (p[0]'(by omega)) + G.deg (p[p.length - 1]'(by omega)) := by
          rcases hwrap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; omega
          · rw [h1, h2]; omega
        exact hamPath_to_isHamiltonian hpath hn hdeg_p
  · intro ⟨p, hp⟩
    exact ⟨p, G.isHamCycle_addEdge u v huv hp⟩

end Hamiltonian
