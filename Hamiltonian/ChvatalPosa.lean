import Hamiltonian.Closure

/-!
# Chvátal's Degree-Sequence Theorem (1972) and Pósa's Theorem (1962)

Derived cleanly from the Bondy–Chvátal closure machinery in `Hamiltonian.Closure`.
We state Chvátal's condition in its exact, order-free threshold form:
  for every `k` with `1 ≤ k` and `2 * k < n`,
    `|{v | deg v ≤ k}| < k  ∨  |{v | deg v < n - k}| < n - k`.
(Equivalently, for the 1-indexed sorted degree sequence `d₁ ≤ d₂ ≤ … ≤ dₙ`,
`d_k ≤ k → d_{n - k} ≥ n - k` for all `k` with `1 ≤ k` and `2 * k < n`.)

Both Pósa's exact original 1962 theorem (allowing `|{v | deg v ≤ k}| ≤ k` at the
odd midpoint `2 * k + 1 = n`) and the common strict variant follow immediately.
-/

namespace Hamiltonian

variable {n : Nat}

namespace SimpleGraph

/-- Number of vertices with degree `≤ k`. -/
def countDegLe (G : SimpleGraph n) (k : Nat) : Nat :=
  (List.finRange n).countP (fun v => decide (G.deg v ≤ k))

/-- Number of vertices with degree `< k`. -/
def countDegLt (G : SimpleGraph n) (k : Nat) : Nat :=
  (List.finRange n).countP (fun v => decide (G.deg v < k))

theorem countDegLe_anti_of_subgraph {G H : SimpleGraph n} (h : G.Subgraph H) (k : Nat) :
    H.countDegLe k ≤ G.countDegLe k := by
  apply countP_mono
  intro v _ hv
  simp only [decide_eq_true_eq] at hv ⊢
  have := deg_mono_of_subgraph h v
  omega

theorem countDegLt_anti_of_subgraph {G H : SimpleGraph n} (h : G.Subgraph H) (k : Nat) :
    H.countDegLt k ≤ G.countDegLt k := by
  apply countP_mono
  intro v _ hv
  simp only [decide_eq_true_eq] at hv ⊢
  have := deg_mono_of_subgraph h v
  omega

theorem countP_add_not {α : Type} (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp <;> omega

/-- Number of vertices not adjacent to `v` (including `v` itself) equals `n - deg v`. -/
theorem count_nonAdj_eq (G : SimpleGraph n) (v : Fin n) :
    (List.finRange n).countP (fun w => decide (¬ G.adj v w)) = n - G.deg v := by
  have hsum := countP_add_not (List.finRange n) (fun w => decide (G.adj v w))
  rw [List.length_finRange] at hsum
  have heq : (List.finRange n).countP (fun w => !decide (G.adj v w)) =
      (List.finRange n).countP (fun w => decide (¬ G.adj v w)) := by
    congr 1
    funext w
    by_cases h : G.adj v w <;> simp [h]
  rw [heq] at hsum
  unfold deg
  omega

theorem countP_eq_of_forall {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, h a List.mem_cons_self]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem countP_ge_two_of_mem {α : Type} [DecidableEq α] {l : List α}
    (p : α → Bool) {x y : α} (hxy : x ≠ y) (hx : x ∈ l) (hy : y ∈ l)
    (hpx : p x = true) (hpy : p y = true) :
    2 ≤ l.countP p := by
  have hperm1 : l.Perm (x :: l.erase x) := List.perm_cons_erase hx
  have hy' : y ∈ l.erase x := (List.mem_erase_of_ne hxy.symm).mpr hy
  have hperm2 : (l.erase x).Perm (y :: (l.erase x).erase y) := List.perm_cons_erase hy'
  have hperm : l.Perm (x :: y :: (l.erase x).erase y) := hperm1.trans (hperm2.cons x)
  rw [hperm.countP_eq p]
  simp [hpx, hpy]

/-- Number of vertices `w ≠ v` not adjacent to `v` equals `n - 1 - deg v`. -/
theorem count_nonAdj_ne_eq (G : SimpleGraph n) (v : Fin n) :
    (List.finRange n).countP (fun w => decide (w ≠ v ∧ ¬ G.adj v w)) = n - 1 - G.deg v := by
  let l := List.finRange n
  have hv : v ∈ l := List.mem_finRange v
  have hnd : l.Nodup := List.nodup_finRange n
  have hperm : l.Perm (v :: l.erase v) := List.perm_cons_erase hv
  have hv_ne : v ∉ l.erase v := by
    have hnd' : (v :: l.erase v).Nodup := hperm.nodup_iff.mp hnd
    exact (List.nodup_cons.mp hnd').1
  have h1 : l.countP (fun w => decide (¬ G.adj v w)) =
      (v :: l.erase v).countP (fun w => decide (¬ G.adj v w)) := hperm.countP_eq _
  have h2 : l.countP (fun w => decide (w ≠ v ∧ ¬ G.adj v w)) =
      (v :: l.erase v).countP (fun w => decide (w ≠ v ∧ ¬ G.adj v w)) := hperm.countP_eq _
  have htail : (l.erase v).countP (fun w => decide (¬ G.adj v w)) =
      (l.erase v).countP (fun w => decide (w ≠ v ∧ ¬ G.adj v w)) := by
    apply countP_eq_of_forall
    intro w hw
    have hwv : w ≠ v := fun heq => hv_ne (heq ▸ hw)
    by_cases hadj : G.adj v w <;> simp [hwv, hadj]
  have hhead1 : (v :: l.erase v).countP (fun w => decide (¬ G.adj v w)) =
      (l.erase v).countP (fun w => decide (¬ G.adj v w)) + 1 := by
    rw [List.countP_cons]
    have hloop : decide (¬ G.adj v v) = true := by simp [G.loopless v]
    simp [hloop]
  have hhead2 : (v :: l.erase v).countP (fun w => decide (w ≠ v ∧ ¬ G.adj v w)) =
      (l.erase v).countP (fun w => decide (w ≠ v ∧ ¬ G.adj v w)) := by
    rw [List.countP_cons]
    simp
  have htot : l.countP (fun w => decide (¬ G.adj v w)) = n - G.deg v := count_nonAdj_eq G v
  change l.countP (fun w => decide (w ≠ v ∧ ¬ G.adj v w)) = n - 1 - G.deg v
  omega

/-- Every non-empty list admits an element maximizing a `Nat`-valued score `f`. -/
theorem exists_max_in_list {α : Type} (l : List α) (hne : l ≠ []) (f : α → Nat) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      exact ⟨a, List.mem_cons_self, fun y hy => by
        rcases List.mem_cons.mp hy with rfl | h
        · exact Nat.le_refl _
        · cases h⟩
    | cons b s =>
      obtain ⟨m, hm_mem, hm_max⟩ := ih (by simp)
      by_cases hle : f a ≤ f m
      · refine ⟨m, List.mem_cons_of_mem a hm_mem, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hle
        · exact hm_max y hy'
      · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_refl _
        · have := hm_max y hy'
          omega

/-- If `C` has at least one missing edge, there exists a missing edge `(u, v)`
    maximizing `C.deg u + C.deg v`. -/
theorem exists_max_missing_edge (C : SimpleGraph n) (hpos : 0 < C.missingEdges) :
    ∃ u v : Fin n, u ≠ v ∧ ¬ C.adj u v ∧
      ∀ a b : Fin n, a ≠ b → ¬ C.adj a b → C.deg a + C.deg b ≤ C.deg u + C.deg v := by
  let allPairs := (List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a, b)
  let missing := allPairs.filter (fun p => decide (p.1 ≠ p.2 ∧ ¬ C.adj p.1 p.2))
  have hne : missing ≠ [] := by
    intro hemp
    unfold missingEdges at hpos
    rw [List.countP_eq_length_filter] at hpos
    change 0 < missing.length at hpos
    simp [hemp] at hpos
  obtain ⟨⟨u, v⟩, huv_mem, huv_max⟩ := exists_max_in_list missing hne (fun p => C.deg p.1 + C.deg p.2)
  have huv_cond := (List.mem_filter.mp huv_mem).2
  simp only [decide_eq_true_eq] at huv_cond
  refine ⟨u, v, huv_cond.1, huv_cond.2, ?_⟩
  intro a b hab hnadj
  have hab_mem : (a, b) ∈ missing := by
    rw [List.mem_filter]
    refine ⟨?_, by simp [hab, hnadj]⟩
    simp [allPairs]
  exact huv_max (a, b) hab_mem

/-- **Chvátal's Degree-Sequence Theorem (1972)**:
    If `G` is a simple graph on `n ≥ 3` vertices such that for every `k` with `1 ≤ k` and `2 * k < n`,
    either `|{v | deg v ≤ k}| < k` or `|{v | deg v < n - k}| < n - k`,
    then `G` is Hamiltonian. -/
theorem chvatal_theorem (G : SimpleGraph n) (hn : 3 ≤ n)
    (hchvatal : ∀ k : Nat, 1 ≤ k → 2 * k < n →
      G.countDegLe k < k ∨ G.countDegLt (n - k) < n - k) :
    G.IsHamiltonian := by
  obtain ⟨C, hreach, hclosed⟩ := closure_exists G
  have hsub : G.Subgraph C := hreach.subgraph
  -- It suffices to show the closure `C` is complete (`C.missingEdges = 0`).
  apply bondy_chvatal_theorem hn hreach
  apply Decidable.byContradiction
  intro hne0
  have hpos : 0 < C.missingEdges := by omega
  obtain ⟨u₀, v₀, huv₀, hnadj₀, hmax₀⟩ := exists_max_missing_edge C hpos
  -- WLOG assume `C.deg u ≤ C.deg v`.
  have hex_ord : ∃ u v : Fin n, u ≠ v ∧ ¬ C.adj u v ∧ C.deg u ≤ C.deg v ∧
      ∀ a b : Fin n, a ≠ b → ¬ C.adj a b → C.deg a + C.deg b ≤ C.deg u + C.deg v := by
    by_cases hle : C.deg u₀ ≤ C.deg v₀
    · exact ⟨u₀, v₀, huv₀, hnadj₀, hle, hmax₀⟩
    · refine ⟨v₀, u₀, huv₀.symm, fun h => hnadj₀ (C.symm h), by omega, ?_⟩
      intro a b hab hnadj
      have := hmax₀ a b hab hnadj
      omega
  obtain ⟨u, v, huv, hnadj, hle_uv, hmax⟩ := hex_ord
  -- Because `C` is closed and `¬ C.adj u v`, we must have `C.deg u + C.deg v < n`.
  have hsum_lt : C.deg u + C.deg v < n := by
    apply Decidable.byContradiction
    intro hge
    exact hnadj (hclosed u v huv (by omega))
  -- Split on whether `C.deg u = 0` or `1 ≤ C.deg u`.
  by_cases hdu0 : C.deg u = 0
  · -- Case `C.deg u = 0`: apply Chvátal's condition at `k = 1`.
    have h1_le : 1 ≤ C.countDegLe 1 := by
      unfold countDegLe
      have hpos1 : 0 < (List.finRange n).countP (fun w => decide (C.deg w ≤ 1)) := by
        rw [List.countP_pos_iff]
        exact ⟨u, List.mem_finRange u, by simp [hdu0]⟩
      omega
    -- Every vertex `w` has `C.deg w < n - 1` (since `u` has degree 0, no vertex is adjacent to `u`).
    have hall_lt : ∀ w : Fin n, C.deg w < n - 1 := by
      intro w
      by_cases hwu : w = u
      · subst hwu; omega
      · have hnw : ¬ C.adj u w := by
          intro hadj
          have hpos_u : 0 < C.deg u := by
            unfold deg
            rw [List.countP_pos_iff]
            exact ⟨w, List.mem_finRange w, by simp [hadj]⟩
          omega
        -- `w` is not adjacent to `u` and not adjacent to `w`, so at least 2 non-neighbors.
        have hnon : 2 ≤ (List.finRange n).countP (fun x => decide (¬ C.adj w x)) := by
          apply countP_ge_two_of_mem
            (fun x => decide (¬ C.adj w x)) hwu (List.mem_finRange w) (List.mem_finRange u)
          · simp [C.loopless w]
          · simp only [decide_eq_true_eq]
            exact fun h => hnw (C.symm h)
        have htot := count_nonAdj_eq C w
        omega
    have hlt_n1 : n - 1 ≤ C.countDegLt (n - 1) := by
      unfold countDegLt
      have hall : (List.finRange n).countP (fun w => decide (C.deg w < n - 1)) = n := by
        rw [List.countP_eq_length.mpr (fun w _ => by simp [hall_lt w]), List.length_finRange]
      omega
    have hG1 := countDegLe_anti_of_subgraph hsub 1
    have hG2 := countDegLt_anti_of_subgraph hsub (n - 1)
    rcases hchvatal 1 (by omega) (by omega) with hc1 | hc2 <;> omega
  · -- Main case `1 ≤ C.deg u`: set `k = C.deg u`, so `1 ≤ k` and `2 * k < n`.
    let k := C.deg u
    have hk1 : 1 ≤ k := by omega
    have hk2 : 2 * k < n := by omega
    -- Bound 1: `k ≤ C.countDegLe k` via all `w ≠ v` not adjacent to `v`.
    have hbound1 : k ≤ C.countDegLe k := by
      have hmono : (List.finRange n).countP (fun w => decide (w ≠ v ∧ ¬ C.adj v w)) ≤
          C.countDegLe k := by
        unfold countDegLe
        apply countP_mono
        intro w _ hw
        simp only [decide_eq_true_eq] at hw ⊢
        have hmw := hmax w v hw.1 (fun h => hw.2 (C.symm h))
        omega
      have hcnt := count_nonAdj_ne_eq C v
      omega
    -- Bound 2: `n - k ≤ C.countDegLt (n - k)` via all `w` not adjacent to `u` (including `u`).
    have hbound2 : n - k ≤ C.countDegLt (n - k) := by
      have hmono : (List.finRange n).countP (fun w => decide (¬ C.adj u w)) ≤
          C.countDegLt (n - k) := by
        unfold countDegLt
        apply countP_mono
        intro w _ hw
        simp only [decide_eq_true_eq] at hw ⊢
        by_cases hwu : w = u
        · subst hwu; omega
        · have hmw := hmax u w (fun h => hwu h.symm) hw
          omega
      have hcnt := count_nonAdj_eq C u
      omega
    have hG1 := countDegLe_anti_of_subgraph hsub k
    have hG2 := countDegLt_anti_of_subgraph hsub (n - k)
    rcases hchvatal k hk1 hk2 with hc1 | hc2 <;> omega

/-- **Pósa's Theorem (1962, exact original formulation)**:
    If `G` is a simple graph on `n ≥ 3` vertices such that:
    - for every `k` with `1 ≤ k` and `2 * k + 1 < n`, `|{v | deg v ≤ k}| < k`, and
    - when `n` is odd (`2 * k + 1 = n`), `|{v | deg v ≤ k}| ≤ k`,
    then `G` is Hamiltonian.
    (Note: at the odd midpoint `2 * k + 1 = n`, `n - k = k + 1`, so `countDegLt (n - k) = countDegLe k ≤ k < n - k`.) -/
theorem posa_1962_theorem (G : SimpleGraph n) (hn : 3 ≤ n)
    (hposa_strict : ∀ k : Nat, 1 ≤ k → 2 * k + 1 < n → G.countDegLe k < k)
    (hposa_odd : ∀ k : Nat, 1 ≤ k → 2 * k + 1 = n → G.countDegLe k ≤ k) :
    G.IsHamiltonian := by
  apply chvatal_theorem G hn
  intro k hk1 hk2
  by_cases hmid : 2 * k + 1 = n
  · right
    have hle := hposa_odd k hk1 hmid
    have heq : G.countDegLt (n - k) = G.countDegLe k := by
      unfold countDegLt countDegLe
      apply countP_eq_of_forall
      intro v _
      by_cases h : G.deg v ≤ k
      · have h' : G.deg v < n - k := by omega
        simp [h, h']
      · have h' : ¬ G.deg v < n - k := by omega
        simp [h, h']
    omega
  · left
    exact hposa_strict k hk1 (by omega)

/-- **Pósa's Theorem (common strict textbook form)**:
    If `G` is a simple graph on `n ≥ 3` vertices such that for every `k` with `1 ≤ k` and `2 * k < n`,
    strictly fewer than `k` vertices have degree `≤ k`, then `G` is Hamiltonian. -/
theorem posa_theorem (G : SimpleGraph n) (hn : 3 ≤ n)
    (hposa : ∀ k : Nat, 1 ≤ k → 2 * k < n → G.countDegLe k < k) :
    G.IsHamiltonian :=
  posa_1962_theorem G hn
    (fun k hk1 hk2 => hposa k hk1 (by omega))
    (fun k hk1 hmid => Nat.le_of_lt (hposa k hk1 (by omega)))

end SimpleGraph
end Hamiltonian
