import Hamiltonian.Basic

/-!
# Combinatorial Operations on Cycles and Paths

Core zero-dependency lemmas for Bondy-Chvátal / Ore / Dirac:
1. Two-predicate Pigeonhole Principle on lists.
2. Permutation equivalence between any `Nodup` list of length `n` on `Fin n` and `List.finRange n`.
3. Cyclic rotation & reversal of Hamiltonian cycles.
4. The 2-opt suffix-reversal construction turning a Hamiltonian path with a crossover pair
   into a Hamiltonian cycle.
-/

namespace Hamiltonian

variable {n : Nat}

/-- Two-predicate Pigeonhole Principle on a list:
    if `countP p + countP q > l.length`, some element satisfies both `p` and `q`. -/
theorem pigeonhole_two_preds {α : Type} (l : List α) (p q : α → Bool)
    (h : l.length < l.countP p + l.countP q) :
    ∃ x ∈ l, p x = true ∧ q x = true := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.length_cons, List.countP_cons] at h
    cases hp : p a <;> cases hq : q a
    · simp [hp, hq] at h
      have ⟨x, hx, hpx, hqx⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem a hx, hpx, hqx⟩
    · simp [hp, hq] at h
      have ⟨x, hx, hpx, hqx⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem a hx, hpx, hqx⟩
    · simp [hp, hq] at h
      have ⟨x, hx, hpx, hqx⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem a hx, hpx, hqx⟩
    · exact ⟨a, List.mem_cons_self, hp, hq⟩

/-- Every element of a `Nodup` list `l` on `Fin n` with `l.length = n` appears in `l`;
    hence `l` is a permutation of `List.finRange n`. -/
theorem nodup_sublist_perm_of_length {α : Type} [DecidableEq α]
    {l₁ l₂ : List α} (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) (hlen : l₁.length = l₂.length) :
    l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | cons a t ih =>
    have ha₂ : a ∈ l₂ := hsub a List.mem_cons_self
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd₁).2
    have ha_nt : a ∉ t := (List.nodup_cons.mp hnd₁).1
    have hperm₂ : (a :: l₂.erase a).Perm l₂ := (List.perm_cons_erase ha₂).symm
    have hnd_e : (l₂.erase a).Nodup := hnd₂.erase a
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => ha_nt (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen' : t.length = (l₂.erase a).length := by
      have he := List.length_erase_of_mem ha₂
      simp only [List.length_cons] at hlen
      omega
    have ht_perm : t.Perm (l₂.erase a) := ih hnd_t hnd_e hsub' hlen'
    exact (ht_perm.cons a).trans hperm₂

theorem perm_finRange_of_nodup_length {p : List (Fin n)}
    (hnd : p.Nodup) (hlen : p.length = n) :
    p.Perm (List.finRange n) :=
  nodup_sublist_perm_of_length hnd (List.nodup_finRange n)
    (fun x _ => List.mem_finRange x) (by simp [hlen])

theorem countP_eq_deg_of_nodup_length (G : SimpleGraph n) {p : List (Fin n)}
    (hnd : p.Nodup) (hlen : p.length = n) (v : Fin n) :
    p.countP (fun u => decide (G.adj v u)) = G.deg v := by
  exact (perm_finRange_of_nodup_length hnd hlen).countP_eq _

/-- Rotate a list left by `k` positions: `p.drop k ++ p.take k`. -/
def rotList {α : Type} (p : List α) (k : Nat) : List α :=
  p.drop k ++ p.take k

theorem rotList_perm {α : Type} (p : List α) (k : Nat) :
    (rotList p k).Perm p := by
  unfold rotList
  have h1 : (p.drop k ++ p.take k).Perm (p.take k ++ p.drop k) := List.perm_append_comm
  rw [List.take_append_drop] at h1
  exact h1

theorem rotList_length {α : Type} (p : List α) (k : Nat) :
    (rotList p k).length = p.length :=
  (rotList_perm p k).length_eq

theorem rotList_getElem {α : Type} (p : List α) (k : Nat) (hk : k ≤ p.length)
    (i : Nat) (hi : i < (rotList p k).length) :
    (rotList p k)[i] =
      if h : i + k < p.length then
        p[i + k]
      else
        p[i + k - p.length]'(by rw [rotList_length] at hi; omega) := by
  simp only [rotList] at hi ⊢
  rw [List.getElem_append]
  have hdrop : (p.drop k).length = p.length - k := List.length_drop
  by_cases hlt : i < (p.drop k).length
  · have h1 : i + k < p.length := by omega
    simp only [hlt, ↓reduceDIte, h1, List.getElem_drop]
    congr 1
    omega
  · have h1 : ¬ (i + k < p.length) := by omega
    simp only [hlt, ↓reduceDIte, h1, List.getElem_take]
    congr 1
    omega

/-- Rotating a Hamiltonian cycle produces a Hamiltonian cycle. -/
theorem isHamCycle_rotList {G : SimpleGraph n} {p : List (Fin n)}
    (hp : G.IsHamCycle p) (k : Nat) (hk : k < p.length) :
    G.IsHamCycle (rotList p k) := by
  have hperm := rotList_perm p k
  have hlen : (rotList p k).length = p.length := hperm.length_eq
  refine
    { nodup := hperm.nodup_iff.mpr hp.nodup
      length_eq := by rw [hlen, hp.length_eq]
      adj_step := ?_
      adj_wrap := ?_ }
  · intro i hi
    rw [rotList_getElem p k (by omega) i (by omega)]
    rw [rotList_getElem p k (by omega) (i + 1) hi]
    by_cases h1 : i + k < p.length
    · by_cases h2 : i + 1 + k < p.length
      · simp only [h1, h2, ↓reduceDIte]
        have hstep := hp.adj_step (i + k) (by omega)
        have heq : i + k + 1 = i + 1 + k := by omega
        simpa [heq] using hstep
      · simp only [h1, h2, ↓reduceDIte]
        have hlast : i + k = p.length - 1 := by omega
        have hzero : i + 1 + k - p.length = 0 := by omega
        simpa [hlast, hzero] using hp.adj_wrap (by omega)
    · have h2 : ¬ (i + 1 + k < p.length) := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hstep := hp.adj_step (i + k - p.length) (by omega)
      have heq : i + k - p.length + 1 = i + 1 + k - p.length := by omega
      simpa [heq] using hstep
  · intro hpos
    rw [rotList_getElem p k (by omega) ((rotList p k).length - 1) (by omega)]
    rw [rotList_getElem p k (by omega) 0 hpos]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.add_zero, hlen]
      have h1 : p.length - 1 < p.length := by omega
      have h2 : 0 < p.length := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact hp.adj_wrap h2
    · simp only [Nat.zero_add]
      have h1 : ¬ ((rotList p k).length - 1 + k < p.length) := by omega
      simp only [h1, hk, ↓reduceDIte]
      have hidx : (rotList p k).length - 1 + k - p.length = k - 1 := by omega
      have hstep := hp.adj_step (k - 1) (by omega)
      have heq : k - 1 + 1 = k := by omega
      simpa [hidx, heq] using hstep

/-- Reversing a Hamiltonian cycle produces a Hamiltonian cycle (by symmetry of `G`). -/
theorem isHamCycle_reverse {G : SimpleGraph n} {p : List (Fin n)}
    (hp : G.IsHamCycle p) :
    G.IsHamCycle p.reverse := by
  have hperm := List.reverse_perm p
  refine
    { nodup := hperm.nodup_iff.mpr hp.nodup
      length_eq := by rw [List.length_reverse, hp.length_eq]
      adj_step := ?_
      adj_wrap := ?_ }
  · intro i hi
    simp only [List.length_reverse] at hi
    simp only [List.getElem_reverse]
    have hstep := hp.adj_step (p.length - 1 - (i + 1)) (by omega)
    have heq : p.length - 1 - (i + 1) + 1 = p.length - 1 - i := by omega
    exact G.symm (by simpa [heq] using hstep)
  · intro hpos
    simp only [List.length_reverse] at hpos ⊢
    simp only [List.getElem_reverse]
    have h0 : p.length - 1 - (p.length - 1) = 0 := by omega
    have h1 : p.length - 1 - 0 = p.length - 1 := by omega
    exact G.symm (by simpa [h0, h1] using hp.adj_wrap hpos)

/-- The Bondy-Chvátal 2-opt suffix reversal:
    Given a Hamiltonian path `p` in `G` (with `n ≥ 3`) and a crossover index `k < n - 1`
    such that `G.adj p[0] p[k + 1]` and `G.adj p[k] p[n - 1]`,
    reversing the suffix after `k` yields a Hamiltonian cycle in `G`. -/
theorem isHamCycle_flipSuffix {G : SimpleGraph n} {p : List (Fin n)}
    (hp : G.IsHamPath p) (k : Nat) (hk : k + 1 < p.length)
    (hStart : G.adj (p[0]'(by omega)) (p[k + 1]'hk))
    (hEnd : G.adj (p[k]'(by omega)) (p[p.length - 1]'(by omega))) :
    G.IsHamCycle (p.take (k + 1) ++ (p.drop (k + 1)).reverse) := by
  have hperm : (p.take (k + 1) ++ (p.drop (k + 1)).reverse).Perm p := by
    have h1 : (p.take (k + 1) ++ (p.drop (k + 1)).reverse).Perm
        (p.take (k + 1) ++ p.drop (k + 1)) :=
      List.Perm.append_left _ (List.reverse_perm _)
    rw [List.take_append_drop] at h1
    exact h1
  have hlen : (p.take (k + 1) ++ (p.drop (k + 1)).reverse).length = p.length := hperm.length_eq
  have htake_len : (p.take (k + 1)).length = k + 1 := by
    rw [List.length_take]; omega
  have hdrop_len : (p.drop (k + 1)).length = p.length - (k + 1) := List.length_drop
  have hget : ∀ (i : Nat) (hi : i < (p.take (k + 1) ++ (p.drop (k + 1)).reverse).length),
      (p.take (k + 1) ++ (p.drop (k + 1)).reverse)[i] =
        if h : i < k + 1 then
          p[i]'(by omega)
        else
          p[p.length + k - i]'(by omega) := by
    intro i hi
    rw [List.getElem_append]
    simp only [htake_len]
    by_cases hlt : i < k + 1
    · simp [hlt]
    · simp only [hlt, ↓reduceDIte, List.getElem_reverse, List.getElem_drop, hdrop_len]
      congr 1
      omega
  refine
    { nodup := hperm.nodup_iff.mpr hp.nodup
      length_eq := by rw [hlen, hp.length_eq]
      adj_step := ?_
      adj_wrap := ?_ }
  · intro i hi
    rw [hget i (by omega), hget (i + 1) hi]
    by_cases h1 : i + 1 < k + 1
    · have h0 : i < k + 1 := by omega
      simp only [h0, h1, ↓reduceDIte]
      exact hp.adj_step i (by omega)
    · by_cases h0 : i < k + 1
      · simp only [h0, h1, ↓reduceDIte]
        have hik : i = k := by omega
        have hend_idx : p.length + k - (i + 1) = p.length - 1 := by omega
        have h1eq : p[i]'(by omega) = p[k]'(by omega) := by congr 1
        have h2eq : p[p.length + k - (i + 1)]'(by omega) = p[p.length - 1]'(by omega) := by
          congr 1
        rw [h1eq, h2eq]
        exact hEnd
      · simp only [h0, h1, ↓reduceDIte]
        have hstep := hp.adj_step (p.length + k - (i + 1)) (by omega)
        have heq : p.length + k - (i + 1) + 1 = p.length + k - i := by omega
        exact G.symm (by simpa [heq] using hstep)
  · intro hpos
    rw [hget ((p.take (k + 1) ++ (p.drop (k + 1)).reverse).length - 1) (by omega), hget 0 hpos]
    have hlast_ge : ¬ ((p.take (k + 1) ++ (p.drop (k + 1)).reverse).length - 1 < k + 1) := by omega
    have hzero_lt : 0 < k + 1 := by omega
    simp only [hlast_ge, hzero_lt, ↓reduceDIte]
    have hidx : p.length + k - ((p.take (k + 1) ++ (p.drop (k + 1)).reverse).length - 1) = k + 1 := by
      omega
    have heq : p[p.length + k - ((p.take (k + 1) ++ (p.drop (k + 1)).reverse).length - 1)]'(by omega) =
        p[k + 1]'hk := by congr 1
    rw [heq]
    exact G.symm hStart

end Hamiltonian
