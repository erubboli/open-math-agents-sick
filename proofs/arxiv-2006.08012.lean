import OMAStatements.S_arxiv_2006_08012

-- Problem: Wasserstein barycenters can be computed in polynomial time in fixed dimension
-- Upstream: formal-conjectures statements/arxiv-2006.08012.lean:0 (declaration OMA.S_arxiv_2006_08012.main)
-- Credit: @erubboli (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

import Mathlib

open OMA.S_arxiv_2006_08012

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08012.main := by
  intro n k μ P hP
  obtain ⟨hP0, hPmarg⟩ : P ∈ transportPolytope μ := hP.1
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h1 : (Finset.univ.filter (fun j : Fin k → Fin 0 => P j ≠ 0)).card ≤ 0 ^ k := by
      have h2 := Finset.card_le_univ (Finset.univ.filter (fun j : Fin k → Fin 0 => P j ≠ 0))
      simp only [Fintype.card_fun, Fintype.card_fin] at h2
      exact h2
    rcases k with _ | k'
    · omega
    · have h0 : (0:ℕ) ^ (k' + 1) = 0 := by simp
      omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra hlt
  push_neg at hlt
  rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel, Nat.mul_comm m k] at hlt
  set S : Finset (Fin k → Fin (m + 1)) :=
    Finset.univ.filter (fun j : Fin k → Fin (m + 1) => P j ≠ 0) with hSdef
  let T : ({x // x ∈ S} → ℝ) →ₗ[ℝ] ((Fin k × Fin m → ℝ) × ℝ) :=
    { toFun := fun v =>
        ((fun p : Fin k × Fin m =>
              ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j p.1 = Fin.castSucc p.2),
              (if hj : j ∈ S then v ⟨j, hj⟩ else 0) : (Fin k × Fin m → ℝ)),
          (∑ j : Fin k → Fin (m + 1), (if hj : j ∈ S then v ⟨j, hj⟩ else 0) : ℝ)),
      map_add' := by
        intro v₁ v₂
        refine Prod.ext ?_ ?_
        · funext p
          show (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j p.1 = Fin.castSucc p.2),
              (if hj : j ∈ S then (v₁ + v₂) ⟨j, hj⟩ else 0))
            = (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j p.1 = Fin.castSucc p.2),
                (if hj : j ∈ S then v₁ ⟨j, hj⟩ else 0))
            + (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j p.1 = Fin.castSucc p.2),
                (if hj : j ∈ S then v₂ ⟨j, hj⟩ else 0))
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by
            by_cases hj : j ∈ S <;> simp [hj]
        · show (∑ j : Fin k → Fin (m + 1), (if hj : j ∈ S then (v₁ + v₂) ⟨j, hj⟩ else 0))
            = (∑ j : Fin k → Fin (m + 1), (if hj : j ∈ S then v₁ ⟨j, hj⟩ else 0))
            + (∑ j : Fin k → Fin (m + 1), (if hj : j ∈ S then v₂ ⟨j, hj⟩ else 0))
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by
            by_cases hj : j ∈ S <;> simp [hj]
      map_smul' := by
        intro c v
        refine Prod.ext ?_ ?_
        · funext p
          show (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j p.1 = Fin.castSucc p.2),
              (if hj : j ∈ S then (c • v) ⟨j, hj⟩ else 0))
            = c * (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j p.1 = Fin.castSucc p.2),
                (if hj : j ∈ S then v ⟨j, hj⟩ else 0))
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            by_cases hj : j ∈ S <;> simp [hj]
        · show (∑ j : Fin k → Fin (m + 1), (if hj : j ∈ S then (c • v) ⟨j, hj⟩ else 0))
            = c * (∑ j : Fin k → Fin (m + 1), (if hj : j ∈ S then v ⟨j, hj⟩ else 0))
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            by_cases hj : j ∈ S <;> simp [hj] }
  have hdim : Module.finrank ℝ ((Fin k × Fin m → ℝ) × ℝ)
      < Module.finrank ℝ ({x // x ∈ S} → ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Module.finrank_self, Fintype.card_coe]
    omega
  obtain ⟨v, hvT, hv0⟩ : ∃ v : ({x // x ∈ S} → ℝ), T v = 0 ∧ v ≠ 0 := by
    have hne := LinearMap.ker_ne_bot_of_finrank_lt (f := T) hdim
    by_contra hall
    push_neg at hall
    exact hne (LinearMap.ker_eq_bot.2 (fun a b hab =>
      sub_eq_zero.1 (hall (a - b) (by rw [map_sub, hab, sub_self]))))
  have hpair : ((fun p : Fin k × Fin m =>
            ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j p.1 = Fin.castSucc p.2),
            (if hj : j ∈ S then v ⟨j, hj⟩ else 0) : (Fin k × Fin m → ℝ)),
          (∑ j : Fin k → Fin (m + 1), (if hj : j ∈ S then v ⟨j, hj⟩ else 0) : ℝ)) = 0 := by
    simpa [T] using hvT
  have hT1 : ∀ (i : Fin k) (l : Fin m),
      (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j i = Fin.castSucc l),
        (if hj : j ∈ S then v ⟨j, hj⟩ else 0)) = 0 :=
    fun i l => congrFun (congrArg Prod.fst hpair) (i, l)
  have hT2 : (∑ j : Fin k → Fin (m + 1), (if hj : j ∈ S then v ⟨j, hj⟩ else 0)) = 0 :=
    congrArg Prod.snd hpair
  -- partition of tuples by their i-th coordinate
  have hpart : ∀ i : Fin k,
      (∑ l' : Fin (m + 1), (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j i = l'),
          (if hj : j ∈ S then v ⟨j, hj⟩ else 0)))
        = ∑ j : Fin k → Fin (m + 1), (if hj : j ∈ S then v ⟨j, hj⟩ else 0) := by
    intro i
    calc ∑ l' : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j i = l'),
          (if hj : j ∈ S then v ⟨j, hj⟩ else 0)
        = ∑ l' : Fin (m + 1), ∑ j ∈ Finset.univ, (if j i = l' then (if hj : j ∈ S then v ⟨j, hj⟩ else 0) else 0) :=
          Finset.sum_congr rfl fun l' _ => Finset.sum_filter _ _
      _ = ∑ j : Fin k → Fin (m + 1), ∑ l' : Fin (m + 1), (if j i = l' then (if hj : j ∈ S then v ⟨j, hj⟩ else 0) else 0) :=
          Finset.sum_comm
      _ = ∑ j : Fin k → Fin (m + 1), (if hj : j ∈ S then v ⟨j, hj⟩ else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single (j i)]
          · simp
          · intro b _ hb
            simp [Ne.symm hb]
          · simp
  have hpiecesLast : ∀ i : Fin k,
      (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j i = Fin.last m),
        (if hj : j ∈ S then v ⟨j, hj⟩ else 0)) = 0 := by
    intro i
    have hsum := hpart i
    rw [hT2] at hsum
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [hT1, Finset.sum_const_zero, zero_add] at hsum
    exact hsum
  have hG : ∀ (i : Fin k) (l : Fin (m + 1)),
      (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j i = l),
        (if hj : j ∈ S then v ⟨j, hj⟩ else 0)) = 0 := by
    intro i l
    rcases Nat.lt_or_ge l.val m with hval | hval
    · have hl : l = Fin.castSucc ⟨l.val, hval⟩ := Fin.ext rfl
      rw [hl]
      exact hT1 i ⟨l.val, hval⟩
    · have hlm : l.val = m := by have := l.isLt; omega
      have hl : l = Fin.last m := Fin.ext (by rw [hlm, Fin.val_last])
      rw [hl]
      exact hpiecesLast i
  -- ε small enough that P ± ε·probe stays in the polytope
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : {x // x ∈ S}, v x₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hv0 (funext fun x₀ => hall x₀)
  have hne : S.Nonempty := ⟨x₀, x₀.property⟩
  obtain ⟨j₀, hj₀S, hmin⟩ := Finset.exists_min_image S
    (fun j => P j / (|if hj : j ∈ S then v ⟨j, hj⟩ else 0| + 1)) hne
  have hεpos : 0 < P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1) :=
    div_pos (lt_of_le_of_ne (hP0 j₀) (by
      intro hcon
      rw [hSdef] at hj₀S
      simp [hcon] at hj₀S)) (by positivity)
  have hεle : ∀ j ∈ S,
      (P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * (|if hj : j ∈ S then v ⟨j, hj⟩ else 0| + 1) ≤ P j := by
    intro j hj
    have h1 := hmin j hj
    rw [le_div_iff₀ (show (0:ℝ) < |if hj : j ∈ S then v ⟨j, hj⟩ else 0| + 1 by positivity)] at h1
    exact h1
  have hwpm : ∀ j : Fin k → Fin (m + 1),
      (P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * (if hj : j ∈ S then v ⟨j, hj⟩ else 0) ≤ P j ∧
      -((P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * (if hj : j ∈ S then v ⟨j, hj⟩ else 0)) ≤ P j := by
    intro j
    by_cases hj : j ∈ S
    · have hmemle := hεle j hj
      have hεp := hεpos
      have hnegle : -(if hj : j ∈ S then v ⟨j, hj⟩ else 0) ≤
          |if hj : j ∈ S then v ⟨j, hj⟩ else 0| := by
        rw [← abs_neg]
        exact le_abs_self _
      constructor
      · calc (P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * (if hj : j ∈ S then v ⟨j, hj⟩ else 0)
          ≤ (P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * |if hj : j ∈ S then v ⟨j, hj⟩ else 0| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hεp)
        _ ≤ (P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * (|if hj : j ∈ S then v ⟨j, hj⟩ else 0| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hεp)
        _ ≤ P j := hmemle
      · have hstep : -((P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * (if hj : j ∈ S then v ⟨j, hj⟩ else 0)) = (P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * (-(if hj : j ∈ S then v ⟨j, hj⟩ else 0)) := by ring
        calc -((P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * (if hj : j ∈ S then v ⟨j, hj⟩ else 0))
          ≤ (P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * |if hj : j ∈ S then v ⟨j, hj⟩ else 0| := by rw [hstep]; exact mul_le_mul_of_nonneg_left hnegle (le_of_lt hεp)
        _ ≤ (P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * (|if hj : j ∈ S then v ⟨j, hj⟩ else 0| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hεp)
        _ ≤ P j := hmemle
    · have hPj : P j = 0 := by
        by_contra hPjne
        exact hj (by rw [hSdef]; simp [hPjne])
      constructor <;> simp [dif_neg hj, hPj]
  -- marginals are additive etc.
  have hmwadd : ∀ (f g : (Fin k → Fin (m + 1)) → ℝ) (i : Fin k) (l : Fin (m + 1)),
      marginal (fun j => f j + g j) i l = marginal f i l + marginal g i l := by
    intro f g i l
    show (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j i = l), (f j + g j))
        = (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j i = l), f j)
        + (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j i = l), g j)
    rw [Finset.sum_add_distrib]
  have hmwsmul : ∀ (c : ℝ) (f : (Fin k → Fin (m + 1)) → ℝ) (i : Fin k) (l : Fin (m + 1)),
      marginal (fun j => c * f j) i l = c * marginal f i l := by
    intro c f i l
    show (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j i = l), (c * f j))
        = c * (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j i = l), f j)
    rw [← Finset.mul_sum]
  have hmwsub : ∀ (f g : (Fin k → Fin (m + 1)) → ℝ) (i : Fin k) (l : Fin (m + 1)),
      marginal (fun j => f j - g j) i l = marginal f i l - marginal g i l := by
    intro f g i l
    show (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j i = l), (f j - g j))
        = (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j i = l), f j)
        - (∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin (m + 1) => j i = l), g j)
    rw [Finset.sum_sub_distrib]
  have hGz : ∀ (i : Fin k) (l : Fin (m + 1)),
      marginal (fun j => (if hj : j ∈ S then v ⟨j, hj⟩ else 0)) i l = 0 := by
    intro i l
    exact hG i l
  have hmem1 : (fun j => P j +
      (P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * (if hj : j ∈ S then v ⟨j, hj⟩ else 0))
      ∈ transportPolytope μ := by
    refine ⟨fun j => ?_, fun i l => ?_⟩
    · obtain ⟨h1, h2⟩ := hwpm j
      linarith
    · rw [hmwadd, hmwsmul, show marginal (fun j => (if hj : j ∈ S then v ⟨j, hj⟩ else 0)) i l = 0 from hGz i l,
        mul_zero, add_zero]
      exact hPmarg i l
  have hmem2 : (fun j => P j -
      (P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * (if hj : j ∈ S then v ⟨j, hj⟩ else 0))
      ∈ transportPolytope μ := by
    refine ⟨fun j => ?_, fun i l => ?_⟩
    · obtain ⟨h1, h2⟩ := hwpm j
      linarith
    · rw [hmwsub, hmwsmul, show marginal (fun j => (if hj : j ∈ S then v ⟨j, hj⟩ else 0)) i l = 0 from hGz i l,
        mul_zero, sub_zero, hPmarg i l]
  rw [mem_extremePoints] at hP
  have hseg : P ∈ openSegment ℝ
      (fun j => P j +
        (P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * (if hj : j ∈ S then v ⟨j, hj⟩ else 0))
      (fun j => P j -
        (P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * (if hj : j ∈ S then v ⟨j, hj⟩ else 0)) :=
    ⟨(1/2 : ℝ), (1/2 : ℝ), by norm_num, by norm_num, by norm_num, by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      ring⟩
  have hX : (fun j => P j +
      (P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * (if hj : j ∈ S then v ⟨j, hj⟩ else 0)) = P :=
    (hP.2 _ hmem1 _ hmem2 hseg).1
  have hz : ∀ j : Fin k → Fin (m + 1),
      (P j₀ / (|if hj : j₀ ∈ S then v ⟨j₀, hj⟩ else 0| + 1)) * (if hj : j ∈ S then v ⟨j, hj⟩ else 0) = 0 := by
    intro j
    have h1 := congrFun hX j
    linarith
  have h2 := hz x₀.val
  rw [mul_eq_zero, or_iff_right hεpos.ne'] at h2
  rw [dif_pos x₀.property] at h2
  exact hx₀ h2

