/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import JSP000954.ExpSums

@[expose] public section

/-!
# Tail Bound for `∑_{D < d < N} #{1 ≤ n < N : d ∣ n ∧ d ∣ ⌊n^α⌋}` (Lemma 2)

Proves that for every non-integer `α > 0` and every `ε > 0`, there exists `D₀` such that for all
`D ≥ D₀`, eventually as `N → ∞`:
`(∑ d ∈ Ioo D N, countDiv α d N : ℝ) / N < ε`.

- For `0 < α < 1`: elementary exact interval counting gives `countDiv α d N ≤ N^α / d + C N / d^2`.
- For `α > 1, α ∉ ℤ`: 3-range split (`D < d ≤ N^{ε₁}`, `N^{ε₁} < d ≤ N^{3/4}`, `N^{3/4} < d < N`)
  using the Fejér kernel upper bound and `rpow_exp_sum_bound` via a single `peel_rpow_sum` lemma.
-/

namespace JSP000954

open Finset Filter Set
open scoped Topology BigOperators

/-- Count of `1 ≤ n < N` divisible by `d` such that `d ∣ ⌊n^α⌋₊`. -/
noncomputable def countDiv (α : ℝ) (d N : ℕ) : ℕ :=
  ((Finset.Ico 1 N).filter (fun n => d ∣ n ∧ d ∣ ⌊(n : ℝ) ^ α⌋₊)).card

/-- Exact equivalence `d ∣ ⌊(dm)^α⌋₊ ↔ fract(d^{α-1} m^α) < 1 / d`. -/
lemma dvd_floor_rpow_iff_fract {α : ℝ} (_hα : 0 < α) {d m : ℕ} (hd : 1 ≤ d) :
    d ∣ ⌊((d * m : ℕ) : ℝ) ^ α⌋₊ ↔
      Int.fract ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α) < 1 / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hx_eq : ((d * m : ℕ) : ℝ) ^ α / (d : ℝ) = (d : ℝ) ^ (α - 1) * (m : ℝ) ^ α := by
    push_cast
    rw [Real.mul_rpow hd_pos.le (Nat.cast_nonneg m)]
    have : (d : ℝ) ^ α / (d : ℝ) = (d : ℝ) ^ (α - 1) := by
      rw [Real.rpow_sub hd_pos, Real.rpow_one]
    rw [mul_div_right_comm, this]
  rw [← hx_eq]
  set x : ℝ := ((d * m : ℕ) : ℝ) ^ α
  have hx_nn : 0 ≤ x := by positivity
  constructor
  · rintro ⟨q, hq⟩
    have h1 : (d * q : ℝ) ≤ x := by
      have := Nat.floor_le hx_nn; rw [hq] at this; push_cast at this; exact this
    have h2 : x < (d * q + 1 : ℝ) := by
      have := Nat.lt_floor_add_one x; rw [hq] at this; push_cast at this; exact this
    have hq_le : (q : ℝ) ≤ x / (d : ℝ) := by rw [le_div_iff₀ hd_pos]; linarith
    have hq_lt : x / (d : ℝ) < (q : ℝ) + 1 / (d : ℝ) := by
      rw [div_lt_iff₀ hd_pos]
      have : ((q : ℝ) + 1 / (d : ℝ)) * (d : ℝ) = (d : ℝ) * (q : ℝ) + 1 := by field_simp
      linarith
    have hinv_le : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; exact_mod_cast hd
    have hfl : ⌊x / (d : ℝ)⌋ = (q : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast hq_le, by push_cast; linarith⟩
    rw [Int.fract, hfl]; push_cast; linarith
  · intro hfr
    have hf_nn : 0 ≤ Int.fract (x / (d : ℝ)) := Int.fract_nonneg _
    have hfl_nn : (0 : ℤ) ≤ ⌊x / (d : ℝ)⌋ := Int.floor_nonneg.mpr (div_nonneg hx_nn hd_pos.le)
    set q : ℕ := ⌊x / (d : ℝ)⌋.toNat
    have hq_cast : (q : ℤ) = ⌊x / (d : ℝ)⌋ := Int.toNat_of_nonneg hfl_nn
    have h1 : (q : ℝ) ≤ x / (d : ℝ) := by
      have := Int.floor_le (x / (d : ℝ)); rw [← hq_cast] at this; exact_mod_cast this
    have h2 : x / (d : ℝ) < (q : ℝ) + 1 / (d : ℝ) := by
      rw [Int.fract, ← hq_cast] at hfr; push_cast at hfr; linarith
    have hlo : ((d * q : ℕ) : ℝ) ≤ x := by
      have := (le_div_iff₀ hd_pos).mp h1; push_cast; linarith
    have hhi : x < ((d * q : ℕ) : ℝ) + 1 := by
      have := (div_lt_iff₀ hd_pos).mp h2
      have heq : ((q : ℝ) + 1 / (d : ℝ)) * (d : ℝ) = (d : ℝ) * (q : ℝ) + 1 := by field_simp
      push_cast; linarith
    refine ⟨q, ?_⟩
    exact (Nat.floor_eq_iff hx_nn).mpr ⟨hlo, hhi⟩

/-- Rewrite `countDiv α d N` as a count over `m ∈ Icc 1 ((N - 1) / d)`. -/
lemma countDiv_eq_card_m {α : ℝ} (hα : 0 < α) {d N : ℕ} (hd : 1 ≤ d) :
    countDiv α d N =
      ((Finset.Icc 1 ((N - 1) / d)).filter
        (fun m : ℕ => Int.fract ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α) < 1 / (d : ℝ))).card := by
  unfold countDiv
  refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc]
    obtain ⟨⟨h1, h2⟩, hdvd, hfl⟩ := hn
    obtain ⟨m, rfl⟩ := hdvd
    have hm1 : 1 ≤ m := by
      rcases m with _ | m
      · simp at h1
      · omega
    have hdiv : d * m / d = m := Nat.mul_div_right m (by omega)
    rw [hdiv]
    refine ⟨⟨hm1, ?_⟩, (dvd_floor_rpow_iff_fract hα hd).mp hfl⟩
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  · intro n₁ h1 n₂ h2 heq
    simp only [Finset.mem_filter] at h1 h2
    obtain ⟨m₁, rfl⟩ := h1.2.1
    obtain ⟨m₂, rfl⟩ := h2.2.1
    change d * m₁ / d = d * m₂ / d at heq
    rw [Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)] at heq
    rw [heq]
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    refine ⟨d * m, ?_, Nat.mul_div_right m (by omega)⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have hle : d * m ≤ N - 1 := by
      have := (Nat.le_div_iff_mul_le (by omega)).mp hm.1.2
      rwa [mul_comm] at this
    refine ⟨⟨Nat.mul_pos (by omega) hm.1.1, Nat.lt_of_le_of_lt hle (by
      have hNpos : 0 < N := by
        rcases N with _ | N
        · have := hm.1.2; simp at this; omega
        · exact Nat.succ_pos N
      omega)⟩, dvd_mul_right d m,
      (dvd_floor_rpow_iff_fract hα hd).mpr hm.2⟩

/-- Elementary harmonic sum bound `∑_{d=1}^M 1/d ≤ 1 + log M`. -/
lemma sum_inv_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simp
      | succ k' =>
          have hset : Finset.Icc 1 (k' + 2) = insert (k' + 2) (Finset.Icc 1 (k' + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hset, Finset.sum_insert (by simp)]
          have hprev := ih (by omega)
          have hstep : (1 : ℝ) / ((k' + 2 : ℕ) : ℝ) ≤
              Real.log ((k' + 2 : ℕ) : ℝ) - Real.log ((k' + 1 : ℕ) : ℝ) := by
            have hp : (0 : ℝ) < (k' + 1 : ℕ) := by positivity
            have hq : (0 : ℝ) < (k' + 2 : ℕ) := by positivity
            rw [← Real.log_div hq.ne' hp.ne']
            have h1 := Real.log_le_sub_one_of_pos (div_pos hp hq)
            have hneg : Real.log (((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) =
                -Real.log (((k' + 2 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) := by
              rw [← Real.log_inv, inv_div]
            rw [hneg] at h1
            have hsub : 1 - ((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ) =
                1 / ((k' + 2 : ℕ) : ℝ) := by
              push_cast; field_simp; ring
            linarith
          linarith

/-- Telescoping bound `∑_{D < d < N} 1 / d^2 ≤ 1 / D`. -/
lemma sum_inv_sq_Ioo_le {D N : ℕ} (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Ioo D N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (D : ℝ) := by
  by_cases hle : N ≤ D + 1
  · have : Finset.Ioo D N = ∅ := by ext x; simp; omega
    rw [this]; simp
  have hstep : ∀ d ∈ Finset.Ioo D N,
      (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
    intro d hd
    have hd2 : 2 ≤ d := by have := (Finset.mem_Ioo.mp hd).1; omega
    have hdm : (0 : ℝ) < (d - 1 : ℕ) := by exact_mod_cast (by omega : 0 < d - 1)
    have hdp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have heq : 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) = 1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ)) := by
      have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hdm_ne : (d : ℝ) - 1 ≠ 0 := by linarith [hdm]
      rw [hsub]; field_simp [hdm_ne, hdp.ne']; ring
    rw [heq]
    exact one_div_le_one_div_of_le (by positivity) (by
      have : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
      nlinarith)
  refine (Finset.sum_le_sum hstep).trans ?_
  have htel : ∀ k : ℕ, D + 1 ≤ k →
      ∑ d ∈ Finset.Ioo D k, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) =
      1 / (D : ℝ) - 1 / ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases hkeq : k = D
        · subst hkeq
          have : Finset.Ioo k (k + 1) = ∅ := by ext x; simp
          rw [this]; simp
        · have hkD : D + 1 ≤ k := by omega
          have hset : Finset.Ioo D (k + 1) = insert k (Finset.Ioo D k) := by
            ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
          have hkmem : k ∉ Finset.Ioo D k := by simp
          rw [hset, Finset.sum_insert hkmem, ih hkD]
          have hsub : k + 1 - 1 = k := by omega
          rw [hsub]; ring
  rw [htel N (by omega)]
  have : 0 ≤ 1 / ((N - 1 : ℕ) : ℝ) := by positivity
  linarith

/-- Uniform block-peeling exponential-sum bound for `∑_{m ∈ Icc A₁ A₂} e(c * m^β)`. -/
lemma peel_rpow_sum (j : ℕ) {c β : ℝ} (hc : c ≠ 0)
    (hβ : β ∉ Set.range ((↑) : ℤ → ℝ)) (hβlt : β < ((j + 2 : ℕ) : ℝ))
    {A₁ A₂ Q : ℕ} (hQ : 1 ≤ Q) (hA₁ : 2 * Q ≤ A₁) (hA12 : A₁ ≤ A₂)
    {Λ_hi Λ_lo L_min : ℝ}
    (hΛhi_pos : 0 < Λ_hi) (hΛlo_pos : 0 < Λ_lo) (hLmin_pos : 0 < L_min)
    (hLmin_le : L_min ≤ (A₁ : ℝ) / (2 * (Q : ℝ)))
    (hhi : ∀ A : ℕ, A₁ ≤ A → A ≤ A₂ →
      |c * fallingProd β (j + 2)| * (2 * (A : ℝ)) ^ (β - ((j + 2 : ℕ) : ℝ)) ≤ Λ_hi)
    (hlo : ∀ A L : ℕ, A₁ ≤ A → A ≤ A₂ → (A : ℝ) / (2 * (Q : ℝ)) ≤ (L : ℝ) → (L : ℝ) ≤ (A : ℝ) →
      Λ_lo ≤ (L : ℝ) ^ (j + 2) *
        (|c * fallingProd β (j + 2)| * (2 * (A : ℝ)) ^ (β - ((j + 2 : ℕ) : ℝ)))) :
    let K : ℝ := (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) - β)
    let a : ℝ := 1 / (4 ^ (j + 1) : ℝ)
    let b : ℝ := 1 / (2 ^ (j + 1) : ℝ)
    ‖∑ m ∈ Finset.Icc A₁ A₂, e (c * (m : ℝ) ^ β)‖ ≤
      ((A₁ : ℝ) / (Q : ℝ) + 1) +
        derivTestConst j K * ((A₂ + 1 - A₁ : ℕ) : ℝ) *
          (Λ_hi ^ a + Λ_lo ^ (-a) + L_min ^ (-b)) := by
  intro K a b
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hC_nn : 0 ≤ derivTestConst j K := by
    have hK1 : 1 ≤ K := Real.one_le_rpow (by norm_num) (by linarith)
    linarith [derivTestConst_ge_one j hK1]
  -- Induct on `M` from `A₁` to `A₂`
  suffices hrec : ∀ M : ℕ, A₁ ≤ M → M ≤ A₂ →
      ‖∑ m ∈ Finset.Icc A₁ M, e (c * (m : ℝ) ^ β)‖ ≤
        ((A₁ : ℝ) / (Q : ℝ) + 1) +
          derivTestConst j K * ((M + 1 - A₁ : ℕ) : ℝ) *
            (Λ_hi ^ a + Λ_lo ^ (-a) + L_min ^ (-b)) by
    exact hrec A₂ hA12 le_rfl
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
      intro hM1 hM2
      by_cases hsmall : ((M + 1 - A₁ : ℕ) : ℝ) ≤ (A₁ : ℝ) / (Q : ℝ) + 1
      · have htriv : ‖∑ m ∈ Finset.Icc A₁ M, e (c * (m : ℝ) ^ β)‖ ≤ ((M + 1 - A₁ : ℕ) : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          simp only [norm_e, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          exact le_rfl
        have hpos : 0 ≤ derivTestConst j K * ((M + 1 - A₁ : ℕ) : ℝ) *
            (Λ_hi ^ a + Λ_lo ^ (-a) + L_min ^ (-b)) := by positivity
        linarith
      · set L : ℕ := M / (Q + 1)
        set A : ℕ := M + 1 - L
        have hM_gt : A₁ + A₁ / Q < M := by
          by_contra hle; push Not at hle
          apply hsmall
          have h1 : M + 1 - A₁ ≤ A₁ / Q + 1 := by omega
          have h2 : ((A₁ / Q : ℕ) : ℝ) ≤ (A₁ : ℝ) / (Q : ℝ) := Nat.cast_div_le
          have h3 : ((M + 1 - A₁ : ℕ) : ℝ) ≤ ((A₁ / Q : ℕ) : ℝ) + 1 := by exact_mod_cast h1
          linarith
        have hL_ge2 : 2 ≤ L := by
          have hAQ : 2 ≤ A₁ / Q := Nat.le_div_iff_mul_le hQ |>.mpr hA₁
          have hMge : 2 * (Q + 1) ≤ M := by nlinarith
          exact (Nat.le_div_iff_mul_le (by omega : 0 < Q + 1)).mpr (by linarith)
        have hL_ge1 : 1 ≤ L := by omega
        have hmul_LM : (Q + 1) * L ≤ M := by
          rw [mul_comm]; exact Nat.div_mul_le_self M (Q + 1)
        have hL_le_A : L ≤ A := by
          have : 2 * L ≤ (Q + 1) * L := Nat.mul_le_mul_right L (by omega)
          omega
        have hLM : L ≤ M := Nat.div_le_self M (Q + 1)
        have hA₁_le_ML : A₁ ≤ M - L := by
          have hmul1 : Q * (A₁ / Q) ≤ A₁ := by rw [mul_comm]; exact Nat.div_mul_le_self A₁ Q
          have hmod : A₁ < Q * (A₁ / Q) + Q := by
            have hd := Nat.div_add_mod A₁ Q
            have hm := Nat.mod_lt A₁ (by omega : 0 < Q)
            omega
          have hQ_z : (1 : ℤ) ≤ Q := by exact_mod_cast hQ
          have hM_gt_z : (A₁ : ℤ) + (A₁ / Q : ℕ) + 1 ≤ (M : ℤ) := by exact_mod_cast hM_gt
          have hmod_z : (A₁ : ℤ) ≤ (Q : ℤ) * (A₁ / Q : ℕ) + (Q : ℤ) - 1 := by omega
          have hmul_LM_z : ((Q : ℤ) + 1) * (L : ℤ) ≤ (M : ℤ) := by exact_mod_cast hmul_LM
          have hkey : ((Q : ℤ) + 1) * (A₁ : ℤ) ≤ ((Q : ℤ) + 1) * ((M : ℤ) - (L : ℤ)) := by
            have h1 : ((Q : ℤ) + 1) * (A₁ : ℤ) ≤ (Q : ℤ) * (M : ℤ) := by
              have hq_mul : (Q : ℤ) * ((A₁ : ℤ) + (A₁ / Q : ℕ) + 1) ≤ (Q : ℤ) * (M : ℤ) :=
                mul_le_mul_of_nonneg_left hM_gt_z (by linarith only [hQ_z])
              linarith only [hq_mul, hmod_z]
            have h2 : (Q : ℤ) * (M : ℤ) ≤ ((Q : ℤ) + 1) * ((M : ℤ) - (L : ℤ)) := by
              linarith only [hmul_LM_z]
            linarith only [h1, h2]
          have hle_z : (A₁ : ℤ) ≤ (M : ℤ) - (L : ℤ) :=
            le_of_mul_le_mul_left hkey (by linarith only [hQ_z])
          zify [hLM]; exact hle_z
        have hA_ge_A1 : A₁ ≤ A := by
          have : A = M - L + 1 := by omega
          omega
        have hA_le_A2 : A ≤ A₂ := by omega
        have hA_ge_1 : 1 ≤ A := by omega
        have hL_ge_ratio : (A : ℝ) / (2 * (Q : ℝ)) ≤ (L : ℝ) := by
          have hMle : M ≤ (Q + 1) * L + Q := by
            have hd := Nat.div_add_mod M (Q + 1)
            have hm := Nat.mod_lt M (by omega : 0 < Q + 1)
            change (Q + 1) * L + M % (Q + 1) = M at hd
            omega
          have h1 : A ≤ 2 * Q * L := by
            have hAeq : A = M - L + 1 := by omega
            have hQL : Q + 1 ≤ Q * L := by
              calc Q + 1 ≤ Q + Q := Nat.add_le_add_left hQ Q
                _ = Q * 2 := by ring
                _ ≤ Q * L := Nat.mul_le_mul_left Q hL_ge2
            have hMle' : M - L ≤ Q * L + Q := by
              have : (Q + 1) * L = Q * L + L := by ring
              omega
            have : A ≤ Q * L + (Q + 1) := by omega
            calc A ≤ Q * L + (Q + 1) := this
              _ ≤ Q * L + Q * L := Nat.add_le_add_left hQL _
              _ = 2 * Q * L := by ring
          rw [div_le_iff₀ (by positivity)]
          have : (A : ℝ) ≤ ((2 * Q * L : ℕ) : ℝ) := by exact_mod_cast h1
          push_cast at this; linarith
        have hdecomp : Finset.Icc A₁ M = Finset.Icc A₁ (A - 1) ∪ Finset.Ico A (A + L) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.Icc A₁ (A - 1)) (Finset.Ico A (A + L)) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega
        rw [hdecomp, Finset.sum_union hdisj]
        refine (norm_add_le _ _).trans ?_
        have hleft := ih (A - 1) (by omega) (by omega) (by omega)
        have hblock_eq : ∑ m ∈ Finset.Ico A (A + L), e (c * (m : ℝ) ^ β) =
            ∑ m ∈ Finset.range L, e (c * ((A : ℝ) + (m : ℝ)) ^ β) := by
          refine Finset.sum_bij (fun m _ => m - A) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
          · intro m₁ h1 m₂ h2 heq; simp only [Finset.mem_Ico] at h1 h2; omega
          · intro m hm; simp only [Finset.mem_range] at hm
            exact ⟨A + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm
            simp only [Finset.mem_Ico] at hm
            congr 2
            have : (A : ℝ) + ((m - A : ℕ) : ℝ) = (m : ℝ) := by
              exact_mod_cast Nat.add_sub_cancel' hm.1
            rw [this]
        have hright_raw := rpow_exp_sum_bound j hc hβ hβlt (show (1 : ℝ) ≤ (A : ℝ) by exact_mod_cast hA_ge_1) hL_ge1
          (show (L : ℝ) ≤ (A : ℝ) by exact_mod_cast hL_le_A)
        rw [← hblock_eq] at hright_raw
        have hlam_hi := hhi A hA_ge_A1 hA_le_A2
        have hlam_lo := hlo A L hA_ge_A1 hA_le_A2 hL_ge_ratio (by exact_mod_cast hL_le_A)
        have hL_ge_min : L_min ≤ (L : ℝ) := by
          refine hLmin_le.trans ?_
          refine (div_le_div_of_nonneg_right (by exact_mod_cast hA_ge_A1) (by positivity)).trans hL_ge_ratio
        have hlam_pos : 0 < |c * fallingProd β (j + 2)| * (2 * (A : ℝ)) ^ (β - ((j + 2 : ℕ) : ℝ)) := by
          have : 0 < |c * fallingProd β (j + 2)| :=
            abs_pos.mpr (mul_ne_zero hc (fallingProd_ne_zero hβ (j + 2)))
          positivity
        have hp1 : (|c * fallingProd β (j + 2)| * (2 * (A : ℝ)) ^ (β - ((j + 2 : ℕ) : ℝ))) ^ a ≤
            Λ_hi ^ a := Real.rpow_le_rpow hlam_pos.le hlam_hi ha_pos.le
        have hp2 : ((L : ℝ) ^ (j + 2) *
            (|c * fallingProd β (j + 2)| * (2 * (A : ℝ)) ^ (β - ((j + 2 : ℕ) : ℝ)))) ^ (-a) ≤
            Λ_lo ^ (-a) := Real.rpow_le_rpow_of_nonpos hΛlo_pos hlam_lo (by linarith)
        have hp3 : (L : ℝ) ^ (-b) ≤ L_min ^ (-b) :=
          Real.rpow_le_rpow_of_nonpos hLmin_pos hL_ge_min (by linarith)
        have hright : ‖∑ m ∈ Finset.Ico A (A + L), e (c * (m : ℝ) ^ β)‖ ≤
            derivTestConst j K * (L : ℝ) * (Λ_hi ^ a + Λ_lo ^ (-a) + L_min ^ (-b)) :=
          hright_raw.trans (by gcongr)
        have hsum_ML : (((A - 1 : ℕ) + 1 - A₁ : ℕ) : ℝ) + (L : ℝ) = ((M + 1 - A₁ : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (A - 1) + 1 - A₁ + L = M + 1 - A₁)
        have hfactor : derivTestConst j K * (((A - 1 : ℕ) + 1 - A₁ : ℕ) : ℝ) *
              (Λ_hi ^ a + Λ_lo ^ (-a) + L_min ^ (-b)) +
            derivTestConst j K * (L : ℝ) * (Λ_hi ^ a + Λ_lo ^ (-a) + L_min ^ (-b)) =
            derivTestConst j K * ((M + 1 - A₁ : ℕ) : ℝ) *
              (Λ_hi ^ a + Λ_lo ^ (-a) + L_min ^ (-b)) := by
          linear_combination derivTestConst j K * (Λ_hi ^ a + Λ_lo ^ (-a) + L_min ^ (-b)) * hsum_ML
        linarith

/-- Tail bound for `0 < α < 1` via exact interval counting. -/
lemma lemma_tail_lt_one {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ᶠ N : ℕ in atTop,
      (∑ d ∈ Finset.Ioo D N, (countDiv α d N : ℝ)) / (N : ℝ) < ε := by
  set C : ℝ := (2 : ℝ) ^ (1 / α - 1) / α
  have hinv_gt : 1 < 1 / α := (one_lt_div hα).mpr hα1
  have hC_pos : 0 < C := by positivity
  -- Pointwise bound: `countDiv α d N ≤ N^α / d + C * N / d^2`
  have hpt : ∀ d N : ℕ, 1 ≤ d → 1 ≤ N →
      (countDiv α d N : ℝ) ≤ (N : ℝ) ^ α / (d : ℝ) + C * (N : ℝ) / (d : ℝ) ^ 2 := by
    intro d N hd hN
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    set S := (Finset.Ico 1 N).filter (fun n => d ∣ n ∧ d ∣ ⌊(n : ℝ) ^ α⌋₊)
    set Qmax := ⌊(N : ℝ) ^ α / (d : ℝ)⌋₊
    have hmaps : ∀ n ∈ S, ⌊(n : ℝ) ^ α⌋₊ / d ∈ Finset.Icc 1 Qmax := by
      intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
      obtain ⟨⟨hn1, hnN⟩, _, hfl⟩ := hn
      obtain ⟨q, hq⟩ := hfl
      rw [hq, Nat.mul_div_right q (by omega)]
      have hge1 : 1 ≤ (n : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast hn1) hα.le
      have hfl1 : 1 ≤ ⌊(n : ℝ) ^ α⌋₊ := Nat.le_floor (by simpa using hge1)
      have hq1 : 1 ≤ q := by
        rcases q with _ | q
        · simp only [mul_zero] at hq
          have : ⌊(n : ℝ) ^ α⌋₊ = 0 := hq
          exact absurd (Nat.lt_of_lt_of_le Nat.zero_lt_one (this ▸ hfl1)) (Nat.lt_irrefl 0)
        · exact Nat.succ_pos q
      have hq_le : (q : ℝ) ≤ (N : ℝ) ^ α / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        have h1 : ((d * q : ℕ) : ℝ) ≤ (n : ℝ) ^ α := by
          rw [← hq]; exact Nat.floor_le (by positivity)
        have h2 : (n : ℝ) ^ α ≤ (N : ℝ) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnN.le) hα.le
        push_cast at h1; linarith
      exact ⟨hq1, Nat.le_floor hq_le⟩
    have hfiber : ∀ q ∈ Finset.Icc 1 Qmax,
        ((S.filter (fun n : ℕ => ⌊(n : ℝ) ^ α⌋₊ / d = q)).card : ℝ) ≤
          1 + C * (N : ℝ) ^ (1 - α) / (d : ℝ) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hq_le : (q : ℝ) ≤ (N : ℝ) ^ α / (d : ℝ) :=
        (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hq).2
      have hdq_le : (d : ℝ) * (q : ℝ) ≤ (N : ℝ) ^ α := by
        have := (le_div_iff₀ hd_pos).mp hq_le; linarith
      set F : Finset ℕ := S.filter (fun n : ℕ => ⌊(n : ℝ) ^ α⌋₊ / d = q)
      by_cases hne : F.Nonempty
      · let n₁ := F.min' hne
        let n₂ := F.max' hne
        have hn1 : n₁ ∈ F := Finset.min'_mem F hne
        have hn2 : n₂ ∈ F := Finset.max'_mem F hne
        have hdiv_all : ∀ n ∈ F, d ∣ n ∧ (d : ℝ) * (q : ℝ) ≤ (n : ℝ) ^ α ∧ (n : ℝ) ^ α < (d : ℝ) * (q : ℝ) + 1 := by
          intro n hn
          simp only [F, S, Finset.mem_filter] at hn
          obtain ⟨⟨_, hdvd, hfl⟩, hqd⟩ := hn
          obtain ⟨q', hq'⟩ := hfl
          have hqq' : q' = q := by rw [hq', Nat.mul_div_right q' (by omega)] at hqd; exact hqd
          have hqeq : ⌊(n : ℝ) ^ α⌋₊ = d * q := by rw [hq', hqq']
          have h1 : ((d * q : ℕ) : ℝ) ≤ (n : ℝ) ^ α := by
            rw [← hqeq]; exact Nat.floor_le (by positivity)
          have h2 : (n : ℝ) ^ α < ((d * q : ℕ) : ℝ) + 1 := by
            rw [← hqeq]; exact Nat.lt_floor_add_one _
          push_cast at h1 h2
          exact ⟨hdvd, h1, h2⟩
        have h1 := hdiv_all n₁ hn1
        have h2 := hdiv_all n₂ hn2
        have hn1_ge : ((d : ℝ) * (q : ℝ)) ^ (1 / α) ≤ (n₁ : ℝ) := by
          calc ((d : ℝ) * (q : ℝ)) ^ (1 / α)
              ≤ ((n₁ : ℝ) ^ α) ^ (1 / α) := Real.rpow_le_rpow (by positivity) h1.2.1 (by positivity)
            _ = (n₁ : ℝ) := by
                rw [← Real.rpow_mul (Nat.cast_nonneg n₁), mul_one_div_cancel hα.ne', Real.rpow_one]
        have hn2_le : (n₂ : ℝ) ≤ ((d : ℝ) * (q : ℝ) + 1) ^ (1 / α) := by
          calc (n₂ : ℝ) = ((n₂ : ℝ) ^ α) ^ (1 / α) := by
                rw [← Real.rpow_mul (Nat.cast_nonneg n₂), mul_one_div_cancel hα.ne', Real.rpow_one]
            _ ≤ ((d : ℝ) * (q : ℝ) + 1) ^ (1 / α) :=
                Real.rpow_le_rpow (by positivity) h2.2.2.le (by positivity)
        -- MVT on `t ↦ t ^ (1 / α)` over `[d * q, d * q + 1]`
        have hmvt : ((d : ℝ) * (q : ℝ) + 1) ^ (1 / α) - ((d : ℝ) * (q : ℝ)) ^ (1 / α) ≤
            C * (N : ℝ) ^ (1 - α) := by
          have hdq_ge1 : 1 ≤ (d : ℝ) * (q : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
          have hlt : (d : ℝ) * (q : ℝ) < (d : ℝ) * (q : ℝ) + 1 := by linarith
          obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ (1 / α)) hlt
            (fun t ht => (Real.continuousAt_rpow_const t (1 / α)
              (Or.inr (by positivity))).continuousWithinAt)
            (fun t ht => (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).differentiableAt.differentiableWithinAt)
          rw [(Real.hasDerivAt_rpow_const (p := 1 / α) (Or.inl (by linarith [hξ.1]))).deriv,
            show (d : ℝ) * (q : ℝ) + 1 - (d : ℝ) * (q : ℝ) = 1 by ring, div_one] at hξeq
          rw [← hξeq]
          have hξ_le : ξ ≤ 2 * (N : ℝ) ^ α := by linarith [hξ.2]
          have hp_le : ξ ^ (1 / α - 1) ≤ (2 * (N : ℝ) ^ α) ^ (1 / α - 1) :=
            Real.rpow_le_rpow (by linarith [hξ.1]) hξ_le (by linarith)
          calc
            (1 / α) * ξ ^ (1 / α - 1) ≤ (1 / α) * (2 * (N : ℝ) ^ α) ^ (1 / α - 1) := by gcongr
            _ = (1 / α) * ((2 : ℝ) ^ (1 / α - 1) * ((N : ℝ) ^ α) ^ (1 / α - 1)) := by
                rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
            _ = C * (N : ℝ) ^ (1 - α) := by
                rw [← Real.rpow_mul hN_pos.le,
                  show α * (1 / α - 1) = 1 - α by field_simp]
                simp only [C]; ring
        -- Count multiples of `d` in `[n₁, n₂]`
        have hcard : F.card ≤ (n₂ / d - n₁ / d) + 1 := by
          have himg : F.card = (F.image (· / d)).card := by
            symm; refine Finset.card_image_of_injOn fun a ha b hb heq => ?_
            obtain ⟨ma, rfl⟩ := (hdiv_all a ha).1
            obtain ⟨mb, rfl⟩ := (hdiv_all b hb).1
            rw [Nat.mul_div_right ma (by omega), Nat.mul_div_right mb (by omega)] at heq
            rw [heq]
          rw [himg]
          have hsub : F.image (· / d) ⊆ Finset.Icc (n₁ / d) (n₂ / d) := by
            intro m hm
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
            exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (Finset.min'_le F n hn),
              Nat.div_le_div_right (Finset.le_max' F n hn)⟩
          have := Finset.card_le_card hsub
          simp only [Nat.card_Icc] at this
          omega
        have hmul_eq : (d : ℝ) * ((n₂ / d : ℕ) - (n₁ / d : ℕ) : ℝ) = (n₂ : ℝ) - (n₁ : ℝ) := by
          obtain ⟨m₁, hm₁⟩ := h1.1
          obtain ⟨m₂, hm₂⟩ := h2.1
          rw [hm₁, hm₂, Nat.mul_div_right m₁ (by omega), Nat.mul_div_right m₂ (by omega)]
          push_cast; ring
        have hle12 : n₁ / d ≤ n₂ / d := Nat.div_le_div_right (Finset.min'_le F n₂ hn2)
        have hdiff_le : ((n₂ / d - n₁ / d : ℕ) : ℝ) ≤ C * (N : ℝ) ^ (1 - α) / (d : ℝ) := by
          rw [Nat.cast_sub hle12, le_div_iff₀ hd_pos]
          linarith
        have hcast : (F.card : ℝ) ≤ ((n₂ / d - n₁ / d : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
    have hsplit : S.card = ∑ q ∈ Finset.Icc 1 Qmax, (S.filter fun n : ℕ => ⌊(n : ℝ) ^ α⌋₊ / d = q).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hsum_le : (S.card : ℝ) ≤ (Qmax : ℝ) * (1 + C * (N : ℝ) ^ (1 - α) / (d : ℝ)) := by
      rw [hsplit]; push_cast
      calc
        ∑ q ∈ Finset.Icc 1 Qmax, ((S.filter fun n : ℕ => ⌊(n : ℝ) ^ α⌋₊ / d = q).card : ℝ)
          ≤ ∑ _q ∈ Finset.Icc 1 Qmax, (1 + C * (N : ℝ) ^ (1 - α) / (d : ℝ)) :=
            Finset.sum_le_sum hfiber
        _ = (Qmax : ℝ) * (1 + C * (N : ℝ) ^ (1 - α) / (d : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    refine hsum_le.trans ?_
    have hQ_le : (Qmax : ℝ) ≤ (N : ℝ) ^ α / (d : ℝ) := Nat.floor_le (by positivity)
    calc
      (Qmax : ℝ) * (1 + C * (N : ℝ) ^ (1 - α) / (d : ℝ))
        ≤ ((N : ℝ) ^ α / (d : ℝ)) * (1 + C * (N : ℝ) ^ (1 - α) / (d : ℝ)) := by gcongr
      _ = (N : ℝ) ^ α / (d : ℝ) + C * ((N : ℝ) ^ α * (N : ℝ) ^ (1 - α)) / (d : ℝ) ^ 2 := by ring
      _ = (N : ℝ) ^ α / (d : ℝ) + C * (N : ℝ) / (d : ℝ) ^ 2 := by
          rw [← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one]
  -- Pick `D₀` so `C / D₀ < ε / 2`
  refine ⟨max 1 (⌈2 * C / ε⌉₊ + 1), fun D hD => ?_⟩
  have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD
  have hCD : C / (D : ℝ) < ε / 2 := by
    have hD_big : 2 * C / ε < (D : ℝ) := by
      have : ⌈2 * C / ε⌉₊ + 1 ≤ D := le_trans (le_max_right _ _) hD
      have h1 := Nat.le_ceil (2 * C / ε)
      have h2 : (⌈2 * C / ε⌉₊ : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast this
      linarith
    rw [div_lt_iff₀ (by exact_mod_cast hD1 : (0 : ℝ) < D)]
    have := (div_lt_iff₀ hε).mp hD_big; linarith
  -- `N^(α - 1) * (1 + log N) → 0`
  have hlog_zero : Tendsto (fun N : ℕ => (N : ℝ) ^ (α - 1) * (1 + Real.log (N : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (α - 1)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).congr fun x => by congr 1; ring
    have h2 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 - α)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by linarith : 0 < 1 - α)).tendsto_div_nhds_zero
    have hsum : Tendsto (fun x : ℝ => x ^ (α - 1) + Real.log x / x ^ (1 - α)) atTop (𝓝 0) := by
      simpa using h1.add h2
    refine (hsum.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Function.comp_apply]
    have hdiv : Real.log (N : ℝ) / (N : ℝ) ^ (1 - α) = (N : ℝ) ^ (α - 1) * Real.log (N : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le, show -(1 - α) = α - 1 by ring]; ring
    rw [hdiv]; ring
  filter_upwards [Filter.eventually_ge_atTop 1,
    hlog_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))] with N hN hlog
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : ∑ d ∈ Finset.Ioo D N, (countDiv α d N : ℝ) ≤
      (N : ℝ) ^ α * (1 + Real.log (N : ℝ)) + C * (N : ℝ) / (D : ℝ) := by
    calc
      ∑ d ∈ Finset.Ioo D N, (countDiv α d N : ℝ)
        ≤ ∑ d ∈ Finset.Ioo D N, ((N : ℝ) ^ α / (d : ℝ) + C * (N : ℝ) / (d : ℝ) ^ 2) :=
          Finset.sum_le_sum fun d hd => hpt d N (by have := (Finset.mem_Ioo.mp hd).1; omega) hN
      _ = (N : ℝ) ^ α * (∑ d ∈ Finset.Ioo D N, (1 : ℝ) / (d : ℝ)) +
          C * (N : ℝ) * (∑ d ∈ Finset.Ioo D N, (1 : ℝ) / (d : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ (N : ℝ) ^ α * (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) +
          C * (N : ℝ) * (1 / (D : ℝ)) := by
          gcongr
          · intro d hd
            have hmem := Finset.mem_Ioo.mp hd
            exact Finset.mem_Icc.mpr ⟨by omega, hmem.2.le⟩
          · exact sum_inv_sq_Ioo_le hD1
      _ ≤ (N : ℝ) ^ α * (1 + Real.log (N : ℝ)) + C * (N : ℝ) / (D : ℝ) := by
          have hlog1 := sum_inv_le_one_add_log hN
          have hmul1 : (N : ℝ) ^ α * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ≤
              (N : ℝ) ^ α * (1 + Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog1 (by positivity)
          have heq1 : C * (N : ℝ) * (1 / (D : ℝ)) = C * (N : ℝ) / (D : ℝ) := by ring
          linarith
  have hdiv : (∑ d ∈ Finset.Ioo D N, (countDiv α d N : ℝ)) / (N : ℝ) ≤
      (N : ℝ) ^ (α - 1) * (1 + Real.log (N : ℝ)) + C / (D : ℝ) := by
    rw [div_le_iff₀ hNpos]
    have hpow : (N : ℝ) ^ (α - 1) * (N : ℝ) = (N : ℝ) ^ α := by
      rw [Real.rpow_sub hNpos, Real.rpow_one, div_mul_cancel₀ _ hNpos.ne']
    have hCDmul : C / (D : ℝ) * (N : ℝ) = C * (N : ℝ) / (D : ℝ) := by ring
    linarith [show ((N : ℝ) ^ (α - 1) * (1 + Real.log (N : ℝ)) + C / (D : ℝ)) * (N : ℝ) =
      (N : ℝ) ^ α * (1 + Real.log (N : ℝ)) + C * (N : ℝ) / (D : ℝ) by
        linear_combination (1 + Real.log (N : ℝ)) * hpow + hCDmul]
  linarith

/-- Helper: `N ^ (-γ) * (1 + log N) ^ k → 0` for `γ > 0`. -/
private lemma rpow_neg_mul_log_pow_tendsto_zero {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (-γ) * (1 + Real.log (N : ℝ)) ^ k) atTop (𝓝 0) := by
  by_cases hk : k = 0
  · subst hk
    simpa [Function.comp_def] using (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hpos_k : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hγk : 0 < γ / (k : ℝ) := div_pos hγ hpos_k
  have hlog := (isLittleO_log_rpow_atTop hγk).tendsto_div_nhds_zero
  have h0 : Tendsto (fun x : ℝ => x ^ (-(γ / (k : ℝ)))) atTop (𝓝 0) := tendsto_rpow_neg_atTop hγk
  have hbase : Tendsto (fun x : ℝ => (1 + Real.log x) / x ^ (γ / (k : ℝ))) atTop (𝓝 0) := by
    have hsum : Tendsto (fun x : ℝ => x ^ (-(γ / (k : ℝ))) + Real.log x / x ^ (γ / (k : ℝ)))
        atTop (𝓝 0) := by simpa using h0.add hlog
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    rw [add_div, Real.rpow_neg (by linarith), one_div]
  have hpow := hbase.pow k
  rw [zero_pow hk] at hpow
  refine (hpow.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp_apply, div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (γ / (k : ℝ))) k,
    ← Real.rpow_mul hNpos.le]
  rw [div_mul_cancel₀ _ hpos_k.ne', div_eq_mul_inv, ← Real.rpow_neg hNpos.le, mul_comm]

set_option maxHeartbeats 800000 in
/-- Tail bound for `α > 1`, `α ∉ ℤ`, via 3-range Fejér + `peel_rpow_sum`. -/
lemma lemma_tail_gt_one {α : ℝ} (hα : 1 < α) (hα' : α ∉ Set.range ((↑) : ℤ → ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ᶠ N : ℕ in atTop,
      (∑ d ∈ Finset.Ioo D N, (countDiv α d N : ℝ)) / (N : ℝ) < ε := by
  have hα0 : 0 < α := by linarith
  have hαm1_pos : 0 < α - 1 := by linarith
  have hαm1_nonint : α - 1 ∉ Set.range ((↑) : ℤ → ℝ) := by
    rintro ⟨z, hz⟩; exact hα' ⟨z + 1, by push_cast; linarith⟩
  set ε₁ : ℝ := min (1 / 16 : ℝ) (1 / (8 * α)) with hε₁_def
  set ε₀ : ℝ := ε₁ / 2 with hε₀_def
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_le16 : ε₁ ≤ 1 / 16 := min_le_left _ _
  have hαε₁ : α * ε₁ ≤ 1 / 8 := by
    calc α * ε₁ ≤ α * (1 / (8 * α)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hα0.le
      _ = 1 / 8 := by field_simp
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_le32 : ε₀ ≤ 1 / 32 := by linarith
  have hε₁_sub_ε₀_pos : 0 < ε₁ - ε₀ := by linarith
  -- Derivative orders for the three ranges
  set j₁ : ℕ := ⌊α⌋₊
  have hj₁_lt : α < ((j₁ + 2 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one α; rw [Nat.cast_add, Nat.cast_ofNat]; linarith
  have hj₁_gap : 1 < ((j₁ + 2 : ℕ) : ℝ) - α := by
    have := Nat.lt_floor_add_one α; rw [Nat.cast_add, Nat.cast_ofNat]; linarith
  set j₂ : ℕ := ⌈8 * α⌉₊ + 4
  have hj₂_lt : α < ((j₂ + 2 : ℕ) : ℝ) := by
    have := Nat.le_ceil (8 * α); simp only [j₂]; push_cast; linarith
  have hj₂_gap : (3 / 4 : ℝ) * (α - 1) + 1 < (1 / 8 : ℝ) * (((j₂ + 2 : ℕ) : ℝ) - α) := by
    have := Nat.le_ceil (8 * α); simp only [j₂]; push_cast; linarith
  set j₃ : ℕ := ⌈4 * α⌉₊ + 2
  have hj₃_lt : α - 1 < ((j₃ + 2 : ℕ) : ℝ) := by
    have := Nat.le_ceil (4 * α); simp only [j₃]; push_cast; linarith
  have hj₃_gap : α + 1 < (3 / 4 : ℝ) * (((j₃ + 2 : ℕ) : ℝ) - (α - 1)) := by
    have := Nat.le_ceil (4 * α); simp only [j₃]; push_cast; linarith
  -- Constants for each range
  set coef₁ : ℝ := |fallingProd α (j₁ + 2)| with hcoef₁_def
  set coef₂ : ℝ := |fallingProd α (j₂ + 2)| with hcoef₂_def
  set coef₃ : ℝ := |fallingProd (α - 1) (j₃ + 2)| with hcoef₃_def
  have hc₁ : 0 < coef₁ := abs_pos.mpr (fallingProd_ne_zero hα' (j₁ + 2))
  have hc₂ : 0 < coef₂ := abs_pos.mpr (fallingProd_ne_zero hα' (j₂ + 2))
  have hc₃ : 0 < coef₃ := abs_pos.mpr (fallingProd_ne_zero hαm1_nonint (j₃ + 2))
  set C₁ : ℝ := derivTestConst j₁ ((2 : ℝ) ^ (((j₁ + 2 : ℕ) : ℝ) - α)) with hC₁_def
  set C₂ : ℝ := derivTestConst j₂ ((2 : ℝ) ^ (((j₂ + 2 : ℕ) : ℝ) - α)) with hC₂_def
  set C₃ : ℝ := derivTestConst j₃ ((2 : ℝ) ^ (((j₃ + 2 : ℕ) : ℝ) - (α - 1))) with hC₃_def
  have hC₁ : 0 < C₁ := by linarith [derivTestConst_ge_one j₁ (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ ((j₁ + 2 : ℕ) : ℝ) - α))]
  have hC₂ : 0 < C₂ := by linarith [derivTestConst_ge_one j₂ (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ ((j₂ + 2 : ℕ) : ℝ) - α))]
  have hC₃ : 0 < C₃ := by linarith [derivTestConst_ge_one j₃ (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ ((j₃ + 2 : ℕ) : ℝ) - (α - 1)))]
  set a₁ : ℝ := 1 / (4 ^ (j₁ + 1) : ℝ) with ha₁_def
  set b₁ : ℝ := 1 / (2 ^ (j₁ + 1) : ℝ) with hb₁_def
  set a₂ : ℝ := 1 / (4 ^ (j₂ + 1) : ℝ) with ha₂_def
  set b₂ : ℝ := 1 / (2 ^ (j₂ + 1) : ℝ) with hb₂_def
  set a₃ : ℝ := 1 / (4 ^ (j₃ + 1) : ℝ) with ha₃_def
  set b₃ : ℝ := 1 / (2 ^ (j₃ + 1) : ℝ) with hb₃_def
  set δ₃ : ℝ := min (1 / 16 : ℝ) ((α - 1) / (4 * ((j₃ + 2 : ℕ) : ℝ)))
  have hδ₃_pos : 0 < δ₃ := by positivity
  have hδ₃_16 : δ₃ ≤ 1 / 16 := min_le_left _ _
  have hδ₃_sub_pos : 0 < (3 / 16 : ℝ) - δ₃ := by linarith
  have hδ₃_mul : δ₃ * ((j₃ + 2 : ℕ) : ℝ) ≤ (α - 1) / 4 := by
    calc δ₃ * ((j₃ + 2 : ℕ) : ℝ) ≤ ((α - 1) / (4 * ((j₃ + 2 : ℕ) : ℝ))) * ((j₃ + 2 : ℕ) : ℝ) := by
          gcongr; exact min_le_right _ _
      _ = (α - 1) / 4 := by field_simp
  clear_value ε₁ ε₀ j₁ j₂ j₃ coef₁ coef₂ coef₃ C₁ C₂ C₃ a₁ b₁ a₂ b₂ a₃ b₃ δ₃
  have ha₁_pos : 0 < a₁ := by rw [ha₁_def]; positivity
  have hb₁_pos : 0 < b₁ := by rw [hb₁_def]; positivity
  have ha₂_pos : 0 < a₂ := by rw [ha₂_def]; positivity
  have hb₂_pos : 0 < b₂ := by rw [hb₂_def]; positivity
  have ha₃_pos : 0 < a₃ := by rw [ha₃_def]; positivity
  have hb₃_pos : 0 < b₃ := by rw [hb₃_def]; positivity
  -- Pick `D₀` so `12 / D₀ < ε / 4`
  refine ⟨max 2 (⌈48 / ε⌉₊ + 1), fun D hD => ?_⟩
  have hD1 : 1 ≤ D := by omega
  have h12D : 12 / (D : ℝ) < ε / 4 := by
    have hDbig : 48 / ε < (D : ℝ) := by
      have : ⌈48 / ε⌉₊ + 1 ≤ D := le_trans (le_max_right _ _) hD
      have h1 := Nat.le_ceil (48 / ε)
      have h2 : (⌈48 / ε⌉₊ : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast this
      linarith
    rw [div_lt_iff₀ (by exact_mod_cast hD1 : (0 : ℝ) < D)]
    have := (div_lt_iff₀ hε).mp hDbig; linarith
  -- Error expressions tending to 0
  let E₁ : ℕ → ℝ := fun N =>
    48 * (N : ℝ) ^ (-(1 / 16 : ℝ)) +
    24 * C₁ * ((2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) * (1 + Real.log (N : ℝ)))
  let E₂ : ℕ → ℝ := fun N =>
    8 * (N : ℝ) ^ (-ε₀) * (1 + Real.log (N : ℝ)) +
    16 * (N : ℝ) ^ (-(1 / 8 : ℝ)) +
    8 * C₂ * (((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) *
      (1 + Real.log (N : ℝ)))
  let E₃ : ℕ → ℝ := fun N =>
    8 * (N : ℝ) ^ (-ε₀) * (1 + Real.log (N : ℝ)) +
    24 * (N : ℝ) ^ (-δ₃) +
    8 * C₃ * (((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2))) *
      (1 + Real.log (N : ℝ)))
  have hE₁_tend : Tendsto E₁ atTop (𝓝 0) := by
    have t0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp tendsto_natCast_atTop_atTop
    have t1 := rpow_neg_mul_log_pow_tendsto_zero (by positivity : 0 < a₁ / 2) 1
    have t2 := rpow_neg_mul_log_pow_tendsto_zero (by positivity : 0 < b₁ / 2) 1
    have hsum : Tendsto (fun N : ℕ =>
        48 * (N : ℝ) ^ (-(1 / 16 : ℝ)) +
        24 * C₁ * (2 * ((N : ℝ) ^ (-(a₁ / 2)) * (1 + Real.log (N : ℝ)) ^ 1) +
          (N : ℝ) ^ (-(b₁ / 2)) * (1 + Real.log (N : ℝ)) ^ 1)) atTop (𝓝 0) := by
      simpa using (t0.const_mul 48).add (((t1.const_mul 2).add t2).const_mul (24 * C₁))
    refine hsum.congr fun N => ?_
    simp only [E₁, pow_one]; ring
  have hE₂_tend : Tendsto E₂ atTop (𝓝 0) := by
    have t0 := rpow_neg_mul_log_pow_tendsto_zero hε₀_pos 1
    have t1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
    have t2 := rpow_neg_mul_log_pow_tendsto_zero (by positivity : 0 < a₂ / 2) 1
    have t3 := rpow_neg_mul_log_pow_tendsto_zero (by positivity : 0 < a₂ / 16) 1
    have t4 := rpow_neg_mul_log_pow_tendsto_zero (by positivity : 0 < b₂ / 16) 1
    have hsum := ((t0.const_mul 8).add (t1.const_mul 16)).add
      (((t2.add t3).add t4).const_mul (8 * C₂))
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr fun N => ?_
    simp only [E₂, Function.comp_apply, pow_one]; ring
  have hE₃_tend : Tendsto E₃ atTop (𝓝 0) := by
    have t0 := rpow_neg_mul_log_pow_tendsto_zero hε₀_pos 1
    have t1 := (tendsto_rpow_neg_atTop hδ₃_pos).comp tendsto_natCast_atTop_atTop
    have t2 := rpow_neg_mul_log_pow_tendsto_zero (by positivity : 0 < a₃ / 2) 1
    have t3 := rpow_neg_mul_log_pow_tendsto_zero (by positivity : 0 < (α - 1) / 4 * a₃) 1
    have t4 := rpow_neg_mul_log_pow_tendsto_zero (by positivity : 0 < b₃ / 2) 1
    have hsum := ((t0.const_mul 8).add (t1.const_mul 24)).add
      (((t2.add t3).add t4).const_mul (8 * C₃))
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr fun N => ?_
    simp only [E₃, Function.comp_apply, pow_one]; ring
  have hpow_ge : ∀ (r c : ℝ), 0 < r → ∀ᶠ N : ℕ in atTop, c ≤ (N : ℝ) ^ r := fun r c hr =>
    ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop c)
  have hev : ∀ᶠ N : ℕ in atTop,
      16 ≤ N ∧
      (12 : ℝ) ≤ (N : ℝ) ^ (ε₁ - ε₀) ∧
      (12 : ℝ) ≤ (N : ℝ) ^ ((3 / 4 : ℝ) - ε₀) ∧
      (4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) ∧
      (8 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) ∧
      (4 : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) ∧
      (4 : ℝ) ≤ (N : ℝ) ^ ((3 / 16 : ℝ) - δ₃) ∧
      coef₁ ≤ (N : ℝ) ^ (1 / 8 : ℝ) ∧
      (4 : ℝ) ^ (j₁ + 2) / coef₁ ≤ (N : ℝ) ^ (1 / 4 : ℝ) ∧
      coef₂ ≤ (N : ℝ) ^ (7 / 16 : ℝ) ∧
      (4 : ℝ) ^ (j₂ + 2) / coef₂ ≤ (N : ℝ) ^ (1 / 16 : ℝ) ∧
      coef₃ ≤ (N : ℝ) ^ (7 / 16 : ℝ) ∧
      (8 : ℝ) ^ (j₃ + 2) / coef₃ ≤ (N : ℝ) ^ ((α - 1) / 4) ∧
      E₁ N < ε / 4 ∧ E₂ N < ε / 4 ∧ E₃ N < ε / 4 := by
    refine (Filter.eventually_ge_atTop 16).and ?_
    refine (hpow_ge _ 12 hε₁_sub_ε₀_pos).and ?_
    refine (hpow_ge _ 12 (by linarith)).and ?_
    refine (hpow_ge _ 4 (by norm_num)).and ?_
    refine (hpow_ge _ 8 (by norm_num)).and ?_
    refine (hpow_ge _ 4 (by norm_num)).and ?_
    refine (hpow_ge _ 4 hδ₃_sub_pos).and ?_
    refine (hpow_ge _ coef₁ (by norm_num)).and ?_
    refine (hpow_ge _ _ (by norm_num)).and ?_
    refine (hpow_ge _ coef₂ (by norm_num)).and ?_
    refine (hpow_ge _ _ (by norm_num)).and ?_
    refine (hpow_ge _ coef₃ (by norm_num)).and ?_
    refine (hpow_ge _ _ (by positivity)).and ?_
    refine (hE₁_tend.eventually (gt_mem_nhds (by positivity))).and ?_
    exact (hE₂_tend.eventually (gt_mem_nhds (by positivity))).and
      (hE₃_tend.eventually (gt_mem_nhds (by positivity)))
  filter_upwards [hev] with N hN
  obtain ⟨hN16, hN_gap1, hN_gap2, hN_4, hN_8, hN_4s, hN_4d,
    hN_c1u, hN_c1l, hN_c2u, hN_c2l, hN_c3u, hN_c3l, hE1N, hE2N, hE3N⟩ := hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNge1
  have hlog_bd : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ∑ d ∈ Finset.Icc 1 k, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log (N : ℝ) := fun k hk hkN =>
    (sum_inv_le_one_add_log hk).trans (by
      have hkle : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      linarith [Real.log_le_log hkpos hkle])
  set D₁ : ℕ := ⌊(N : ℝ) ^ ε₁⌋₊
  set D₂ : ℕ := ⌊(N : ℝ) ^ (3 / 4 : ℝ)⌋₊
  set Lf : ℕ := ⌊(N : ℝ) ^ ε₀⌋₊
  have hLf_ge1 : 1 ≤ Lf := Nat.le_floor (by simpa using Real.one_le_rpow hNge1 hε₀_pos.le)
  have hLf_pos : (0 : ℝ) < Lf := by exact_mod_cast hLf_ge1
  have hLf_le : (Lf : ℝ) ≤ (N : ℝ) ^ ε₀ := Nat.floor_le (by positivity)
  have hLf_ge_half : (1 / 2 : ℝ) * (N : ℝ) ^ ε₀ ≤ (Lf : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ ε₀)
    have : (1 : ℝ) ≤ (Lf : ℝ) := by exact_mod_cast hLf_ge1
    linarith
  have h3Lf_le : ∀ d : ℕ, D₁ < d → 3 * Lf ≤ d := by
    intro d hd
    have hd_gt : (N : ℝ) ^ ε₁ < (d : ℝ) := by
      have := Nat.lt_floor_add_one ((N : ℝ) ^ ε₁)
      have : (D₁ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hmul : 3 * (Lf : ℝ) ≤ (N : ℝ) ^ ε₁ := by
      calc 3 * (Lf : ℝ) ≤ 12 * (N : ℝ) ^ ε₀ := by linarith [show 0 ≤ (N : ℝ) ^ ε₀ by positivity]
        _ ≤ (N : ℝ) ^ (ε₁ - ε₀) * (N : ℝ) ^ ε₀ := by gcongr
        _ = (N : ℝ) ^ ε₁ := by rw [← Real.rpow_add hNpos, sub_add_cancel]
    exact_mod_cast (by linarith : (3 * Lf : ℝ) ≤ (d : ℝ))
  let R₁ := (Finset.Ioo D N).filter (fun d => d ≤ D₁)
  let R₂ := (Finset.Ioo D N).filter (fun d => D₁ < d ∧ d ≤ D₂)
  let R₃ := (Finset.Ioo D N).filter (fun d => D₂ < d)
  have hsplit : ∑ d ∈ Finset.Ioo D N, (countDiv α d N : ℝ) =
      (∑ d ∈ R₁, (countDiv α d N : ℝ)) +
      (∑ d ∈ R₂, (countDiv α d N : ℝ)) +
      (∑ d ∈ R₃, (countDiv α d N : ℝ)) := by
    have hu : Finset.Ioo D N = R₁ ∪ R₂ ∪ R₃ := by
      ext d; simp only [R₁, R₂, R₃, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h; by_cases h1 : d ≤ D₁
        · exact Or.inl (Or.inl ⟨h, h1⟩)
        · by_cases h2 : d ≤ D₂
          · exact Or.inl (Or.inr ⟨h, by omega, h2⟩)
          · exact Or.inr ⟨h, by omega⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd12 : Disjoint R₁ R₂ := by
      rw [Finset.disjoint_left]; intro d h1 h2; simp only [R₁, R₂, Finset.mem_filter] at h1 h2; omega
    have hd123 : Disjoint (R₁ ∪ R₂) R₃ := by
      rw [Finset.disjoint_left]; intro d h12 h3
      simp only [R₁, R₂, R₃, Finset.mem_union, Finset.mem_filter] at h12 h3
      rcases h12 with ⟨_, hle1⟩ | ⟨_, _, hle2⟩
      · have hD12 : D₁ ≤ D₂ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith))
        omega
      · omega
    rw [hu, Finset.sum_union hd123, Finset.sum_union hd12]
  -- Helper: `L^(j+2) * (2*A)^(β-(j+2))` lower bound when `L ≥ (2*A) / R`
  have hpow_lb : ∀ (j : ℕ) (β : ℝ) (A L R : ℝ), 0 < A → 0 < R →
      (2 * A) / R ≤ L →
      R ^ (-((j + 2 : ℕ) : ℝ)) * (2 * A) ^ β ≤ L ^ (j + 2) * (2 * A) ^ (β - ((j + 2 : ℕ) : ℝ)) := by
    intro j β A L R hA hR hLR
    have h2A : 0 < 2 * A := by linarith
    calc R ^ (-((j + 2 : ℕ) : ℝ)) * (2 * A) ^ β
        = ((2 * A) / R) ^ (j + 2) * (2 * A) ^ (β - ((j + 2 : ℕ) : ℝ)) := by
          rw [div_pow, ← Real.rpow_natCast (2 * A) (j + 2), ← Real.rpow_natCast R (j + 2),
            Real.rpow_neg hR.le,
            show (2 * A) ^ ((j + 2 : ℕ) : ℝ) / R ^ ((j + 2 : ℕ) : ℝ) *
              (2 * A) ^ (β - ((j + 2 : ℕ) : ℝ)) =
              (R ^ ((j + 2 : ℕ) : ℝ))⁻¹ * ((2 * A) ^ ((j + 2 : ℕ) : ℝ) *
                (2 * A) ^ (β - ((j + 2 : ℕ) : ℝ))) by ring,
            ← Real.rpow_add h2A, add_sub_cancel]
      _ ≤ L ^ (j + 2) * (2 * A) ^ (β - ((j + 2 : ℕ) : ℝ)) := by gcongr
  -- RANGE 1: `D < d ≤ D₁`
  have hB1 : (∑ d ∈ R₁, (countDiv α d N : ℝ)) / (N : ℝ) ≤ 12 / (D : ℝ) + E₁ N := by
    set A₁ := ⌊(N : ℝ) ^ (3 / 4 : ℝ)⌋₊
    have hA₁_le : (A₁ : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Nat.floor_le (by positivity)
    have hA₁_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (A₁ : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((N : ℝ) ^ (3 / 4 : ℝ))
      have h2 : (4 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
        hN_4.trans (Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num))
      have h3 : (1 : ℝ) ≤ (A₁ : ℝ) := by
        exact_mod_cast Nat.le_floor (by norm_num; linarith : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ))
      linarith
    have hA₁_2 : 2 ≤ A₁ := by
      exact_mod_cast Nat.le_floor (hN_4.trans (Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num))
        |> fun h => (by norm_num : (2 : ℝ) ≤ 4).trans h)
    have hper : ∀ d ∈ R₁, (countDiv α d N : ℝ) ≤
        12 * (N : ℝ) / (d : ℝ) ^ 2 + 48 * (N : ℝ) ^ (3 / 4 : ℝ) +
          24 * C₁ * ((N : ℝ) / (d : ℝ)) * (2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) := by
      intro d hd
      have hdD : D < d := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hd).1).1
      have hd1 : 1 ≤ d := by omega
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
      have hd_le : (d : ℝ) ≤ (N : ℝ) ^ ε₁ :=
        (by exact_mod_cast (Finset.mem_filter.mp hd).2 : (d : ℝ) ≤ D₁).trans (Nat.floor_le (by positivity))
      rw [countDiv_eq_card_m hα0 hd1]
      set M := (N - 1) / d
      have hM_le : (M : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
        Nat.cast_div_le.trans (by gcongr; exact_mod_cast Nat.sub_le N 1)
      refine (card_fract_lt_le_fejer_cover (Finset.Icc 1 M)
        (fun m => (d : ℝ) ^ (α - 1) * (m : ℝ) ^ α) hd1).trans ?_
      have hmain : (12 / (d : ℝ)) * ((Finset.Icc 1 M).card : ℝ) ≤ 12 * (N : ℝ) / (d : ℝ) ^ 2 := by
        have hc : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by simp [Nat.card_Icc]
        rw [hc]; calc _ ≤ (12 / (d : ℝ)) * ((N : ℝ) / (d : ℝ)) := by gcongr
          _ = 12 * (N : ℝ) / (d : ℝ) ^ 2 := by ring
      have herr : ∀ h ∈ Finset.Ico 1 d,
          ‖∑ m ∈ Finset.Icc 1 M, e ((h : ℝ) * ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α))‖ ≤
            2 * (N : ℝ) ^ (3 / 4 : ℝ) +
              C₁ * ((N : ℝ) / (d : ℝ)) * (2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) := by
        intro h hh
        have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
        have hhlt : h < d := (Finset.mem_Ico.mp hh).2
        by_cases hMlt : M < A₁
        · have htriv : ‖∑ m ∈ Finset.Icc 1 M, e ((h : ℝ) * ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α))‖ ≤ (M : ℝ) :=
            (norm_sum_le _ _).trans (by simp [norm_e, Nat.card_Icc])
          have : (M : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
            (by exact_mod_cast hMlt.le : (M : ℝ) ≤ A₁).trans hA₁_le
          linarith [show 0 ≤ C₁ * ((N : ℝ) / (d : ℝ)) * (2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) by positivity]
        · have hsp : Finset.Icc 1 M = Finset.Icc 1 (A₁ - 1) ∪ Finset.Icc A₁ M := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdj : Disjoint (Finset.Icc 1 (A₁ - 1)) (Finset.Icc A₁ M) := by
            rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          rw [hsp, Finset.sum_union hdj]
          refine (norm_add_le _ _).trans ?_
          have hhead : ‖∑ m ∈ Finset.Icc 1 (A₁ - 1), e ((h : ℝ) * ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α))‖ ≤
              (N : ℝ) ^ (3 / 4 : ℝ) - 1 := by
            refine ((norm_sum_le _ _).trans (by
              simp only [norm_e, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
              exact le_rfl)).trans ?_
            have : ((A₁ - 1 + 1 - 1 : ℕ) : ℝ) = (A₁ : ℝ) - 1 := by
              rw [show A₁ - 1 + 1 - 1 = A₁ - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
            linarith
          set c_hd : ℝ := (h : ℝ) * (d : ℝ) ^ (α - 1)
          have hchd_pos : 0 < c_hd := by positivity
          have hchd_ge1 : 1 ≤ c_hd :=
            one_le_mul_of_one_le_of_one_le (by exact_mod_cast hh1)
              (Real.one_le_rpow (by exact_mod_cast hd1) hαm1_pos.le)
          have hchd_le : c_hd ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
            have hh_le : (h : ℝ) ≤ (d : ℝ) := by exact_mod_cast hhlt.le
            calc c_hd ≤ (d : ℝ) * (d : ℝ) ^ (α - 1) := mul_le_mul_of_nonneg_right hh_le (by positivity)
              _ = (d : ℝ) ^ α := by
                  conv_lhs => arg 1; rw [← Real.rpow_one (d : ℝ)]
                  rw [← Real.rpow_add hd_pos]; congr 1; ring
              _ ≤ ((N : ℝ) ^ ε₁) ^ α := Real.rpow_le_rpow hd_pos.le hd_le hα0.le
              _ = (N : ℝ) ^ (α * ε₁) := by rw [← Real.rpow_mul hNpos.le, mul_comm]
              _ ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1 hαε₁
          have hpeel := peel_rpow_sum j₁ hchd_pos.ne' hα' hj₁_lt (Q := 1) le_rfl (by omega)
            (by omega : A₁ ≤ M)
            (Λ_hi := (N : ℝ) ^ (-(1 / 2 : ℝ))) (Λ_lo := (N : ℝ) ^ (1 / 2 : ℝ))
            (L_min := (N : ℝ) ^ (1 / 2 : ℝ))
            (by positivity) (by positivity) (by positivity)
            (by
              have : 4 * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
                calc 4 * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by gcongr
                  _ = (N : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
              push_cast; linarith)
            (fun A hA1 _ => by
              rw [abs_mul, abs_of_pos hchd_pos, ← hcoef₁_def]
              have h2A : (N : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (A : ℝ) := by
                have := hA₁_ge.trans (Nat.cast_le.mpr hA1); linarith
              have hpA : (2 * (A : ℝ)) ^ (α - ((j₁ + 2 : ℕ) : ℝ)) ≤
                  ((N : ℝ) ^ (3 / 4 : ℝ)) ^ (α - ((j₁ + 2 : ℕ) : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) h2A (by linarith)
              have hpB : ((N : ℝ) ^ (3 / 4 : ℝ)) ^ (α - ((j₁ + 2 : ℕ) : ℝ)) ≤
                  ((N : ℝ) ^ (3 / 4 : ℝ)) ^ (-(1 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hNge1 (by norm_num)) (by linarith)
              calc c_hd * coef₁ * (2 * (A : ℝ)) ^ (α - ((j₁ + 2 : ℕ) : ℝ))
                  ≤ ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) *
                      ((N : ℝ) ^ (3 / 4 : ℝ)) ^ (-(1 : ℝ)) :=
                    mul_le_mul (mul_le_mul hchd_le hN_c1u hc₁.le (by positivity))
                      (hpA.trans hpB) (by positivity) (by positivity)
                _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
                    rw [← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
                    congr 1; norm_num)
            (fun A L hA1 _ hLge _ => by
              rw [abs_mul, abs_of_pos hchd_pos, ← hcoef₁_def]
              have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr (by omega)
              have h2A : (N : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (A : ℝ) := by
                have hA1R : (A₁ : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hA1
                linarith only [hA₁_ge, hA1R]
              have hlb := hpow_lb j₁ α (A : ℝ) (L : ℝ) 4 hApos (by norm_num) (by
                have hLge' : (A : ℝ) / 2 ≤ (L : ℝ) := by
                  simpa only [Nat.cast_one, mul_one] using hLge
                linarith only [hLge'])
              have hc1_lb : (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ coef₁ / (4 : ℝ) ^ (j₁ + 2) := by
                have h := one_div_le_one_div_of_le (by positivity : 0 < (4 : ℝ) ^ (j₁ + 2) / coef₁) hN_c1l
                rw [one_div_div] at h
                rwa [Real.rpow_neg hNpos.le, ← one_div]
              calc (N : ℝ) ^ (1 / 2 : ℝ)
                  = (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ) := by
                    rw [← Real.rpow_add hNpos]; norm_num
                _ ≤ (coef₁ / (4 : ℝ) ^ (j₁ + 2)) * (N : ℝ) ^ (3 / 4 : ℝ) :=
                    mul_le_mul_of_nonneg_right hc1_lb (by positivity)
                _ = coef₁ * ((4 : ℝ) ^ (-((j₁ + 2 : ℕ) : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ)) := by
                    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast]; ring
                _ ≤ c_hd * coef₁ * ((4 : ℝ) ^ (-((j₁ + 2 : ℕ) : ℝ)) * (2 * (A : ℝ)) ^ α) := by
                    refine mul_le_mul (le_mul_of_one_le_left hc₁.le hchd_ge1) ?_ (by positivity) (by positivity)
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    calc (N : ℝ) ^ (3 / 4 : ℝ) ≤ (2 * (A : ℝ)) ^ (1 : ℝ) := by rwa [Real.rpow_one]
                      _ ≤ (2 * (A : ℝ)) ^ α := Real.rpow_le_rpow_of_exponent_le (by
                          have h1N : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hNge1 (by norm_num)
                          linarith only [h1N, h2A]) hα.le
                _ ≤ c_hd * coef₁ * ((L : ℝ) ^ (j₁ + 2) * (2 * (A : ℝ)) ^ (α - ((j₁ + 2 : ℕ) : ℝ))) :=
                    mul_le_mul_of_nonneg_left hlb (by positivity)
                _ = (L : ℝ) ^ (j₁ + 2) * (c_hd * coef₁ * (2 * (A : ℝ)) ^ (α - ((j₁ + 2 : ℕ) : ℝ))) := by ring)
          dsimp only at hpeel; rw [← hC₁_def, ← ha₁_def, ← hb₁_def] at hpeel
          have hsum_eq : ∑ m ∈ Finset.Icc A₁ M, e ((h : ℝ) * ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α)) =
              ∑ m ∈ Finset.Icc A₁ M, e (c_hd * (m : ℝ) ^ α) :=
            Finset.sum_congr rfl fun m _ => by congr 1; ring
          rw [hsum_eq]
          refine (add_le_add hhead hpeel).trans ?_
          have hlen : ((M + 1 - A₁ : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
            have : M + 1 - A₁ ≤ M := by omega
            exact (by exact_mod_cast this : ((M + 1 - A₁ : ℕ) : ℝ) ≤ M).trans hM_le
          have hp1 : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ a₁ = (N : ℝ) ^ (-(a₁ / 2)) := by
            rw [← Real.rpow_mul hNpos.le]; congr 1; ring
          have hp2 : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (-a₁) = (N : ℝ) ^ (-(a₁ / 2)) := by
            rw [← Real.rpow_mul hNpos.le]; congr 1; ring
          have hp3 : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (-b₁) = (N : ℝ) ^ (-(b₁ / 2)) := by
            rw [← Real.rpow_mul hNpos.le]; congr 1; ring
          rw [hp1, hp2, hp3]
          simp only [Nat.cast_one, div_one]
          have hpos : 0 ≤ C₁ * (2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) := by positivity
          have : C₁ * ((M + 1 - A₁ : ℕ) : ℝ) *
              ((N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) ≤
              C₁ * ((N : ℝ) / (d : ℝ)) * (2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) := by
            have hsum_eq' : (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2)) =
                2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2)) := by ring
            rw [hsum_eq']
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hC₁.le) (by positivity)
          linarith only [hhead, hpeel, this, hA₁_le]
      have herr_sum : (24 / (d : ℝ)) *
          ∑ h ∈ Finset.Ico 1 d, ‖∑ m ∈ Finset.Icc 1 M, e ((h : ℝ) * ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α))‖ ≤
          48 * (N : ℝ) ^ (3 / 4 : ℝ) +
            24 * C₁ * ((N : ℝ) / (d : ℝ)) * (2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) := by
        calc _ ≤ (24 / (d : ℝ)) * ∑ _h ∈ Finset.Ico 1 d,
              (2 * (N : ℝ) ^ (3 / 4 : ℝ) +
                C₁ * ((N : ℝ) / (d : ℝ)) * (2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2)))) := by
              gcongr; exact herr _ ‹_›
          _ = (24 / (d : ℝ)) * ((d - 1 : ℕ) : ℝ) *
              (2 * (N : ℝ) ^ (3 / 4 : ℝ) +
                C₁ * ((N : ℝ) / (d : ℝ)) * (2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2)))) := by
              simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
          _ ≤ 24 * (2 * (N : ℝ) ^ (3 / 4 : ℝ) +
                C₁ * ((N : ℝ) / (d : ℝ)) * (2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2)))) := by
              have : (24 / (d : ℝ)) * ((d - 1 : ℕ) : ℝ) ≤ 24 := by
                rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]
                have : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
                linarith only [this]
              gcongr
          _ = _ := by ring
      linarith only [hmain, herr_sum]
    have hsum1 : ∑ d ∈ R₁, (countDiv α d N : ℝ) ≤
        12 * (N : ℝ) / (D : ℝ) + (N : ℝ) * E₁ N := by
      refine (Finset.sum_le_sum hper).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ d ∈ R₁, 12 * (N : ℝ) / (d : ℝ) ^ 2 ≤ 12 * (N : ℝ) / (D : ℝ) := by
        calc _ = 12 * (N : ℝ) * ∑ d ∈ R₁, (1 : ℝ) / (d : ℝ) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
          _ ≤ 12 * (N : ℝ) * ∑ d ∈ Finset.Ioo D N, (1 : ℝ) / (d : ℝ) ^ 2 := by
              gcongr; exact Finset.filter_subset _ _
          _ ≤ 12 * (N : ℝ) * (1 / (D : ℝ)) := by gcongr; exact sum_inv_sq_Ioo_le hD1
          _ = 12 * (N : ℝ) / (D : ℝ) := by ring
      have hs2 : ∑ _d ∈ R₁, 48 * (N : ℝ) ^ (3 / 4 : ℝ) ≤ 48 * (N : ℝ) * (N : ℝ) ^ (-(1 / 16 : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hcard : (R₁.card : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := by
          have hsub : R₁ ⊆ Finset.Icc 1 D₁ := fun d hd => by
            simp only [R₁, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc] at hd ⊢; omega
          calc (R₁.card : ℝ) ≤ (D₁ : ℝ) := by
                have := Finset.card_le_card hsub; simp [Nat.card_Icc] at this; exact_mod_cast this
            _ ≤ (N : ℝ) ^ ε₁ := Nat.floor_le (by positivity)
            _ ≤ (N : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1 hε₁_le16
        have hpow : (N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤
            (N : ℝ) * (N : ℝ) ^ (-(1 / 16 : ℝ)) := by
          rw [← Real.rpow_add hNpos]
          conv_rhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos]
          exact Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
        calc (R₁.card : ℝ) * (48 * (N : ℝ) ^ (3 / 4 : ℝ))
            ≤ (N : ℝ) ^ (1 / 16 : ℝ) * (48 * (N : ℝ) ^ (3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 48 * ((N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) := by ring
          _ ≤ 48 * ((N : ℝ) * (N : ℝ) ^ (-(1 / 16 : ℝ))) := mul_le_mul_of_nonneg_left hpow (by norm_num)
          _ = 48 * (N : ℝ) * (N : ℝ) ^ (-(1 / 16 : ℝ)) := by ring
      have hs3 : ∑ d ∈ R₁, 24 * C₁ * ((N : ℝ) / (d : ℝ)) *
          (2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) ≤
          24 * C₁ * (N : ℝ) * ((2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) * (1 + Real.log (N : ℝ))) := by
        calc _ = 24 * C₁ * (N : ℝ) * (2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) *
              ∑ d ∈ R₁, (1 : ℝ) / (d : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
          _ ≤ 24 * C₁ * (N : ℝ) * (2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) *
              ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
              gcongr; intro d hd; simp only [R₁, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc] at hd ⊢; omega
          _ ≤ _ := by
              have hlb := hlog_bd N (by omega) le_rfl
              have hnn : 0 ≤ 24 * C₁ * (N : ℝ) * (2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) := by positivity
              calc 24 * C₁ * (N : ℝ) * (2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) *
                    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)
                  ≤ 24 * C₁ * (N : ℝ) * (2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) *
                    (1 + Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hlb hnn
                _ = _ := by ring
      have hE1_eq : (N : ℝ) * E₁ N =
          48 * (N : ℝ) * (N : ℝ) ^ (-(1 / 16 : ℝ)) +
          24 * C₁ * (N : ℝ) * ((2 * (N : ℝ) ^ (-(a₁ / 2)) + (N : ℝ) ^ (-(b₁ / 2))) * (1 + Real.log (N : ℝ))) := by
        simp only [E₁]; ring
      linarith only [hs1, hs2, hs3, hE1_eq]
    rw [div_le_iff₀ hNpos]
    have : (12 / (D : ℝ) + E₁ N) * (N : ℝ) = 12 * (N : ℝ) / (D : ℝ) + (N : ℝ) * E₁ N := by ring
    linarith only [hsum1, this]
  -- RANGE 2: `D₁ < d ≤ D₂`
  have hB2 : (∑ d ∈ R₂, (countDiv α d N : ℝ)) / (N : ℝ) ≤ E₂ N := by
    set A₁ := ⌊(N : ℝ) ^ (1 / 8 : ℝ)⌋₊
    have hA₁_le : (A₁ : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
    have hA₁_ge : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) ≤ (A₁ : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 8 : ℝ))
      have h2 : (1 : ℝ) ≤ (A₁ : ℝ) := by
        exact_mod_cast Nat.le_floor (by norm_num; linarith : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ))
      linarith
    have hA₁_2 : 2 ≤ A₁ := Nat.le_floor (by linarith : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ))
    have hper : ∀ d ∈ R₂, (countDiv α d N : ℝ) ≤
        8 * (N : ℝ) ^ (1 - ε₀) / (d : ℝ) + 16 * (N : ℝ) ^ (1 / 8 : ℝ) +
          8 * C₂ * ((N : ℝ) / (d : ℝ)) *
            ((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) := by
      intro d hd
      have hdD1 : D₁ < d := (Finset.mem_filter.mp hd).2.1
      have hdD2 : d ≤ D₂ := (Finset.mem_filter.mp hd).2.2
      have hd1 : 1 ≤ d := by omega
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
      have hd_le : (d : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
        (by exact_mod_cast hdD2 : (d : ℝ) ≤ D₂).trans (Nat.floor_le (by positivity))
      have hinv_le : 1 / (d : ℝ) ≤ 1 / (3 * (Lf : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h3Lf_le d hdD1)
      rw [countDiv_eq_card_m hα0 hd1]
      set M := (N - 1) / d
      have hM_le : (M : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
        Nat.cast_div_le.trans (by gcongr; exact_mod_cast Nat.sub_le N 1)
      refine (card_fract_lt_le_fejer (Finset.Icc 1 M)
        (fun m => (d : ℝ) ^ (α - 1) * (m : ℝ) ^ α) hLf_ge1 hinv_le).trans ?_
      have hmain : (4 / (Lf : ℝ)) * ((Finset.Icc 1 M).card : ℝ) ≤ 8 * (N : ℝ) ^ (1 - ε₀) / (d : ℝ) := by
        have hc : ((Finset.Icc 1 M).card : ℝ) = (M : ℝ) := by simp [Nat.card_Icc]
        rw [hc]
        have h4L : 4 / (Lf : ℝ) ≤ 8 * (N : ℝ) ^ (-ε₀) := by
          calc 4 / (Lf : ℝ) ≤ 4 / ((1 / 2 : ℝ) * (N : ℝ) ^ ε₀) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hLf_ge_half
            _ = 8 * (N : ℝ) ^ (-ε₀) := by rw [Real.rpow_neg hNpos.le]; ring
        calc (4 / (Lf : ℝ)) * (M : ℝ) ≤ (8 * (N : ℝ) ^ (-ε₀)) * ((N : ℝ) / (d : ℝ)) := by gcongr
          _ = 8 * ((N : ℝ) ^ (-ε₀) * (N : ℝ)) / (d : ℝ) := by ring
          _ = 8 * (N : ℝ) ^ (1 - ε₀) / (d : ℝ) := by
              congr 2; conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
              rw [← Real.rpow_add hNpos]; congr 1; ring
      have herr : ∀ h ∈ Finset.Ico 1 Lf,
          ‖∑ m ∈ Finset.Icc 1 M, e ((h : ℝ) * ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α))‖ ≤
            2 * (N : ℝ) ^ (1 / 8 : ℝ) +
              C₂ * ((N : ℝ) / (d : ℝ)) *
                ((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) := by
        intro h hh
        have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
        have hhlt : h < Lf := (Finset.mem_Ico.mp hh).2
        by_cases hMlt : M < A₁
        · have htriv : ‖∑ m ∈ Finset.Icc 1 M, e ((h : ℝ) * ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α))‖ ≤ (M : ℝ) :=
            (norm_sum_le _ _).trans (by simp [norm_e, Nat.card_Icc])
          have : (M : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) :=
            (by exact_mod_cast hMlt.le : (M : ℝ) ≤ A₁).trans hA₁_le
          linarith [show 0 ≤ C₂ * ((N : ℝ) / (d : ℝ)) *
            ((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) by positivity]
        · have hsp : Finset.Icc 1 M = Finset.Icc 1 (A₁ - 1) ∪ Finset.Icc A₁ M := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdj : Disjoint (Finset.Icc 1 (A₁ - 1)) (Finset.Icc A₁ M) := by
            rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          rw [hsp, Finset.sum_union hdj]
          refine (norm_add_le _ _).trans ?_
          have hhead : ‖∑ m ∈ Finset.Icc 1 (A₁ - 1), e ((h : ℝ) * ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α))‖ ≤
              (N : ℝ) ^ (1 / 8 : ℝ) - 1 := by
            refine ((norm_sum_le _ _).trans (by
              simp only [norm_e, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
              exact le_rfl)).trans ?_
            have : ((A₁ - 1 + 1 - 1 : ℕ) : ℝ) = (A₁ : ℝ) - 1 := by
              rw [show A₁ - 1 + 1 - 1 = A₁ - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
            linarith
          set c_hd : ℝ := (h : ℝ) * (d : ℝ) ^ (α - 1)
          have hchd_pos : 0 < c_hd := by positivity
          have hchd_ge1 : 1 ≤ c_hd :=
            one_le_mul_of_one_le_of_one_le (by exact_mod_cast hh1)
              (Real.one_le_rpow (by exact_mod_cast hd1) hαm1_pos.le)
          have hchd_le : c_hd ≤ (N : ℝ) ^ ((1 / 16 : ℝ) + (3 / 4 : ℝ) * (α - 1)) := by
            have hh_le : (h : ℝ) ≤ (N : ℝ) ^ ε₀ := (by exact_mod_cast hhlt.le : (h : ℝ) ≤ Lf).trans hLf_le
            calc c_hd ≤ (N : ℝ) ^ (1 / 16 : ℝ) * ((N : ℝ) ^ (3 / 4 : ℝ)) ^ (α - 1) :=
                  mul_le_mul (hh_le.trans (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith only [hε₀_le32])))
                    (Real.rpow_le_rpow hd_pos.le hd_le hαm1_pos.le) (by positivity) (by positivity)
              _ = (N : ℝ) ^ ((1 / 16 : ℝ) + (3 / 4 : ℝ) * (α - 1)) := by
                  rw [← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
          have hpeel := peel_rpow_sum j₂ hchd_pos.ne' hα' hj₂_lt (Q := 1) le_rfl (by omega)
            (by omega : A₁ ≤ M)
            (Λ_hi := (N : ℝ) ^ (-(1 / 2 : ℝ))) (Λ_lo := (N : ℝ) ^ (1 / 16 : ℝ))
            (L_min := (N : ℝ) ^ (1 / 16 : ℝ))
            (by positivity) (by positivity) (by positivity)
            (by
              have : 4 * (N : ℝ) ^ (1 / 16 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
                calc 4 * (N : ℝ) ^ (1 / 16 : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (1 / 16 : ℝ) :=
                      mul_le_mul_of_nonneg_right hN_4s (by positivity)
                  _ = (N : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
              push_cast; linarith only [hA₁_ge, this])
            (fun A hA1 _ => by
              rw [abs_mul, abs_of_pos hchd_pos, ← hcoef₂_def]
              have h2A : (N : ℝ) ^ (1 / 8 : ℝ) ≤ 2 * (A : ℝ) := by
                have hA1R : (A₁ : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hA1
                linarith only [hA₁_ge, hA1R]
              have hpA : (2 * (A : ℝ)) ^ (α - ((j₂ + 2 : ℕ) : ℝ)) ≤
                  ((N : ℝ) ^ (1 / 8 : ℝ)) ^ (α - ((j₂ + 2 : ℕ) : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) h2A (by linarith only [hj₂_lt])
              have hpB : ((N : ℝ) ^ (1 / 8 : ℝ)) ^ (α - ((j₂ + 2 : ℕ) : ℝ)) ≤
                  (N : ℝ) ^ (-((3 / 4 : ℝ) * (α - 1) + 1)) := by
                rw [← Real.rpow_mul hNpos.le]
                exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith only [hj₂_gap])
              calc c_hd * coef₂ * (2 * (A : ℝ)) ^ (α - ((j₂ + 2 : ℕ) : ℝ))
                  ≤ ((N : ℝ) ^ ((1 / 16 : ℝ) + (3 / 4 : ℝ) * (α - 1)) * (N : ℝ) ^ (7 / 16 : ℝ)) *
                      (N : ℝ) ^ (-((3 / 4 : ℝ) * (α - 1) + 1)) :=
                    mul_le_mul (mul_le_mul hchd_le hN_c2u hc₂.le (by positivity))
                      (hpA.trans hpB) (by positivity) (by positivity)
                _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
                    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring)
            (fun A L hA1 _ hLge _ => by
              rw [abs_mul, abs_of_pos hchd_pos, ← hcoef₂_def]
              have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr (by omega)
              have h2A : (N : ℝ) ^ (1 / 8 : ℝ) ≤ 2 * (A : ℝ) := by
                have hA1R : (A₁ : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hA1
                linarith only [hA₁_ge, hA1R]
              have hlb := hpow_lb j₂ α (A : ℝ) (L : ℝ) 4 hApos (by norm_num) (by
                have hLge' : (A : ℝ) / 2 ≤ (L : ℝ) := by
                  simpa only [Nat.cast_one, mul_one] using hLge
                linarith only [hLge'])
              have hc2_lb : (N : ℝ) ^ (-(1 / 16 : ℝ)) ≤ coef₂ / (4 : ℝ) ^ (j₂ + 2) := by
                have h := one_div_le_one_div_of_le (by positivity : 0 < (4 : ℝ) ^ (j₂ + 2) / coef₂) hN_c2l
                rw [one_div_div] at h
                rwa [Real.rpow_neg hNpos.le, ← one_div]
              calc (N : ℝ) ^ (1 / 16 : ℝ)
                  = (N : ℝ) ^ (-(1 / 16 : ℝ)) * (N : ℝ) ^ (1 / 8 : ℝ) := by
                    rw [← Real.rpow_add hNpos]; norm_num
                _ ≤ (coef₂ / (4 : ℝ) ^ (j₂ + 2)) * (N : ℝ) ^ (1 / 8 : ℝ) :=
                    mul_le_mul_of_nonneg_right hc2_lb (by positivity)
                _ = coef₂ * ((4 : ℝ) ^ (-((j₂ + 2 : ℕ) : ℝ)) * (N : ℝ) ^ (1 / 8 : ℝ)) := by
                    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast]; ring
                _ ≤ c_hd * coef₂ * ((4 : ℝ) ^ (-((j₂ + 2 : ℕ) : ℝ)) * (2 * (A : ℝ)) ^ α) := by
                    refine mul_le_mul (le_mul_of_one_le_left hc₂.le hchd_ge1) ?_ (by positivity) (by positivity)
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    calc (N : ℝ) ^ (1 / 8 : ℝ) ≤ (2 * (A : ℝ)) ^ (1 : ℝ) := by rwa [Real.rpow_one]
                      _ ≤ (2 * (A : ℝ)) ^ α := Real.rpow_le_rpow_of_exponent_le (by
                          have h1N : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hNge1 (by norm_num)
                          linarith only [h1N, h2A]) hα.le
                _ ≤ c_hd * coef₂ * ((L : ℝ) ^ (j₂ + 2) * (2 * (A : ℝ)) ^ (α - ((j₂ + 2 : ℕ) : ℝ))) :=
                    mul_le_mul_of_nonneg_left hlb (by positivity)
                _ = (L : ℝ) ^ (j₂ + 2) * (c_hd * coef₂ * (2 * (A : ℝ)) ^ (α - ((j₂ + 2 : ℕ) : ℝ))) := by ring)
          dsimp only at hpeel; rw [← hC₂_def, ← ha₂_def, ← hb₂_def] at hpeel
          have hsum_eq : ∑ m ∈ Finset.Icc A₁ M, e ((h : ℝ) * ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α)) =
              ∑ m ∈ Finset.Icc A₁ M, e (c_hd * (m : ℝ) ^ α) :=
            Finset.sum_congr rfl fun m _ => by congr 1; ring
          rw [hsum_eq]
          refine (add_le_add hhead hpeel).trans ?_
          have hlen : ((M + 1 - A₁ : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
            (by exact_mod_cast (by omega : M + 1 - A₁ ≤ M) : ((M + 1 - A₁ : ℕ) : ℝ) ≤ M).trans hM_le
          have hp1 : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ a₂ = (N : ℝ) ^ (-(a₂ / 2)) := by
            rw [← Real.rpow_mul hNpos.le]; congr 1; ring
          have hp2 : ((N : ℝ) ^ (1 / 16 : ℝ)) ^ (-a₂) = (N : ℝ) ^ (-(a₂ / 16)) := by
            rw [← Real.rpow_mul hNpos.le]; congr 1; ring
          have hp3 : ((N : ℝ) ^ (1 / 16 : ℝ)) ^ (-b₂) = (N : ℝ) ^ (-(b₂ / 16)) := by
            rw [← Real.rpow_mul hNpos.le]; congr 1; ring
          rw [hp1, hp2, hp3]; simp only [Nat.cast_one, div_one]
          have hpos : 0 ≤ C₂ * ((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) := by positivity
          have hmul : C₂ * ((M + 1 - A₁ : ℕ) : ℝ) *
              ((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) ≤
              C₂ * ((N : ℝ) / (d : ℝ)) *
                ((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hC₂.le) (by positivity)
          linarith only [hhead, hpeel, hmul, hA₁_le]
      have herr_sum : (8 / (Lf : ℝ)) *
          ∑ h ∈ Finset.Ico 1 Lf, ‖∑ m ∈ Finset.Icc 1 M, e ((h : ℝ) * ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α))‖ ≤
          16 * (N : ℝ) ^ (1 / 8 : ℝ) +
            8 * C₂ * ((N : ℝ) / (d : ℝ)) *
              ((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) := by
        calc _ ≤ (8 / (Lf : ℝ)) * ((Lf - 1 : ℕ) : ℝ) *
              (2 * (N : ℝ) ^ (1 / 8 : ℝ) +
                C₂ * ((N : ℝ) / (d : ℝ)) *
                  ((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16)))) := by
              have h1 := Finset.sum_le_sum herr
              simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
              calc _ ≤ (8 / (Lf : ℝ)) * (((Lf - 1 : ℕ) : ℝ) * _) := by gcongr
                _ = _ := by ring
          _ ≤ 8 * (2 * (N : ℝ) ^ (1 / 8 : ℝ) +
                C₂ * ((N : ℝ) / (d : ℝ)) *
                  ((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16)))) := by
              have : (8 / (Lf : ℝ)) * ((Lf - 1 : ℕ) : ℝ) ≤ 8 := by
                rw [div_mul_eq_mul_div, div_le_iff₀ hLf_pos]
                have : ((Lf - 1 : ℕ) : ℝ) ≤ (Lf : ℝ) := by exact_mod_cast Nat.sub_le Lf 1
                linarith
              gcongr
          _ = _ := by ring
      linarith only [hmain, herr_sum]
    have hsum2 : ∑ d ∈ R₂, (countDiv α d N : ℝ) ≤ (N : ℝ) * E₂ N := by
      refine (Finset.sum_le_sum hper).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ d ∈ R₂, 8 * (N : ℝ) ^ (1 - ε₀) / (d : ℝ) ≤
          8 * (N : ℝ) * ((N : ℝ) ^ (-ε₀) * (1 + Real.log (N : ℝ))) := by
        calc _ = 8 * (N : ℝ) ^ (1 - ε₀) * ∑ d ∈ R₂, (1 : ℝ) / (d : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
          _ ≤ 8 * (N : ℝ) ^ (1 - ε₀) * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
              gcongr; intro d hd; simp only [R₂, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc] at hd ⊢; omega
          _ ≤ 8 * (N : ℝ) ^ (1 - ε₀) * (1 + Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (hlog_bd N (by omega) le_rfl) (by positivity)
          _ = _ := by
              have : (N : ℝ) ^ (1 - ε₀) = (N : ℝ) * (N : ℝ) ^ (-ε₀) := by
                conv_rhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
                rw [← Real.rpow_add hNpos]; rfl
              rw [this]; ring
      have hs2 : ∑ _d ∈ R₂, 16 * (N : ℝ) ^ (1 / 8 : ℝ) ≤ 16 * (N : ℝ) * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hcard : (R₂.card : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
          have hsub : R₂ ⊆ Finset.Icc 1 D₂ := fun d hd => by
            simp only [R₂, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc] at hd ⊢; omega
          calc (R₂.card : ℝ) ≤ (D₂ : ℝ) := by
                have := Finset.card_le_card hsub; simp [Nat.card_Icc] at this; exact_mod_cast this
            _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Nat.floor_le (by positivity)
        have hpow : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) = (N : ℝ) * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_add hNpos]
          conv_rhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos]; congr 1; norm_num
        calc (R₂.card : ℝ) * (16 * (N : ℝ) ^ (1 / 8 : ℝ))
            ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (16 * (N : ℝ) ^ (1 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 16 * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) := by ring
          _ = 16 * (N : ℝ) * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [hpow]; ring
      have hs3 : ∑ d ∈ R₂, 8 * C₂ * ((N : ℝ) / (d : ℝ)) *
          ((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) ≤
          8 * C₂ * (N : ℝ) * (((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) *
            (1 + Real.log (N : ℝ))) := by
        calc _ = 8 * C₂ * (N : ℝ) *
              ((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) *
              ∑ d ∈ R₂, (1 : ℝ) / (d : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
          _ ≤ 8 * C₂ * (N : ℝ) *
              ((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) *
              ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
              gcongr; intro d hd; simp only [R₂, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc] at hd ⊢; omega
          _ ≤ _ := by
              have hlb := hlog_bd N (by omega) le_rfl
              have hnn : 0 ≤ 8 * C₂ * (N : ℝ) *
                ((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) := by positivity
              calc 8 * C₂ * (N : ℝ) *
                    ((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) *
                    ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)
                  ≤ 8 * C₂ * (N : ℝ) *
                    ((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) *
                    (1 + Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hlb hnn
                _ = _ := by ring
      have hE2_eq : (N : ℝ) * E₂ N =
          8 * (N : ℝ) * ((N : ℝ) ^ (-ε₀) * (1 + Real.log (N : ℝ))) +
          16 * (N : ℝ) * (N : ℝ) ^ (-(1 / 8 : ℝ)) +
          8 * C₂ * (N : ℝ) * (((N : ℝ) ^ (-(a₂ / 2)) + (N : ℝ) ^ (-(a₂ / 16)) + (N : ℝ) ^ (-(b₂ / 16))) *
            (1 + Real.log (N : ℝ))) := by simp only [E₂]; ring
      linarith only [hs1, hs2, hs3, hE2_eq]
    rw [div_le_iff₀ hNpos]; linarith only [hsum2]
  -- RANGE 3: `D₂ < d < N` (swap sum to `1 ≤ m ≤ ⌊N^(1/4)⌋₊`)
  have hB3 : (∑ d ∈ R₃, (countDiv α d N : ℝ)) / (N : ℝ) ≤ E₃ N := by
    set A₁ : ℕ := D₂ + 1
    set Mmax : ℕ := ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊
    set Q : ℕ := ⌈(N : ℝ) ^ δ₃⌉₊
    have hQ_ge1 : 1 ≤ Q := Nat.ceil_pos.mpr (by positivity : (0 : ℝ) < (N : ℝ) ^ δ₃)
    have hQ_ge : (N : ℝ) ^ δ₃ ≤ (Q : ℝ) := Nat.le_ceil _
    have hQ_le : (Q : ℝ) ≤ 2 * (N : ℝ) ^ δ₃ := by
      have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ (N : ℝ) ^ δ₃)
      have h2 := Real.one_le_rpow hNge1 hδ₃_pos.le
      linarith only [h1, h2]
    have hA₁_ge : (N : ℝ) ^ (3 / 4 : ℝ) < (A₁ : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((N : ℝ) ^ (3 / 4 : ℝ))
      change (N : ℝ) ^ (3 / 4 : ℝ) < ((D₂ + 1 : ℕ) : ℝ)
      push_cast; linarith only [h1]
    have hA₁_le : (A₁ : ℝ) ≤ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 := Nat.floor_le (by positivity : 0 ≤ (N : ℝ) ^ (3 / 4 : ℝ))
      have h2 := Real.one_le_rpow hNge1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
      change ((D₂ + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (3 / 4 : ℝ)
      push_cast; linarith only [h1, h2]
    have h2Q_le_A1 : 2 * Q ≤ A₁ := by
      have h : 4 * (N : ℝ) ^ δ₃ ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
        calc 4 * (N : ℝ) ^ δ₃ ≤ (N : ℝ) ^ ((3 / 16 : ℝ) - δ₃) * (N : ℝ) ^ δ₃ :=
              mul_le_mul_of_nonneg_right hN_4d (by positivity)
          _ = (N : ℝ) ^ (3 / 16 : ℝ) := by rw [← Real.rpow_add hNpos, sub_add_cancel]
          _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
      exact_mod_cast (by linarith only [hQ_le, h, hA₁_ge] : (2 * Q : ℝ) ≤ (A₁ : ℝ))
    have hswap : ∑ d ∈ R₃, countDiv α d N ≤
        ∑ m ∈ Finset.Icc 1 Mmax,
          ((Finset.Icc A₁ ((N - 1) / m)).filter
            (fun d : ℕ => Int.fract ((m : ℝ) ^ α * (d : ℝ) ^ (α - 1)) < 1 / (3 * (Lf : ℝ)))).card := by
      have hterm : ∀ d ∈ R₃, countDiv α d N ≤
          ∑ m ∈ Finset.Icc 1 Mmax,
            if d ≤ (N - 1) / m ∧ Int.fract ((m : ℝ) ^ α * (d : ℝ) ^ (α - 1)) < 1 / (3 * (Lf : ℝ))
            then 1 else 0 := by
        intro d hd
        have hdD2 : D₂ < d := (Finset.mem_filter.mp hd).2
        have hd1 : 1 ≤ d := by omega
        have hd_gt : (N : ℝ) ^ (3 / 4 : ℝ) < (d : ℝ) := hA₁_ge.trans_le (Nat.cast_le.mpr hdD2)
        have h3Lfd : 3 * Lf ≤ d := by
          have hmul : 3 * (Lf : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
            calc 3 * (Lf : ℝ) ≤ 12 * (N : ℝ) ^ ε₀ := by linarith only [hLf_le, show 0 ≤ (N : ℝ) ^ ε₀ by positivity]
              _ ≤ (N : ℝ) ^ ((3 / 4 : ℝ) - ε₀) * (N : ℝ) ^ ε₀ :=
                  mul_le_mul_of_nonneg_right hN_gap2 (by positivity)
              _ = (N : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hNpos, sub_add_cancel]
          exact_mod_cast (by linarith only [hmul, hd_gt] : (3 * Lf : ℝ) ≤ (d : ℝ))
        unfold countDiv
        rw [Finset.sum_boole]
        refine Finset.card_le_card_of_injOn (· / d) ?_ ?_
        · intro n hn
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
          obtain ⟨⟨hn1, hnN⟩, ⟨m, rfl⟩, hfl⟩ := hn
          have hm1 : 1 ≤ m := by rcases m with _ | m; simp at hn1; omega
          have hm_le : m ≤ Mmax := by
            refine Nat.le_floor ?_
            have hmul : (m : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) := by
              have h1 : (m : ℝ) * (d : ℝ) ≤ (N : ℝ) := by
                have : d * m ≤ N := hnN.le; rw [mul_comm] at this; exact_mod_cast this
              exact (mul_le_mul_of_nonneg_left hd_gt.le (Nat.cast_nonneg m)).trans h1
            have hpow : (N : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hNpos]; norm_num
            exact le_of_mul_le_mul_right (hpow ▸ hmul) (by positivity : (0 : ℝ) < (N : ℝ) ^ (3 / 4 : ℝ))
          have hd_le_m : d ≤ (N - 1) / m :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have hfr : Int.fract ((m : ℝ) ^ α * (d : ℝ) ^ (α - 1)) < 1 / (3 * (Lf : ℝ)) := by
            have h1 := (dvd_floor_rpow_iff_fract hα0 hd1).mp hfl
            rw [mul_comm] at h1
            exact h1.trans_le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h3Lfd))
          rw [Nat.mul_div_right m (by omega)]
          exact ⟨⟨hm1, hm_le⟩, hd_le_m, hfr⟩
        · intro n₁ h1 n₂ h2 heq
          simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
          obtain ⟨m₁, rfl⟩ := h1.2.1; obtain ⟨m₂, rfl⟩ := h2.2.1
          have hd_pos_n : 0 < d := by
            have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hd).1).1; omega
          dsimp only at heq
          rw [Nat.mul_div_right m₁ hd_pos_n, Nat.mul_div_right m₂ hd_pos_n] at heq
          rw [heq]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [Finset.sum_boole]
      refine Finset.card_le_card fun d hd => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      have hdD2 : D₂ < d := (Finset.mem_filter.mp hd.1).2
      exact ⟨⟨by omega, hd.2.1⟩, hd.2.2⟩
    have hper_m : ∀ m ∈ Finset.Icc 1 Mmax,
        (((Finset.Icc A₁ ((N - 1) / m)).filter
          (fun d : ℕ => Int.fract ((m : ℝ) ^ α * (d : ℝ) ^ (α - 1)) < 1 / (3 * (Lf : ℝ)))).card : ℝ) ≤
        8 * (N : ℝ) ^ (1 - ε₀) / (m : ℝ) + 24 * (N : ℝ) ^ ((3 / 4 : ℝ) - δ₃) +
          8 * C₃ * ((N : ℝ) / (m : ℝ)) *
            ((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2))) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_le : (m : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
        (by exact_mod_cast (Finset.mem_Icc.mp hm).2 : (m : ℝ) ≤ Mmax).trans (Nat.floor_le (by positivity))
      set M := (N - 1) / m
      have hM_le : (M : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
        Nat.cast_div_le.trans (by gcongr; exact_mod_cast Nat.sub_le N 1)
      refine (card_fract_lt_le_fejer (Finset.Icc A₁ M)
        (fun d => (m : ℝ) ^ α * (d : ℝ) ^ (α - 1)) hLf_ge1 le_rfl).trans ?_
      have hmain : (4 / (Lf : ℝ)) * ((Finset.Icc A₁ M).card : ℝ) ≤ 8 * (N : ℝ) ^ (1 - ε₀) / (m : ℝ) := by
        have hc : ((Finset.Icc A₁ M).card : ℝ) ≤ (M : ℝ) := by
          have hA1_pos : 1 ≤ A₁ := Nat.succ_pos D₂
          rw [Nat.card_Icc]
          exact Nat.cast_le.mpr (Nat.sub_le_of_le_add (Nat.add_le_add_left hA1_pos M))
        have h4L : 4 / (Lf : ℝ) ≤ 8 * (N : ℝ) ^ (-ε₀) := by
          calc 4 / (Lf : ℝ) ≤ 4 / ((1 / 2 : ℝ) * (N : ℝ) ^ ε₀) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hLf_ge_half
            _ = 8 * (N : ℝ) ^ (-ε₀) := by rw [Real.rpow_neg hNpos.le]; ring
        calc (4 / (Lf : ℝ)) * ((Finset.Icc A₁ M).card : ℝ)
            ≤ (8 * (N : ℝ) ^ (-ε₀)) * ((N : ℝ) / (m : ℝ)) := by gcongr; exact hc.trans hM_le
          _ = 8 * (N : ℝ) ^ (1 - ε₀) / (m : ℝ) := by
              rw [show 8 * (N : ℝ) ^ (-ε₀) * ((N : ℝ) / (m : ℝ)) =
                8 * ((N : ℝ) ^ (-ε₀) * (N : ℝ)) / (m : ℝ) by ring]
              congr 2; conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
              rw [← Real.rpow_add hNpos]; congr 1; ring
      have herr : ∀ h ∈ Finset.Ico 1 Lf,
          ‖∑ d ∈ Finset.Icc A₁ M, e ((h : ℝ) * ((m : ℝ) ^ α * (d : ℝ) ^ (α - 1)))‖ ≤
            3 * (N : ℝ) ^ ((3 / 4 : ℝ) - δ₃) +
              C₃ * ((N : ℝ) / (m : ℝ)) *
                ((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2))) := by
        intro h hh
        have hh1 : 1 ≤ h := (Finset.mem_Ico.mp hh).1
        have hhlt : h < Lf := (Finset.mem_Ico.mp hh).2
        by_cases hA1M : M < A₁
        · have : Finset.Icc A₁ M = ∅ := Finset.Icc_eq_empty (by omega)
          rw [this]; simp; positivity
        · set c_hm : ℝ := (h : ℝ) * (m : ℝ) ^ α
          have hchm_pos : 0 < c_hm := by positivity
          have hchm_ge1 : 1 ≤ c_hm :=
            one_le_mul_of_one_le_of_one_le (by exact_mod_cast hh1)
              (Real.one_le_rpow (by exact_mod_cast hm1) hα0.le)
          have hchm_le : c_hm ≤ (N : ℝ) ^ ((1 / 16 : ℝ) + α / 4) := by
            have hh_le : (h : ℝ) ≤ (N : ℝ) ^ ε₀ := (by exact_mod_cast hhlt.le : (h : ℝ) ≤ Lf).trans hLf_le
            calc c_hm ≤ (N : ℝ) ^ (1 / 16 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ)) ^ α :=
                  mul_le_mul (hh_le.trans (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith only [hε₀_le32])))
                    (Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le hα0.le) (by positivity) (by positivity)
              _ = (N : ℝ) ^ ((1 / 16 : ℝ) + α / 4) := by
                  rw [← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]; congr 1; ring
          have hpeel := peel_rpow_sum j₃ hchm_pos.ne' hαm1_nonint hj₃_lt (Q := Q) hQ_ge1 h2Q_le_A1
            (by omega : A₁ ≤ M)
            (Λ_hi := (N : ℝ) ^ (-(1 / 2 : ℝ))) (Λ_lo := (N : ℝ) ^ ((α - 1) / 4))
            (L_min := (N : ℝ) ^ (1 / 2 : ℝ))
            (by positivity) (by positivity) (by positivity)
            (by
              have h1 : 4 * (N : ℝ) ^ δ₃ * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
                calc 4 * (N : ℝ) ^ δ₃ * (N : ℝ) ^ (1 / 2 : ℝ)
                    ≤ (N : ℝ) ^ ((3 / 16 : ℝ) - δ₃) * (N : ℝ) ^ δ₃ * (N : ℝ) ^ (1 / 2 : ℝ) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_4d (by positivity)) (by positivity)
                  _ = (N : ℝ) ^ (11 / 16 : ℝ) := by
                      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
                  _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
              rw [le_div_iff₀ (by positivity)]
              calc (N : ℝ) ^ (1 / 2 : ℝ) * (2 * (Q : ℝ))
                  ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (2 * (2 * (N : ℝ) ^ δ₃)) :=
                    mul_le_mul_of_nonneg_left (by linarith only [hQ_le]) (by positivity)
                _ = 4 * (N : ℝ) ^ δ₃ * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
                _ ≤ (A₁ : ℝ) := h1.trans hA₁_ge.le)
            (fun A hA1 _ => by
              rw [abs_mul, abs_of_pos hchm_pos, ← hcoef₃_def]
              have h2A : (N : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (A : ℝ) := by
                have hA1R : (A₁ : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hA1
                linarith only [hA₁_ge, hA1R]
              have hpA : (2 * (A : ℝ)) ^ ((α - 1) - ((j₃ + 2 : ℕ) : ℝ)) ≤
                  ((N : ℝ) ^ (3 / 4 : ℝ)) ^ ((α - 1) - ((j₃ + 2 : ℕ) : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) h2A (by linarith only [hj₃_lt])
              have hpB : ((N : ℝ) ^ (3 / 4 : ℝ)) ^ ((α - 1) - ((j₃ + 2 : ℕ) : ℝ)) ≤
                  (N : ℝ) ^ (-(α + 1)) := by
                rw [← Real.rpow_mul hNpos.le]
                exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith only [hj₃_gap])
              calc c_hm * coef₃ * (2 * (A : ℝ)) ^ ((α - 1) - ((j₃ + 2 : ℕ) : ℝ))
                  ≤ ((N : ℝ) ^ ((1 / 16 : ℝ) + α / 4) * (N : ℝ) ^ (7 / 16 : ℝ)) *
                      (N : ℝ) ^ (-(α + 1)) :=
                    mul_le_mul (mul_le_mul hchm_le hN_c3u hc₃.le (by positivity))
                      (hpA.trans hpB) (by positivity) (by positivity)
                _ = (N : ℝ) ^ ((1 / 2 : ℝ) - (3 / 4 : ℝ) * α - 1) := by
                    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
                _ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
                    Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith only [hα0]))
            (fun A L hA1 _ hLge _ => by
              rw [abs_mul, abs_of_pos hchm_pos, ← hcoef₃_def]
              have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr (by omega)
              have h2A : (N : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (A : ℝ) := by
                have hA1R : (A₁ : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hA1
                linarith only [hA₁_ge, hA1R]
              have hR_le : 4 * (Q : ℝ) ≤ 8 * (N : ℝ) ^ δ₃ := by linarith only [hQ_le]
              have hLR : (2 * (A : ℝ)) / (8 * (N : ℝ) ^ δ₃) ≤ (L : ℝ) := by
                calc (2 * (A : ℝ)) / (8 * (N : ℝ) ^ δ₃)
                    ≤ (2 * (A : ℝ)) / (4 * (Q : ℝ)) :=
                      div_le_div_of_nonneg_left (by positivity) (by positivity) hR_le
                  _ = (A : ℝ) / (2 * (Q : ℝ)) := by ring
                  _ ≤ (L : ℝ) := hLge
              have hlb := hpow_lb j₃ (α - 1) (A : ℝ) (L : ℝ) (8 * (N : ℝ) ^ δ₃)
                hApos (by positivity) hLR
              have hRpow : (8 : ℝ) ^ (-((j₃ + 2 : ℕ) : ℝ)) * (N : ℝ) ^ (-((α - 1) / 4)) ≤
                  (8 * (N : ℝ) ^ δ₃) ^ (-((j₃ + 2 : ℕ) : ℝ)) := by
                rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (by positivity),
                  ← Real.rpow_mul hNpos.le]
                exact mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith only [hδ₃_mul])) (by positivity)
              have hc3_lb : (N : ℝ) ^ (-((α - 1) / 4)) ≤ coef₃ / (8 : ℝ) ^ (j₃ + 2) := by
                have h := one_div_le_one_div_of_le (by positivity : 0 < (8 : ℝ) ^ (j₃ + 2) / coef₃) hN_c3l
                rw [one_div_div] at h
                rwa [Real.rpow_neg hNpos.le, ← one_div]
              calc (N : ℝ) ^ ((α - 1) / 4)
                  = (N : ℝ) ^ (-((α - 1) / 4)) * (N : ℝ) ^ ((α - 1) / 2) := by
                    rw [← Real.rpow_add hNpos]; congr 1; ring
                _ ≤ (coef₃ / (8 : ℝ) ^ (j₃ + 2)) * (N : ℝ) ^ ((α - 1) / 2) :=
                    mul_le_mul_of_nonneg_right hc3_lb (by positivity)
                _ = coef₃ * ((8 : ℝ) ^ (-((j₃ + 2 : ℕ) : ℝ)) * (N : ℝ) ^ ((α - 1) / 2)) := by
                    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), Real.rpow_natCast]; ring
                _ ≤ c_hm * coef₃ * ((8 * (N : ℝ) ^ δ₃) ^ (-((j₃ + 2 : ℕ) : ℝ)) * (2 * (A : ℝ)) ^ (α - 1)) := by
                    have hA_lb : (N : ℝ) ^ ((3 / 4 : ℝ) * (α - 1)) ≤ (2 * (A : ℝ)) ^ (α - 1) := by
                      rw [Real.rpow_mul hNpos.le]
                      exact Real.rpow_le_rpow (by positivity) h2A hαm1_pos.le
                    have hN_lb : (N : ℝ) ^ (-((α - 1) / 4)) * (N : ℝ) ^ ((3 / 4 : ℝ) * (α - 1)) =
                        (N : ℝ) ^ ((α - 1) / 2) := by
                      rw [← Real.rpow_add hNpos]; congr 1; ring
                    have hprod : (8 : ℝ) ^ (-((j₃ + 2 : ℕ) : ℝ)) * (N : ℝ) ^ ((α - 1) / 2) ≤
                        (8 * (N : ℝ) ^ δ₃) ^ (-((j₃ + 2 : ℕ) : ℝ)) * (2 * (A : ℝ)) ^ (α - 1) := by
                      calc (8 : ℝ) ^ (-((j₃ + 2 : ℕ) : ℝ)) * (N : ℝ) ^ ((α - 1) / 2)
                          = ((8 : ℝ) ^ (-((j₃ + 2 : ℕ) : ℝ)) * (N : ℝ) ^ (-((α - 1) / 4))) *
                              (N : ℝ) ^ ((3 / 4 : ℝ) * (α - 1)) := by rw [← hN_lb]; ring
                        _ ≤ (8 * (N : ℝ) ^ δ₃) ^ (-((j₃ + 2 : ℕ) : ℝ)) * (2 * (A : ℝ)) ^ (α - 1) :=
                            mul_le_mul hRpow hA_lb (by positivity) (by positivity)
                    exact mul_le_mul (le_mul_of_one_le_left hc₃.le hchm_ge1) hprod (by positivity) (by positivity)
                _ ≤ c_hm * coef₃ * ((L : ℝ) ^ (j₃ + 2) * (2 * (A : ℝ)) ^ ((α - 1) - ((j₃ + 2 : ℕ) : ℝ))) :=
                    mul_le_mul_of_nonneg_left hlb (by positivity)
                _ = (L : ℝ) ^ (j₃ + 2) * (c_hm * coef₃ * (2 * (A : ℝ)) ^ ((α - 1) - ((j₃ + 2 : ℕ) : ℝ))) := by ring)
          dsimp only at hpeel; rw [← hC₃_def, ← ha₃_def, ← hb₃_def] at hpeel
          have hsum_eq : ∑ d ∈ Finset.Icc A₁ M, e ((h : ℝ) * ((m : ℝ) ^ α * (d : ℝ) ^ (α - 1))) =
              ∑ d ∈ Finset.Icc A₁ M, e (c_hm * (d : ℝ) ^ (α - 1)) :=
            Finset.sum_congr rfl fun d _ => by congr 1; ring
          rw [hsum_eq]
          refine hpeel.trans ?_
          have hleft_bd : (A₁ : ℝ) / (Q : ℝ) + 1 ≤ 3 * (N : ℝ) ^ ((3 / 4 : ℝ) - δ₃) := by
            have h1 : (A₁ : ℝ) / (Q : ℝ) ≤ 2 * (N : ℝ) ^ ((3 / 4 : ℝ) - δ₃) := by
              calc (A₁ : ℝ) / (Q : ℝ) ≤ (2 * (N : ℝ) ^ (3 / 4 : ℝ)) / (N : ℝ) ^ δ₃ :=
                    div_le_div₀ (by positivity) hA₁_le (by positivity) hQ_ge
                _ = 2 * (N : ℝ) ^ ((3 / 4 : ℝ) - δ₃) := by
                    rw [mul_div_assoc, ← Real.rpow_sub hNpos]
            have h2 : (1 : ℝ) ≤ (N : ℝ) ^ ((3 / 4 : ℝ) - δ₃) := Real.one_le_rpow hNge1 (by linarith only [hδ₃_16])
            linarith only [h1, h2]
          have hlen : ((M + 1 - A₁ : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
            (by exact_mod_cast (by omega : M + 1 - A₁ ≤ M) : ((M + 1 - A₁ : ℕ) : ℝ) ≤ M).trans hM_le
          have hp1 : ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ a₃ = (N : ℝ) ^ (-(a₃ / 2)) := by
            rw [← Real.rpow_mul hNpos.le]; congr 1; ring
          have hp2 : ((N : ℝ) ^ ((α - 1) / 4)) ^ (-a₃) = (N : ℝ) ^ (-((α - 1) / 4 * a₃)) := by
            rw [← Real.rpow_mul hNpos.le]; congr 1; ring
          have hp3 : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (-b₃) = (N : ℝ) ^ (-(b₃ / 2)) := by
            rw [← Real.rpow_mul hNpos.le]; congr 1; ring
          rw [hp1, hp2, hp3]
          have hpos : 0 ≤ C₃ * ((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2))) := by positivity
          have hmul : C₃ * ((M + 1 - A₁ : ℕ) : ℝ) *
              ((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2))) ≤
              C₃ * ((N : ℝ) / (m : ℝ)) *
                ((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hC₃.le) (by positivity)
          linarith only [hleft_bd, hpeel, hmul]
      have herr_sum : (8 / (Lf : ℝ)) *
          ∑ h ∈ Finset.Ico 1 Lf, ‖∑ d ∈ Finset.Icc A₁ M, e ((h : ℝ) * ((m : ℝ) ^ α * (d : ℝ) ^ (α - 1)))‖ ≤
          24 * (N : ℝ) ^ ((3 / 4 : ℝ) - δ₃) +
            8 * C₃ * ((N : ℝ) / (m : ℝ)) *
              ((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2))) := by
        calc _ ≤ (8 / (Lf : ℝ)) * ((Lf - 1 : ℕ) : ℝ) *
              (3 * (N : ℝ) ^ ((3 / 4 : ℝ) - δ₃) +
                C₃ * ((N : ℝ) / (m : ℝ)) *
                  ((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2)))) := by
              have h1 := Finset.sum_le_sum herr
              simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
              calc _ ≤ (8 / (Lf : ℝ)) * (((Lf - 1 : ℕ) : ℝ) * _) := by gcongr
                _ = _ := by ring
          _ ≤ 8 * (3 * (N : ℝ) ^ ((3 / 4 : ℝ) - δ₃) +
                C₃ * ((N : ℝ) / (m : ℝ)) *
                  ((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2)))) := by
              have : (8 / (Lf : ℝ)) * ((Lf - 1 : ℕ) : ℝ) ≤ 8 := by
                rw [div_mul_eq_mul_div, div_le_iff₀ hLf_pos]
                have : ((Lf - 1 : ℕ) : ℝ) ≤ (Lf : ℝ) := by exact_mod_cast Nat.sub_le Lf 1
                linarith
              gcongr
          _ = _ := by ring
      linarith only [hmain, herr_sum]
    have hsum3 : ∑ d ∈ R₃, (countDiv α d N : ℝ) ≤ (N : ℝ) * E₃ N := by
      have hswapR : ∑ d ∈ R₃, (countDiv α d N : ℝ) ≤
          ∑ m ∈ Finset.Icc 1 Mmax,
            (((Finset.Icc A₁ ((N - 1) / m)).filter
              (fun d : ℕ => Int.fract ((m : ℝ) ^ α * (d : ℝ) ^ (α - 1)) < 1 / (3 * (Lf : ℝ)))).card : ℝ) := by
        exact_mod_cast hswap
      refine hswapR.trans ((Finset.sum_le_sum hper_m).trans ?_)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hMmax_leN : Mmax ≤ N := by
        have : (Mmax : ℝ) ≤ (N : ℝ) :=
          (Nat.floor_le (by positivity)).trans
            ((Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
        exact_mod_cast this
      have hs1 : ∑ m ∈ Finset.Icc 1 Mmax, 8 * (N : ℝ) ^ (1 - ε₀) / (m : ℝ) ≤
          8 * (N : ℝ) * ((N : ℝ) ^ (-ε₀) * (1 + Real.log (N : ℝ))) := by
        calc _ = 8 * (N : ℝ) ^ (1 - ε₀) * ∑ m ∈ Finset.Icc 1 Mmax, (1 : ℝ) / (m : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
          _ ≤ 8 * (N : ℝ) ^ (1 - ε₀) * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (fun m hm => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hMmax_leN⟩)
                (fun _ _ _ => by positivity)) (by positivity)
          _ ≤ 8 * (N : ℝ) ^ (1 - ε₀) * (1 + Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (hlog_bd N (by omega) le_rfl) (by positivity)
          _ = _ := by
              have : (N : ℝ) ^ (1 - ε₀) = (N : ℝ) * (N : ℝ) ^ (-ε₀) := by
                conv_rhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
                rw [← Real.rpow_add hNpos]; rfl
              rw [this]; ring
      have hs2 : ∑ _m ∈ Finset.Icc 1 Mmax, 24 * (N : ℝ) ^ ((3 / 4 : ℝ) - δ₃) ≤
          24 * (N : ℝ) * (N : ℝ) ^ (-δ₃) := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        have hM_le : (Mmax : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
        have hpow : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ ((3 / 4 : ℝ) - δ₃) = (N : ℝ) * (N : ℝ) ^ (-δ₃) := by
          rw [← Real.rpow_add hNpos]
          conv_rhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos]; congr 1; ring
        calc (Mmax : ℝ) * (24 * (N : ℝ) ^ ((3 / 4 : ℝ) - δ₃))
            ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (24 * (N : ℝ) ^ ((3 / 4 : ℝ) - δ₃)) :=
              mul_le_mul_of_nonneg_right hM_le (by positivity)
          _ = 24 * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ ((3 / 4 : ℝ) - δ₃)) := by ring
          _ = 24 * (N : ℝ) * (N : ℝ) ^ (-δ₃) := by rw [hpow]; ring
      have hs3 : ∑ m ∈ Finset.Icc 1 Mmax, 8 * C₃ * ((N : ℝ) / (m : ℝ)) *
          ((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2))) ≤
          8 * C₃ * (N : ℝ) * (((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2))) *
            (1 + Real.log (N : ℝ))) := by
        calc _ = 8 * C₃ * (N : ℝ) *
              ((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2))) *
              ∑ m ∈ Finset.Icc 1 Mmax, (1 : ℝ) / (m : ℝ) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
          _ ≤ 8 * C₃ * (N : ℝ) *
              ((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2))) *
              ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (fun m hm => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hMmax_leN⟩)
                (fun _ _ _ => by positivity)) (by positivity)
          _ ≤ _ := by
              have hlb := hlog_bd N (by omega) le_rfl
              have hnn : 0 ≤ 8 * C₃ * (N : ℝ) *
                ((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2))) := by positivity
              calc 8 * C₃ * (N : ℝ) *
                    ((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2))) *
                    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)
                  ≤ 8 * C₃ * (N : ℝ) *
                    ((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2))) *
                    (1 + Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hlb hnn
                _ = _ := by ring
      have hE3_eq : (N : ℝ) * E₃ N =
          8 * (N : ℝ) * ((N : ℝ) ^ (-ε₀) * (1 + Real.log (N : ℝ))) +
          24 * (N : ℝ) * (N : ℝ) ^ (-δ₃) +
          8 * C₃ * (N : ℝ) * (((N : ℝ) ^ (-(a₃ / 2)) + (N : ℝ) ^ (-((α - 1) / 4 * a₃)) + (N : ℝ) ^ (-(b₃ / 2))) *
            (1 + Real.log (N : ℝ))) := by simp only [E₃]; ring
      linarith only [hs1, hs2, hs3, hE3_eq]
    rw [div_le_iff₀ hNpos]; linarith only [hsum3]
  -- Sum all three ranges!
  rw [hsplit, add_div, add_div]
  linarith only [hB1, hB2, hB3, h12D, hE1N, hE2N, hE3N]

/-- Unified tail bound for all non-integer `α > 0`. -/
lemma lemma_tail {α : ℝ} (hα : 0 < α) (hα' : α ∉ Set.range ((↑) : ℤ → ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ᶠ N : ℕ in atTop,
      (∑ d ∈ Finset.Ioo D N, (countDiv α d N : ℝ)) / (N : ℝ) < ε := by
  by_cases hlt : α < 1
  · exact lemma_tail_lt_one hα hlt hε
  · have hgt : 1 < α := lt_of_le_of_ne (not_lt.mp hlt) fun heq => hα' ⟨1, by simpa using heq⟩
    exact lemma_tail_gt_one hgt hα' hε

end JSP000954
