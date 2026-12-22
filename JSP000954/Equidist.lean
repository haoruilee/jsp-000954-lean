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
# Equidistribution of `c * m ^ α` mod 1 (Lemma 1)

For every `c > 0` and non-integer `α > 0`, and every integer `d ≥ 1`, the sequence
`m ↦ c * m ^ α` satisfies
`lim_{M → ∞} #{1 ≤ m ≤ M | fract (c * m ^ α) < 1 / d} / M = 1 / d`.

Proved cleanly via:
1. Dyadic exponential-sum decay `∑_{m=1}^M e(c * m ^ α) = o(M)` from `rpow_exp_sum_bound`.
2. Explicit continuous 1-periodic trapezoid functions with exact `O(1/h^2)` Fourier coefficients
   and `hasSum_fourier_series_of_summable` from Mathlib.
-/

namespace JSP000954

open Finset Filter Set MeasureTheory
open scoped Topology BigOperators

/-- Dyadic sum decomposition of `Ico 1 (M + 1)` into powers of 2. -/
lemma norm_sum_rpow_tendsto_zero {c β : ℝ} (hc : c ≠ 0) (hβpos : 0 < β)
    (hβ : β ∉ Set.range ((↑) : ℤ → ℝ)) :
    Tendsto (fun M : ℕ => ‖∑ m ∈ Finset.Icc 1 M, e (c * (m : ℝ) ^ β)‖ / (M : ℝ))
      atTop (𝓝 0) := by
  set j : ℕ := ⌊β⌋₊
  have hβlt : β < ((j + 2 : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one β
    push_cast; linarith
  have hβ_sub : β - ((j + 2 : ℕ) : ℝ) < 0 := by linarith
  set K : ℝ := (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) - β)
  set C : ℝ := derivTestConst j K
  set coef : ℝ := |c * fallingProd β (j + 2)|
  have hcoef_pos : 0 < coef := abs_pos.mpr (mul_ne_zero hc (fallingProd_ne_zero hβ (j + 2)))
  set a : ℝ := 1 / (4 ^ (j + 1) : ℝ)
  set b : ℝ := 1 / (2 ^ (j + 1) : ℝ)
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hC_pos : 0 < C := by
    have hK1 : 1 ≤ K := Real.one_le_rpow (by norm_num) (by linarith)
    linarith [derivTestConst_ge_one j hK1]
  -- Uniform bound on any block `Ico A (A + L)` with `1 ≤ A`, `1 ≤ L ≤ A`
  have hblock : ∀ A L : ℕ, 1 ≤ A → 1 ≤ L → L ≤ A →
      ‖∑ m ∈ Finset.Ico A (A + L), e (c * (m : ℝ) ^ β)‖ ≤
        C * (L : ℝ) *
          ((coef * (2 * (A : ℝ)) ^ (β - ((j + 2 : ℕ) : ℝ))) ^ a +
            ((L : ℝ) ^ (j + 2) * (coef * (2 * (A : ℝ)) ^ (β - ((j + 2 : ℕ) : ℝ)))) ^ (-a) +
            (L : ℝ) ^ (-b)) := by
    intro A L hA hL hLA
    have heq : ∑ m ∈ Finset.Ico A (A + L), e (c * (m : ℝ) ^ β) =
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
    rw [heq]
    exact rpow_exp_sum_bound j hc hβ hβlt (by exact_mod_cast hA) hL (by exact_mod_cast hLA)
  -- For any `ε > 0`, pick cutoff `B` so every block with `L ≥ B` and `A ≥ L` has ratio < `ε / 4`
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hterm1 : Tendsto (fun t : ℝ => (coef * (2 * t) ^ (β - ((j + 2 : ℕ) : ℝ))) ^ a)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => coef * (2 * t) ^ (β - ((j + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (2 * t) ^ (β - ((j + 2 : ℕ) : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(β - ((j + 2 : ℕ) : ℝ)))).comp
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)) |>.congr fun t => by simp
      simpa using h1.const_mul coef
    simpa [Real.zero_rpow ha_pos.ne'] using h0.rpow_const (Or.inr ha_pos.le)
  have hterm2 : Tendsto (fun t : ℝ =>
      (coef * (2 : ℝ) ^ (β - 2 * ((j + 2 : ℕ) : ℝ)) * t ^ β) ^ (-a)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ =>
        coef * (2 : ℝ) ^ (β - 2 * ((j + 2 : ℕ) : ℝ)) * t ^ β) atTop atTop :=
      (tendsto_rpow_atTop hβpos).const_mul_atTop (by positivity)
    exact (tendsto_rpow_neg_atTop ha_pos).comp h1 |>.congr fun t => by simp
  have hterm3 : Tendsto (fun t : ℝ => t ^ (-b)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hb_pos
  have hev : ∀ᶠ t : ℝ in atTop,
      1 ≤ t ∧
      C * (coef * (2 * t) ^ (β - ((j + 2 : ℕ) : ℝ))) ^ a < ε / 12 ∧
      C * (coef * (2 : ℝ) ^ (β - 2 * ((j + 2 : ℕ) : ℝ)) * t ^ β) ^ (-a) < ε / 12 ∧
      C * (t / 2) ^ (-b) < ε / 12 := by
    refine Filter.Eventually.and (Filter.eventually_ge_atTop 1) ?_
    refine Filter.Eventually.and ?_ ?_
    · have h := (hterm1.const_mul C).eventually (gt_mem_nhds (by simp [mul_zero]; positivity : C * 0 < ε / 12))
      exact h
    · refine Filter.Eventually.and ?_ ?_
      · have h := (hterm2.const_mul C).eventually
          (gt_mem_nhds (by simp [mul_zero]; positivity : C * 0 < ε / 12))
        exact h
      · have h := ((hterm3.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).const_mul C).eventually
          (gt_mem_nhds (by simp [mul_zero]; positivity : C * 0 < ε / 12))
        exact h
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
  set B : ℕ := max 2 ⌈T⌉₊
  -- Peel from the right: split `[1, M]` into `[1, A - 1]` and `[A, A + L)`
  have hpeel : ∀ M : ℕ,
      ‖∑ m ∈ Finset.Icc 1 M, e (c * (m : ℝ) ^ β)‖ ≤ (2 * B : ℝ) + (ε / 4) * (M : ℝ) := by
    intro M
    induction M using Nat.strong_induction_on with
    | ind M ih =>
        by_cases hMB : M ≤ 2 * B
        · have htriv : ‖∑ m ∈ Finset.Icc 1 M, e (c * (m : ℝ) ^ β)‖ ≤ (M : ℝ) :=
            (norm_sum_le _ _).trans (by simp [norm_e, Nat.card_Icc])
          have : (M : ℝ) ≤ (2 * B : ℝ) := by exact_mod_cast hMB
          linarith [show 0 ≤ (ε / 4) * (M : ℝ) by positivity]
        · set A := (M + 2) / 2
          set L := M + 1 - A
          have hA_gt : B ≤ A := by omega
          have hL_ge : A / 2 ≤ L := by omega
          have hL_le : L ≤ A := by omega
          have hA1 : 1 ≤ A := by omega
          have hL1 : 1 ≤ L := by omega
          have hA_lt : A - 1 < M := by omega
          have hdecomp : Finset.Icc 1 M = Finset.Icc 1 (A - 1) ∪ Finset.Ico A (A + L) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.Icc 1 (A - 1)) (Finset.Ico A (A + L)) := by
            rw [Finset.disjoint_left]; intro m h1 h2
            simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega
          rw [hdecomp, Finset.sum_union hdisj]
          refine (norm_add_le _ _).trans ?_
          have hleft := ih (A - 1) hA_lt
          have hright := hblock A L hA1 hL1 hL_le
          have hAT : T ≤ (A : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast (le_trans (le_max_right 2 ⌈T⌉₊) hA_gt))
          have ⟨hA_one, hb1, hb2, hb3⟩ := hT (A : ℝ) hAT
          -- Compare `L` with `A / 2`
          have hL_geR : (A : ℝ) / 2 ≤ (L : ℝ) := by
            have : A ≤ 2 * L := by omega
            have : (A : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast this
            linarith
          have hp2_le : ((L : ℝ) ^ (j + 2) * (coef * (2 * (A : ℝ)) ^ (β - ((j + 2 : ℕ) : ℝ)))) ^ (-a) ≤
              (coef * (2 : ℝ) ^ (β - 2 * ((j + 2 : ℕ) : ℝ)) * (A : ℝ) ^ β) ^ (-a) := by
            refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
            have hApos : (0 : ℝ) < A := by exact_mod_cast hA1
            calc
              coef * (2 : ℝ) ^ (β - 2 * ((j + 2 : ℕ) : ℝ)) * (A : ℝ) ^ β
                = ((A : ℝ) / 2) ^ (j + 2) * (coef * (2 * (A : ℝ)) ^ (β - ((j + 2 : ℕ) : ℝ))) := by
                  rw [div_pow, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hApos.le,
                    ← Real.rpow_natCast (A : ℝ) (j + 2), ← Real.rpow_natCast (2 : ℝ) (j + 2)]
                  have h2 : (2 : ℝ) ^ (β - 2 * ((j + 2 : ℕ) : ℝ)) =
                      ((2 : ℝ) ^ ((j + 2 : ℕ) : ℝ))⁻¹ * (2 : ℝ) ^ (β - ((j + 2 : ℕ) : ℝ)) := by
                    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                    congr 1; ring
                  have hA : (A : ℝ) ^ β =
                      (A : ℝ) ^ ((j + 2 : ℕ) : ℝ) * (A : ℝ) ^ (β - ((j + 2 : ℕ) : ℝ)) := by
                    rw [← Real.rpow_add hApos]; congr 1; ring
                  rw [h2, hA]; ring
              _ ≤ (L : ℝ) ^ (j + 2) * (coef * (2 * (A : ℝ)) ^ (β - ((j + 2 : ℕ) : ℝ))) := by gcongr
          have hp3_le : (L : ℝ) ^ (-b) ≤ ((A : ℝ) / 2) ^ (-b) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hL_geR (by linarith)
          have hright' : ‖∑ m ∈ Finset.Ico A (A + L), e (c * (m : ℝ) ^ β)‖ ≤ (ε / 4) * (L : ℝ) := by
            refine hright.trans ?_
            have hLnn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
            have hsum_terms : C * ((coef * (2 * (A : ℝ)) ^ (β - ((j + 2 : ℕ) : ℝ))) ^ a +
                ((L : ℝ) ^ (j + 2) * (coef * (2 * (A : ℝ)) ^ (β - ((j + 2 : ℕ) : ℝ)))) ^ (-a) +
                (L : ℝ) ^ (-b)) ≤ ε / 4 := by
              have hb2' : C * ((L : ℝ) ^ (j + 2) * (coef * (2 * (A : ℝ)) ^ (β - ((j + 2 : ℕ) : ℝ)))) ^ (-a) < ε / 12 :=
                (mul_le_mul_of_nonneg_left hp2_le hC_pos.le).trans_lt hb2
              have hb3' : C * (L : ℝ) ^ (-b) < ε / 12 :=
                (mul_le_mul_of_nonneg_left hp3_le hC_pos.le).trans_lt hb3
              linarith
            nlinarith
          have hsum_ML : ((A - 1 : ℕ) : ℝ) + (L : ℝ) = (M : ℝ) := by
            exact_mod_cast (by omega : (A - 1) + L = M)
          have hstep : (ε / 4) * ((A - 1 : ℕ) : ℝ) + (ε / 4) * (L : ℝ) = (ε / 4) * (M : ℝ) := by
            linear_combination (ε / 4) * hsum_ML
          linarith
  refine ⟨max 1 (⌈(8 * (B : ℝ)) / ε⌉₊ + 1), ?_⟩
  intro M hM
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hMbig : (8 * (B : ℝ)) / ε < (M : ℝ) := by
    have : ⌈(8 * (B : ℝ)) / ε⌉₊ + 1 ≤ M := le_trans (le_max_right _ _) hM
    have h1 := Nat.le_ceil ((8 * (B : ℝ)) / ε)
    have h2 : (⌈(8 * (B : ℝ)) / ε⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast this
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hbd := hpeel M
  have hdiv : ‖∑ m ∈ Finset.Icc 1 M, e (c * (m : ℝ) ^ β)‖ / (M : ℝ) ≤ (2 * B : ℝ) / (M : ℝ) + ε / 4 := by
    rw [div_le_iff₀ hMpos]; nlinarith [div_mul_cancel₀ (2 * (B : ℝ)) hMpos.ne']
  have h2B : (2 * B : ℝ) / (M : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hMpos]
    have := (div_lt_iff₀ hε).mp hMbig
    linarith
  linarith

/-- Continuous 1-periodic trapezoid function on `[0, 1]` rising on `[a - δ, a]`, equal to `1`
on `[a, b]`, and falling on `[b, b + δ]`. -/
noncomputable def trapReal (a b δ x : ℝ) : ℝ :=
  let t := Int.fract x
  if t ≤ a - δ then 0
  else if t ≤ a then (t - (a - δ)) / δ
  else if t ≤ b then 1
  else if t ≤ b + δ then (b + δ - t) / δ
  else 0

lemma trapReal_add_int (a b δ x : ℝ) (n : ℤ) : trapReal a b δ (x + n) = trapReal a b δ x := by
  simp [trapReal, Int.fract_add_intCast]

lemma trapReal_of_mem_Icc (a b δ : ℝ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    trapReal a b δ x =
      if x ≤ a - δ then 0
      else if x ≤ a then (x - (a - δ)) / δ
      else if x ≤ b then 1
      else if x ≤ b + δ then (b + δ - x) / δ
      else 0 := by
  simp [trapReal, Int.fract_eq_self.mpr ⟨h0, h1⟩]

lemma trapReal_nonneg (a b δ : ℝ) (hδ : 0 < δ) (x : ℝ) : 0 ≤ trapReal a b δ x := by
  dsimp only [trapReal]
  split_ifs with h1 h2 h3 h4 <;> try norm_num
  · exact div_nonneg (by linarith) hδ.le
  · exact div_nonneg (by linarith) hδ.le

lemma trapReal_le_one (a b δ : ℝ) (hδ : 0 < δ) (x : ℝ) : trapReal a b δ x ≤ 1 := by
  dsimp only [trapReal]
  split_ifs with h1 h2 h3 h4 <;> try norm_num
  · exact (div_le_one hδ).mpr (by linarith)
  · exact (div_le_one hδ).mpr (by linarith)

lemma trapReal_continuous {a b δ : ℝ} (hδ : 0 < δ) (h0 : 0 < a - δ)
    (hab : a ≤ b) (h1 : b + δ < 1) :
    Continuous (trapReal a b δ) := by
  have hper : Function.Periodic (trapReal a b δ) 1 := fun x => by
    have := trapReal_add_int a b δ x 1; simpa using this
  let g : ℝ → ℝ := fun t =>
    if t ≤ a - δ then 0
    else if t ≤ a then (t - (a - δ)) / δ
    else if t ≤ b then 1
    else if t ≤ b + δ then (b + δ - t) / δ
    else 0
  have hg_eq : ∀ t ∈ Icc (0 : ℝ) 1, trapReal a b δ t = g t := by
    intro t ht
    by_cases hlt : t < 1
    · exact trapReal_of_mem_Icc a b δ ht.1 hlt
    · have ht1 : t = 1 := le_antisymm ht.2 (not_lt.mp hlt)
      subst ht1
      have hfr : Int.fract (1 : ℝ) = 0 := Int.fract_one
      simp only [trapReal, hfr, g]
      have hzero : (0 : ℝ) ≤ a - δ := h0.le
      have hone : ¬((1 : ℝ) ≤ a - δ) ∧ ¬((1 : ℝ) ≤ a) ∧ ¬((1 : ℝ) ≤ b) ∧ ¬((1 : ℝ) ≤ b + δ) := by
        constructor <;> try linarith
        constructor <;> try linarith
        constructor <;> linarith
      simp [hzero, hone.1, hone.2.1, hone.2.2.1, hone.2.2.2]
  have hg_cont : Continuous g := by
    refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le ((continuous_id.sub continuous_const).div_const δ) ?_
        continuous_id continuous_const ?_
      · refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
        · refine Continuous.if_le ((continuous_const.sub continuous_id).div_const δ)
            continuous_const continuous_id continuous_const ?_
          intro x hx; rw [hx]; simp
        · intro x hx; rw [hx]
          rw [ite_eq_left (by linarith : b ≤ b + δ)]; field_simp [hδ.ne']; ring
      · intro x hx; rw [hx]
        rw [ite_eq_left hab]; field_simp [hδ.ne']; ring
    · intro x hx; rw [hx]
      rw [ite_eq_left (by linarith : a - δ ≤ a)]; field_simp [hδ.ne']; ring
  rw [continuous_iff_continuousAt]
  intro x
  let k : ℤ := ⌊x⌋
  have hshift : ∀ y : ℝ, trapReal a b δ y = trapReal a b δ (y - k) := by
    intro y
    have := trapReal_add_int a b δ (y - k) k
    simpa using this
  by_cases hfrac : Int.fract x = 0
  · -- Near an integer point, `trapReal` vanishes identically!
    have hnbhd : ∀ y : ℝ, |y - x| < min (a - δ) (1 - (b + δ)) → trapReal a b δ y = 0 := by
      intro y hy
      have hx_eq : x = (k : ℝ) := by linarith [Int.fract_add_floor x]
      rw [hx_eq] at hy
      have hpos_m : 0 < min (a - δ) (1 - (b + δ)) := lt_min h0 (by linarith)
      by_cases hge : (k : ℝ) ≤ y
      have hy0 : 0 ≤ y - (k : ℝ) := by linarith
      have hy1 : y - (k : ℝ) ≤ a - δ := by
        have := (abs_lt.mp hy).2
        linarith [min_le_left (a - δ) (1 - (b + δ))]
      have hy_lt1 : y - (k : ℝ) < 1 := by linarith
      rw [hshift y, trapReal_of_mem_Icc a b δ hy0 hy_lt1, ite_eq_left hy1]
      · have hlt : y < (k : ℝ) := not_le.mp hge
        have hy0 : 0 ≤ y - ((k - 1 : ℤ) : ℝ) := by
          push_cast; have := (abs_lt.mp hy).1
          linarith [min_le_right (a - δ) (1 - (b + δ))]
        have hy1 : y - ((k - 1 : ℤ) : ℝ) < 1 := by push_cast; linarith
        have hgt_bd : b + δ < y - ((k - 1 : ℤ) : ℝ) := by
          push_cast; have := (abs_lt.mp hy).1
          linarith [min_le_right (a - δ) (1 - (b + δ))]
        have heq_y : trapReal a b δ y = trapReal a b δ (y - ((k - 1 : ℤ) : ℝ)) := by
          have := trapReal_add_int a b δ (y - ((k - 1 : ℤ) : ℝ)) (k - 1)
          simpa using this
        rw [heq_y, trapReal_of_mem_Icc a b δ hy0 hy1]
        have h1' : ¬(y - ((k - 1 : ℤ) : ℝ) ≤ a - δ) := by linarith
        have h2' : ¬(y - ((k - 1 : ℤ) : ℝ) ≤ a) := by linarith
        have h3' : ¬(y - ((k - 1 : ℤ) : ℝ) ≤ b) := by linarith
        have h4' : ¬(y - ((k - 1 : ℤ) : ℝ) ≤ b + δ) := by linarith
        rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h3', ite_eq_right h4']
    have hconst : trapReal a b δ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds x (lt_min h0 (by linarith : 0 < 1 - (b + δ)))] with y hy
      exact hnbhd y (by simpa [Metric.mem_ball, Real.dist_eq] using hy)
    exact (continuousAt_const.congr hconst.symm)
  · have hpos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hfrac)
    have hlt1 : Int.fract x < 1 := Int.fract_lt_one x
    have hmem : ∀ᶠ y in 𝓝 x, 0 ≤ y - (k : ℝ) ∧ y - (k : ℝ) < 1 := by
      have hopen : IsOpen {y : ℝ | 0 < y - (k : ℝ) ∧ y - (k : ℝ) < 1} :=
        (isOpen_lt continuous_const (continuous_id.sub continuous_const)).inter
          (isOpen_lt (continuous_id.sub continuous_const) continuous_const)
      have hx_in : 0 < x - (k : ℝ) ∧ x - (k : ℝ) < 1 := ⟨by change 0 < Int.fract x; exact hpos, by change Int.fract x < 1; exact hlt1⟩
      filter_upwards [hopen.mem_nhds hx_in] with y hy
      exact ⟨hy.1.le, hy.2⟩
    have hfeq : trapReal a b δ =ᶠ[𝓝 x] fun y => g (y - (k : ℝ)) := by
      filter_upwards [hmem] with y hy
      rw [hshift y, trapReal_of_mem_Icc a b δ hy.1 hy.2]
    exact ((hg_cont.comp (continuous_id.sub continuous_const)).continuousAt.congr hfeq.symm)

/-- Antiderivative of `(α * t + β) * e(-h * t)` for `h ≠ 0`. -/
private lemma integral_linear_mul_e {h : ℤ} (hh : h ≠ 0) (α β p q : ℝ) :
    let ω : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * (h : ℂ))
    ∫ t in p..q, ((α * t + β : ℝ) : ℂ) * e (-(h : ℝ) * t) =
      (((α * q + β : ℝ) : ℂ) * e (-(h : ℝ) * q) / ω - α * e (-(h : ℝ) * q) / ω ^ 2) -
      (((α * p + β : ℝ) : ℂ) * e (-(h : ℝ) * p) / ω - α * e (-(h : ℝ) * p) / ω ^ 2) := by
  intro ω
  have hω : ω ≠ 0 := by
    simp only [ω, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (Int.cast_ne_zero.mpr hh)
  let F : ℝ → ℂ := fun t =>
    ((α * t + β : ℝ) : ℂ) * e (-(h : ℝ) * t) / ω - α * e (-(h : ℝ) * t) / ω ^ 2
  have hderiv_e : ∀ t : ℝ, HasDerivAt (fun s : ℝ => e (-(h : ℝ) * s)) (ω * e (-(h : ℝ) * t)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => (2 * Real.pi * Complex.I * (-(h : ℝ) : ℝ) : ℂ) * (s : ℂ))
        (2 * Real.pi * Complex.I * (-(h : ℝ) : ℝ) : ℂ) t := by
      have := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
        (2 * Real.pi * Complex.I * (-(h : ℝ) : ℝ) : ℂ)
      simpa using this
    have he := hlin.cexp
    have heq_f : (fun s : ℝ => e (-(h : ℝ) * s)) =
        fun s : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (-(h : ℝ) : ℝ) : ℂ) * (s : ℂ)) := by
      ext s; unfold e; congr 1; push_cast; ring
    have heq_d : Complex.exp ((2 * Real.pi * Complex.I * (-(h : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
        (2 * Real.pi * Complex.I * (-(h : ℝ) : ℝ) : ℂ) = ω * e (-(h : ℝ) * t) := by
      unfold e; simp only [ω]; push_cast; ring
    rw [heq_f, ← heq_d]
    exact he
  have hderiv : ∀ t : ℝ, HasDerivAt F (((α * t + β : ℝ) : ℂ) * e (-(h : ℝ) * t)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => ((α * s + β : ℝ) : ℂ)) (α : ℂ) t := by
      have h1 : HasDerivAt (fun s : ℝ => α * s + β) α t := by
        simpa using ((hasDerivAt_id t).const_mul α).add_const β
      exact h1.ofReal_comp
    have hterm1 := (hlin.mul (hderiv_e t)).div_const ω
    have hterm2 := ((hderiv_e t).const_mul (α : ℂ)).div_const (ω ^ 2)
    have hsub := hterm1.sub hterm2
    convert hsub using 1
    field_simp [hω]
    ring
  have hcont : Continuous (fun t : ℝ => ((α * t + β : ℝ) : ℂ) * e (-(h : ℝ) * t)) := by
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).add continuous_const)
    · unfold e; exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont.intervalIntegrable p q)

/-- Explicit Fourier coefficient of the 1-periodic trapezoid function `trapReal a b δ`. -/
private lemma trapReal_fourierCoeff_eq {a b δ : ℝ} (hδ : 0 < δ) (h0 : 0 < a - δ)
    (hab : a ≤ b) (h1 : b + δ < 1)
    (f : C(AddCircle (1 : ℝ), ℂ))
    (hf : ∀ t : ℝ, f (t : AddCircle (1 : ℝ)) = (trapReal a b δ t : ℂ)) (h : ℤ) :
    fourierCoeff f h =
      if h = 0 then ((b - a + δ : ℝ) : ℂ)
      else (e (-(h : ℝ) * a) - e (-(h : ℝ) * (a - δ)) -
            e (-(h : ℝ) * (b + δ)) + e (-(h : ℝ) * b)) /
            (4 * (Real.pi : ℂ) ^ 2 * (h : ℂ) ^ 2 * (δ : ℂ)) := by
  rw [fourierCoeff_eq_intervalIntegral f h 0]
  simp only [zero_add, div_one, one_smul]
  have hval : ∀ t : ℝ, (fourier (-h) (t : AddCircle (1 : ℝ)) : ℂ) • f (t : AddCircle (1 : ℝ)) =
      (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t) := by
    intro t
    rw [hf t, smul_eq_mul, mul_comm, fourier_coe_apply]
    unfold e; congr 2; push_cast; ring
  simp_rw [hval]
  have hcont_int : Continuous (fun t : ℝ => (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t)) :=
    (Complex.continuous_ofReal.comp (trapReal_continuous hδ h0 hab h1)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
  have hi : ∀ p q : ℝ, IntervalIntegrable (fun t : ℝ => (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t)) volume p q :=
    fun p q => hcont_int.intervalIntegrable p q
  have hsplit : ∫ t in (0 : ℝ)..1, (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t) =
      (∫ t in (0 : ℝ)..(a - δ), (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t)) +
      (∫ t in (a - δ)..a, (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t)) +
      (∫ t in a..b, (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t)) +
      (∫ t in b..(b + δ), (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t)) +
      (∫ t in (b + δ)..1, (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi 0 (a - δ)) (hi (a - δ) a),
      intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b),
      intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b (b + δ)),
      intervalIntegral.integral_add_adjacent_intervals (hi 0 (b + δ)) (hi (b + δ) 1)]
  rw [hsplit]
  have hI0 : ∫ t in (0 : ℝ)..(a - δ), (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t) = 0 := by
    have : ∫ t in (0 : ℝ)..(a - δ), (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t) =
        ∫ _t in (0 : ℝ)..(a - δ), (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le h0.le] at ht
      rw [trapReal_of_mem_Icc a b δ ht.1 (by linarith [ht.2]), ite_eq_left ht.2]
      simp
    rw [this]; simp
  have hI4 : ∫ t in (b + δ)..1, (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t) = 0 := by
    have : ∫ t in (b + δ)..1, (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t) =
        ∫ _t in (b + δ)..1, (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le h1.le] at ht
      by_cases ht1 : t = 1
      · rw [ht1]; simp [trapReal, Int.fract_one, h0.le]
      · have hlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
        rw [trapReal_of_mem_Icc a b δ (by linarith [ht.1]) hlt1]
        by_cases heq : t = b + δ
        · rw [heq, ite_eq_right (by linarith), ite_eq_right (by linarith),
            ite_eq_right (by linarith), ite_eq_left le_rfl]; simp
        · rw [ite_eq_right (by linarith [ht.1]), ite_eq_right (by linarith [ht.1]),
            ite_eq_right (by linarith [ht.1]),
            ite_eq_right (by intro hle; exact heq (le_antisymm hle ht.1))]; simp
    rw [this]; simp
  have hI1 : ∫ t in (a - δ)..a, (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t) =
      ∫ t in (a - δ)..a, (((1 / δ) * t + (-(a - δ) / δ) : ℝ) : ℂ) * e (-(h : ℝ) * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [trapReal_of_mem_Icc a b δ (by linarith [ht.1]) (by linarith [ht.2])]
    by_cases heq : t = a - δ
    · rw [heq, ite_eq_left le_rfl]
      have h0eq : (1 / δ) * (a - δ) + -(a - δ) / δ = 0 := by field_simp [hδ.ne']; ring
      rw [h0eq]
    · have hnot : ¬(t ≤ a - δ) := fun hle => heq (le_antisymm hle ht.1)
      rw [ite_eq_right hnot, ite_eq_left ht.2]
      congr 2; ring
  have hI2 : ∫ t in a..b, (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t) =
      ∫ t in a..b, ((0 * t + 1 : ℝ) : ℂ) * e (-(h : ℝ) * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    rw [trapReal_of_mem_Icc a b δ (by linarith [ht.1]) (by linarith [ht.2])]
    by_cases heq : t = a
    · rw [heq, ite_eq_right (by linarith), ite_eq_left le_rfl]
      have : (a - (a - δ)) / δ = 1 := by field_simp [hδ.ne']; ring
      rw [this]; simp
    · have hgt : a < t := lt_of_le_of_ne ht.1 (Ne.symm heq)
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left ht.2]; simp
  have hI3 : ∫ t in b..(b + δ), (trapReal a b δ t : ℂ) * e (-(h : ℝ) * t) =
      ∫ t in b..(b + δ), (((-1 / δ) * t + ((b + δ) / δ) : ℝ) : ℂ) * e (-(h : ℝ) * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [trapReal_of_mem_Icc a b δ (by linarith [ht.1]) (by linarith [ht.2])]
    by_cases heq : t = b
    · rw [heq]
      by_cases hab' : a = b
      · rw [hab', ite_eq_right (by linarith), ite_eq_left le_rfl]
        have hval1 : (b - (b - δ)) / δ = 1 := by field_simp [hδ.ne']; ring
        have hval2 : (-1 / δ) * b + (b + δ) / δ = 1 := by field_simp [hδ.ne']; ring
        rw [hval1, hval2]
      · have halt : a < b := lt_of_le_of_ne hab hab'
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left le_rfl]
        have hval2 : (-1 / δ) * b + (b + δ) / δ = 1 := by field_simp [hδ.ne']; ring
        rw [hval2]
    · have hgt : b < t := lt_of_le_of_ne ht.1 (Ne.symm heq)
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_left ht.2]
      congr 2; ring
  rw [hI0, hI1, hI2, hI3, hI4, zero_add, add_zero]
  by_cases hh : h = 0
  · subst hh
    simp only [↓reduceIte, Int.cast_zero, neg_zero, zero_mul, e_zero, mul_one, zero_add]
    have hlin_int : ∀ (α β p q : ℝ),
        ∫ t in p..q, ((α * t + β : ℝ) : ℂ) =
          ((α * (q ^ 2 - p ^ 2) / 2 + β * (q - p) : ℝ) : ℂ) := by
      intro α β p q
      have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => α * s ^ 2 / 2 + β * s) (α * t + β) t := by
        intro t
        have h1 := ((hasDerivAt_pow 2 t).const_mul α).div_const 2
        have h2 := (hasDerivAt_id t).const_mul β
        exact (h1.add h2).congr_deriv (by norm_num; ring)
      have hc : Continuous (fun t : ℝ => ((α * t + β : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).add continuous_const)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hderiv t).ofReal_comp)
        (hc.intervalIntegrable p q)
      rw [h]; push_cast; ring
    have h1i := hlin_int (1 / δ) (-(a - δ) / δ) (a - δ) a
    have h2i : ∫ _t in a..b, ((1 : ℝ) : ℂ) = ((b - a : ℝ) : ℂ) := by simp
    have h3i := hlin_int (-1 / δ) ((b + δ) / δ) b (b + δ)
    rw [h1i, h2i, h3i]
    push_cast
    have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    field_simp [hδC]; ring
  · rw [ite_eq_right hh, integral_linear_mul_e hh, integral_linear_mul_e hh, integral_linear_mul_e hh]
    have hδC : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hhC : (h : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hh
    have hIC : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hω_sq : (-(2 * (Real.pi : ℂ) * Complex.I * (h : ℂ))) ^ 2 =
        -(4 * (Real.pi : ℂ) ^ 2 * (h : ℂ) ^ 2) := by
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      calc (-(2 * (Real.pi : ℂ) * Complex.I * (h : ℂ))) ^ 2
          = 4 * (Real.pi : ℂ) ^ 2 * (h : ℂ) ^ 2 * (Complex.I : ℂ) ^ 2 := by ring
        _ = -(4 * (Real.pi : ℂ) ^ 2 * (h : ℂ) ^ 2) := by rw [hI2]; ring
    push_cast
    rw [hω_sq]
    have hden1 : -(2 * (Real.pi : ℂ) * Complex.I * (h : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpiC) hIC) hhC)
    have hden2 : -(4 * (Real.pi : ℂ) ^ 2 * (h : ℂ) ^ 2) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpiC)) (pow_ne_zero 2 hhC))
    field_simp [hδC, hpiC, hhC, hIC, hden1, hden2]
    ring

/-- Exact uniform approximation of `trapReal` by a finite trigonometric sum. -/
lemma trapReal_trig_approx {a b δ : ℝ} (hδ : 0 < δ) (h0 : 0 < a - δ)
    (hab : a ≤ b) (h1 : b + δ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ (L : ℕ) (coef : ℤ → ℂ),
      coef 0 = ((b - a + δ : ℝ) : ℂ) ∧
      ∀ x : ℝ, |trapReal a b δ x -
        (∑ h ∈ Finset.Ioo (-(L : ℤ)) L, coef h * e ((h : ℝ) * x)).re| ≤ η := by
  let f : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun z => Quotient.liftOn' z (fun x => (trapReal a b δ x : ℂ)) (by
      intro x y hxy
      rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hxy
      obtain ⟨n, hn⟩ := hxy
      have hy : y = x + (n : ℝ) := by
        have := congrArg (fun t : ℝ => x + t) hn
        simp only [zsmul_eq_mul, mul_one, add_neg_cancel_left] at this
        linarith
      rw [hy, trapReal_add_int]),
    by
      refine continuous_quot_lift _ ?_
      exact Complex.continuous_ofReal.comp (trapReal_continuous hδ h0 hab h1)⟩
  let c : ℤ → ℂ := fun h =>
    if h = 0 then ((b - a + δ : ℝ) : ℂ)
    else (e (-(h : ℝ) * a) - e (-(h : ℝ) * (a - δ)) -
          e (-(h : ℝ) * (b + δ)) + e (-(h : ℝ) * b)) /
          (4 * (Real.pi : ℂ) ^ 2 * (h : ℂ) ^ 2 * (δ : ℂ))
  have hfcoeff : ∀ h : ℤ, fourierCoeff f h = c h := fun h =>
    trapReal_fourierCoeff_eq hδ h0 hab h1 f (fun _ => rfl) h
  have hnorm_c : ∀ h : ℤ, h ≠ 0 → ‖c h‖ ≤ (1 / (Real.pi ^ 2 * δ)) * (1 / (h : ℝ) ^ 2) := by
    intro h hh
    simp only [c, hh, ↓reduceIte, norm_div]
    have hnum : ‖e (-(h : ℝ) * a) - e (-(h : ℝ) * (a - δ)) -
        e (-(h : ℝ) * (b + δ)) + e (-(h : ℝ) * b)‖ ≤ 4 := by
      calc
        _ ≤ ‖e (-(h : ℝ) * a) - e (-(h : ℝ) * (a - δ)) - e (-(h : ℝ) * (b + δ))‖ +
            ‖e (-(h : ℝ) * b)‖ := norm_add_le _ _
        _ ≤ ‖e (-(h : ℝ) * a) - e (-(h : ℝ) * (a - δ))‖ +
            ‖e (-(h : ℝ) * (b + δ))‖ + ‖e (-(h : ℝ) * b)‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖e (-(h : ℝ) * a)‖ + ‖e (-(h : ℝ) * (a - δ))‖ +
            ‖e (-(h : ℝ) * (b + δ))‖ + ‖e (-(h : ℝ) * b)‖ := by gcongr; exact norm_sub_le _ _
        _ = 4 := by simp [norm_e]; norm_num
    have hden : ‖4 * (Real.pi : ℂ) ^ 2 * (h : ℂ) ^ 2 * (δ : ℂ)‖ =
        4 * Real.pi ^ 2 * (h : ℝ) ^ 2 * δ := by
      simp [norm_pow, abs_of_pos Real.pi_pos, abs_of_pos hδ]
    rw [hden]
    calc
      _ ≤ 4 / (4 * Real.pi ^ 2 * (h : ℝ) ^ 2 * δ) := by gcongr
      _ = (1 / (Real.pi ^ 2 * δ)) * (1 / (h : ℝ) ^ 2) := by field_simp
  have hsum_c : Summable (fourierCoeff f) := by
    have hz : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
    have hpos : Summable (fun n : ℕ => (1 / (Real.pi ^ 2 * δ)) * (1 / (n : ℝ) ^ 2)) :=
      hz.mul_left _
    have hint : Summable (fun h : ℤ => (1 / (Real.pi ^ 2 * δ)) * (1 / (h : ℝ) ^ 2)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨by simpa using hpos, by simpa using hpos⟩
    have hmaj : Summable (fun h : ℤ => if h = 0 then ‖c 0‖ else (1 / (Real.pi ^ 2 * δ)) * (1 / (h : ℝ) ^ 2)) := by
      refine hint.congr_cofinite (Filter.eventually_cofinite.mpr ?_)
      refine (Set.finite_singleton (0 : ℤ)).subset fun h hh => ?_
      rw [Set.mem_singleton_iff]
      by_contra h0
      exact hh (ite_eq_right h0).symm
    have hnorm_sum : Summable (fun h : ℤ => ‖c h‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun h => by
          by_cases hh : h = 0
          · rw [hh, ite_eq_left rfl]
          · rw [ite_eq_right hh]; exact hnorm_c h hh) hmaj
    exact hnorm_sum.of_norm.congr fun h => (hfcoeff h).symm
  -- Apply `hasSum_fourier_series_of_summable` to get uniform convergence in `C(AddCircle 1, ℂ)`!
  have hconv := hasSum_fourier_series_of_summable hsum_c
  rw [HasSum] at hconv
  have hball := hconv.eventually (Metric.ball_mem_nhds f hη)
  rw [SummationFilter.unconditional_filter, Filter.eventually_atTop] at hball
  obtain ⟨s₀, hs₀⟩ := hball
  set L : ℕ := s₀.sup (fun h : ℤ => h.natAbs) + 1
  have hsub : s₀ ⊆ Finset.Ioo (-(L : ℤ)) L := by
    intro h hh
    have hle : h.natAbs ≤ s₀.sup (fun k : ℤ => k.natAbs) := Finset.le_sup hh
    simp only [Finset.mem_Ioo]; omega
  refine ⟨L, c, by simp [c], ?_⟩
  intro x
  have hdist := hs₀ (Finset.Ioo (-(L : ℤ)) L) hsub
  rw [dist_eq_norm] at hdist
  have hpt : ‖(∑ h ∈ Finset.Ioo (-(L : ℤ)) L, fourierCoeff f h • fourier h) (x : AddCircle (1 : ℝ)) -
      f (x : AddCircle (1 : ℝ))‖ ≤ η :=
    (ContinuousMap.norm_coe_le_norm _ _).trans hdist.le
  have hsum_eq : (∑ h ∈ Finset.Ioo (-(L : ℤ)) L, fourierCoeff f h • fourier h) (x : AddCircle (1 : ℝ)) =
      ∑ h ∈ Finset.Ioo (-(L : ℤ)) L, c h * e ((h : ℝ) * x) := by
    rw [ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [ContinuousMap.smul_apply, smul_eq_mul, hfcoeff h, fourier_coe_apply]
    congr 1; unfold e; congr 1; push_cast; ring
  have hfx : f (x : AddCircle (1 : ℝ)) = (trapReal a b δ x : ℂ) := rfl
  rw [hsum_eq, hfx] at hpt
  have hre : |trapReal a b δ x -
      (∑ h ∈ Finset.Ioo (-(L : ℤ)) L, c h * e ((h : ℝ) * x)).re| =
      |((∑ h ∈ Finset.Ioo (-(L : ℤ)) L, c h * e ((h : ℝ) * x)) -
        (trapReal a b δ x : ℂ)).re| := by
    rw [Complex.sub_re, Complex.ofReal_re, abs_sub_comm]
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans hpt

/-- Uniform distribution of `m ↦ c * m ^ α` in `[0, 1/d)` (Lemma 1). -/
lemma lemma_fixed_d {α : ℝ} (hα : 0 < α) (hα' : α ∉ Set.range ((↑) : ℤ → ℝ))
    {d : ℕ} (hd : 1 ≤ d) :
    Tendsto
      (fun M : ℕ =>
        (((Finset.Icc 1 M).filter
          (fun m : ℕ => Int.fract ((d : ℝ) ^ (α - 1) * (m : ℝ) ^ α) < 1 / (d : ℝ))).card : ℝ) / (M : ℝ))
      atTop (𝓝 (1 / (d : ℝ))) := by
  by_cases hd1 : d = 1
  · subst hd1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hall : (Finset.Icc 1 M).filter
        (fun m : ℕ => Int.fract (((1 : ℕ) : ℝ) ^ (α - 1) * (m : ℝ) ^ α) < 1 / ((1 : ℕ) : ℝ)) =
        Finset.Icc 1 M := by
      refine Finset.filter_true_of_mem fun m _ => ?_
      simpa using Int.fract_lt_one _
    rw [hall, Nat.card_Icc]
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    simp [div_self hMne]
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set c0 : ℝ := (d : ℝ) ^ (α - 1)
  have hc0_pos : 0 < c0 := by positivity
  -- Shift by `1 / 4` so `[0, 1/d)` becomes `[1/4, 1/4 + 1/d) ⊆ [1/4, 3/4]`
  have hshift_iff : ∀ x : ℝ, Int.fract x < 1 / (d : ℝ) ↔
      1 / 4 ≤ Int.fract (x + 1 / 4) ∧ Int.fract (x + 1 / 4) < 1 / 4 + 1 / (d : ℝ) := by
    intro x
    have hinv_le : 1 / (d : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd2)
    have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
    have hf1 : Int.fract x < 1 := Int.fract_lt_one x
    by_cases hwrap : Int.fract x + 1 / 4 < 1
    · have hfeq : Int.fract (x + 1 / 4) = Int.fract x + 1 / 4 := by
        have := Int.fract_add_intCast (Int.fract x + 1 / 4) ⌊x⌋
        rw [show Int.fract x + 1 / 4 + ⌊x⌋ = x + 1 / 4 by linarith [Int.fract_add_floor x]] at this
        rw [this, Int.fract_eq_self.mpr ⟨by linarith, hwrap⟩]
      rw [hfeq]; constructor
      · intro h; exact ⟨by linarith, by linarith⟩
      · intro h; linarith
    · have hfeq : Int.fract (x + 1 / 4) = Int.fract x - 3 / 4 := by
        have := Int.fract_add_intCast (Int.fract x - 3 / 4) (⌊x⌋ + 1)
        rw [show Int.fract x - 3 / 4 + ((⌊x⌋ + 1 : ℤ) : ℝ) = x + 1 / 4 by
          push_cast; linarith [Int.fract_add_floor x]] at this
        rw [this, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfeq]; constructor <;> intro h <;> linarith
  -- Average of any finite trig sum `∑_{h ∈ Ioo (-L) L} coef h * e (h * (c0 * m^α + 1/4))` tends to `coef 0`
  have htrig_tendsto : ∀ (L : ℕ) (coef : ℤ → ℂ), 1 ≤ L →
      Tendsto (fun M : ℕ =>
        (∑ m ∈ Finset.Icc 1 M,
          (∑ h ∈ Finset.Ioo (-(L : ℤ)) L,
            coef h * e ((h : ℝ) * (c0 * (m : ℝ) ^ α + 1 / 4))).re) / (M : ℝ))
      atTop (𝓝 (coef 0).re) := by
    intro L coef hL1
    have heq_sum : ∀ M : ℕ,
        (∑ m ∈ Finset.Icc 1 M,
          (∑ h ∈ Finset.Ioo (-(L : ℤ)) L,
            coef h * e ((h : ℝ) * (c0 * (m : ℝ) ^ α + 1 / 4))).re) =
        (∑ h ∈ Finset.Ioo (-(L : ℤ)) L,
          coef h * e ((h : ℝ) * (1 / 4)) *
            ∑ m ∈ Finset.Icc 1 M, e (((h : ℝ) * c0) * (m : ℝ) ^ α)).re := by
      intro M
      rw [← Complex.re_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have : (h : ℝ) * (c0 * (m : ℝ) ^ α + 1 / 4) =
          (h : ℝ) * (1 / 4) + ((h : ℝ) * c0) * (m : ℝ) ^ α := by ring
      rw [this, e_add, mul_assoc]
      ring
    simp_rw [heq_sum]
    have hcomplex : Tendsto (fun M : ℕ =>
        ∑ h ∈ Finset.Ioo (-(L : ℤ)) L,
          coef h * e ((h : ℝ) * (1 / 4)) *
            ((∑ m ∈ Finset.Icc 1 M, e (((h : ℝ) * c0) * (m : ℝ) ^ α)) / (M : ℂ)))
      atTop (𝓝 (coef 0)) := by
      have h0mem : (0 : ℤ) ∈ Finset.Ioo (-(L : ℤ)) L := by
        simp only [Finset.mem_Ioo]; omega
      have hlim : ∑ h ∈ Finset.Ioo (-(L : ℤ)) L,
          (if h = 0 then coef 0 else (0 : ℂ)) = coef 0 := by
        rw [Finset.sum_ite_eq', ite_eq_left h0mem]
      rw [← hlim]
      refine tendsto_finsetSum _ fun h _ => ?_
      by_cases hh : h = 0
      · subst hh
        simp only [↓reduceIte, Int.cast_zero, zero_mul, e_zero, mul_one,
          Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with M hM
        have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
        simp [div_self hMne]
      · simp only [hh, ↓reduceIte]
        have hdecay := norm_sum_rpow_tendsto_zero
          (mul_ne_zero (Int.cast_ne_zero.mpr hh) hc0_pos.ne') hα hα'
        have hzero : Tendsto (fun M : ℕ =>
            (∑ m ∈ Finset.Icc 1 M, e (((h : ℝ) * c0) * (m : ℝ) ^ α)) / (M : ℂ))
            atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine hdecay.congr fun M => ?_
          rw [norm_div, Complex.norm_natCast]
        simpa using hzero.const_mul (coef h * e ((h : ℝ) * (1 / 4)))
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hcomplex
    refine hre.congr fun M => ?_
    simp only [Function.comp_apply]
    have hdiv_eq : (∑ h ∈ Finset.Ioo (-(L : ℤ)) L,
        coef h * e ((h : ℝ) * (1 / 4)) *
          ((∑ m ∈ Finset.Icc 1 M, e (((h : ℝ) * c0) * (m : ℝ) ^ α)) / (M : ℂ))) =
        (∑ h ∈ Finset.Ioo (-(L : ℤ)) L,
          coef h * e ((h : ℝ) * (1 / 4)) *
            ∑ m ∈ Finset.Icc 1 M, e (((h : ℝ) * c0) * (m : ℝ) ^ α)) / (M : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun h _ => (mul_div_assoc _ _ _).symm
    rw [hdiv_eq, show (M : ℂ) = ((M : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
  -- Sandwich by upper and lower trapezoids for every `ε > 0`
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := min (1 / 16 : ℝ) (min (1 / (4 * (d : ℝ))) (ε / 4))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ_16 : δ ≤ 1 / 16 := min_le_left _ _
  have hδ_d : δ ≤ 1 / (4 * (d : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_ε : δ ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hinv_le : 1 / (d : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd2)
  have hinv_pos : 0 < 1 / (d : ℝ) := by positivity
  -- Upper trapezoid: `a = 1/4, b = 1/4 + 1/d, δ`
  have hη_pos : 0 < min (ε / 4) (1 / 4 : ℝ) := lt_min (by positivity) (by norm_num)
  have hη_ε : min (ε / 4) (1 / 4 : ℝ) ≤ ε / 4 := min_le_left _ _
  have hη_4 : min (ε / 4) (1 / 4 : ℝ) ≤ 1 / 4 := min_le_right _ _
  obtain ⟨Lu, cu, hcu0, hcu⟩ := trapReal_trig_approx hδ
    (by linarith : (0 : ℝ) < 1 / 4 - δ)
    (by linarith : (1 / 4 : ℝ) ≤ 1 / 4 + 1 / (d : ℝ))
    (by linarith : 1 / 4 + 1 / (d : ℝ) + δ < 1)
    hη_pos
  -- Lower trapezoid: `a = 1/4 + δ, b = 1/4 + 1/d - δ, δ`
  have h2δ_le : 2 * δ ≤ 1 / (d : ℝ) := by
    have : (1 / (4 * (d : ℝ))) = (1 / 4) * (1 / (d : ℝ)) := by ring
    linarith
  obtain ⟨Ll, cl, hcl0, hcl⟩ := trapReal_trig_approx hδ
    (by linarith : (0 : ℝ) < 1 / 4 + δ - δ)
    (by linarith : 1 / 4 + δ ≤ 1 / 4 + 1 / (d : ℝ) - δ)
    (by linarith : 1 / 4 + 1 / (d : ℝ) - δ + δ < 1)
    hη_pos
  -- Ensure `Lu, Ll ≥ 1` (by monotonicity of the error bound if 0, just take `max 1 L` since `Ioo 0 0 = ∅` vs `Ioo (-1) 1 = {0}`? Wait: keep `Lu + 1`!)
  have htu := (htrig_tendsto (max 1 Lu) (fun h => if h ∈ Finset.Ioo (-(Lu : ℤ)) Lu then cu h else 0) (le_max_left _ _)).eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))
  have htl := (htrig_tendsto (max 1 Ll) (fun h => if h ∈ Finset.Ioo (-(Ll : ℤ)) Ll then cl h else 0) (le_max_left _ _)).eventually
    (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4))
  have hsum_pad : ∀ (L : ℕ) (coef : ℤ → ℂ) (x : ℝ),
      ∑ h ∈ Finset.Ioo (-((max 1 L : ℕ) : ℤ)) ((max 1 L : ℕ) : ℤ),
        (if h ∈ Finset.Ioo (-(L : ℤ)) L then coef h else 0) * e ((h : ℝ) * x) =
      ∑ h ∈ Finset.Ioo (-(L : ℤ)) L, coef h * e ((h : ℝ) * x) := by
    intro L coef x
    have hsub : Finset.Ioo (-(L : ℤ)) L ⊆ Finset.Ioo (-((max 1 L : ℕ) : ℤ)) ((max 1 L : ℕ) : ℤ) := by
      intro h hh; simp only [Finset.mem_Ioo] at hh ⊢; omega
    simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  have htu' := htu.mono fun M hM => by
    simp_rw [hsum_pad] at hM
    exact hM
  have htl' := htl.mono fun M hM => by
    simp_rw [hsum_pad] at hM
    exact hM
  have h1 := Filter.eventually_ge_atTop (1 : ℕ)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (h1.and (htu'.and htl'))
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨hM1, huM, hlM⟩ := hM₀ M hM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  set cnt : ℝ := (((Finset.Icc 1 M).filter
    (fun m : ℕ => Int.fract (c0 * (m : ℝ) ^ α) < 1 / (d : ℝ))).card : ℝ)
  have hup : cnt ≤ ∑ m ∈ Finset.Icc 1 M,
      ((∑ h ∈ Finset.Ioo (-(Lu : ℤ)) Lu, cu h * e ((h : ℝ) * (c0 * (m : ℝ) ^ α + 1 / 4))).re + ε / 4) := by
    calc
      cnt = ∑ m ∈ Finset.Icc 1 M,
            if Int.fract (c0 * (m : ℝ) ^ α) < 1 / (d : ℝ) then (1 : ℝ) else 0 := by
          simp [cnt, Finset.sum_boole]
      _ ≤ ∑ m ∈ Finset.Icc 1 M, trapReal (1 / 4) (1 / 4 + 1 / (d : ℝ)) δ
            (c0 * (m : ℝ) ^ α + 1 / 4) := by
          refine Finset.sum_le_sum fun m _ => ?_
          split_ifs with hm
          · have ⟨hf1, hf2⟩ := (hshift_iff _).mp hm
            dsimp only [trapReal]
            have hn1 : ¬(Int.fract (c0 * (m : ℝ) ^ α + 1 / 4) ≤ 1 / 4 - δ) := by linarith
            by_cases heq : Int.fract (c0 * (m : ℝ) ^ α + 1 / 4) = 1 / 4
            · rw [ite_eq_right hn1, ite_eq_left heq.le, heq]; simp [div_self hδ.ne']
            · have hn2 : ¬(Int.fract (c0 * (m : ℝ) ^ α + 1 / 4) ≤ 1 / 4) :=
                fun hle => heq (le_antisymm hle hf1)
              rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_left hf2.le]
          · exact trapReal_nonneg _ _ _ hδ _
      _ ≤ _ := Finset.sum_le_sum fun m _ => by
          linarith [(abs_le.mp (hcu (c0 * (m : ℝ) ^ α + 1 / 4))).2]
  have hlo : ∑ m ∈ Finset.Icc 1 M,
      ((∑ h ∈ Finset.Ioo (-(Ll : ℤ)) Ll, cl h * e ((h : ℝ) * (c0 * (m : ℝ) ^ α + 1 / 4))).re - ε / 4) ≤ cnt := by
    calc
      _ ≤ ∑ m ∈ Finset.Icc 1 M, trapReal (1 / 4 + δ) (1 / 4 + 1 / (d : ℝ) - δ) δ
            (c0 * (m : ℝ) ^ α + 1 / 4) :=
          Finset.sum_le_sum fun m _ => by
            linarith [(abs_le.mp (hcl (c0 * (m : ℝ) ^ α + 1 / 4))).1]
      _ ≤ ∑ m ∈ Finset.Icc 1 M,
            if Int.fract (c0 * (m : ℝ) ^ α) < 1 / (d : ℝ) then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun m _ => ?_
          split_ifs with hm
          · exact trapReal_le_one _ _ _ hδ _
          · have hnot : ¬(1 / 4 ≤ Int.fract (c0 * (m : ℝ) ^ α + 1 / 4) ∧
                Int.fract (c0 * (m : ℝ) ^ α + 1 / 4) < 1 / 4 + 1 / (d : ℝ)) :=
              fun h => hm ((hshift_iff _).mpr h)
            dsimp only [trapReal]
            by_cases hlt : Int.fract (c0 * (m : ℝ) ^ α + 1 / 4) < 1 / 4
            · rw [ite_eq_left (by linarith)]
            · have hge : 1 / 4 + 1 / (d : ℝ) ≤ Int.fract (c0 * (m : ℝ) ^ α + 1 / 4) := by
                push Not at hnot; exact hnot (not_lt.mp hlt)
              have hn1 : ¬(Int.fract (c0 * (m : ℝ) ^ α + 1 / 4) ≤ 1 / 4 + δ - δ) := by linarith
              have hn2 : ¬(Int.fract (c0 * (m : ℝ) ^ α + 1 / 4) ≤ 1 / 4 + δ) := by linarith
              have hn3 : ¬(Int.fract (c0 * (m : ℝ) ^ α + 1 / 4) ≤ 1 / 4 + 1 / (d : ℝ) - δ) := by linarith
              by_cases heq : Int.fract (c0 * (m : ℝ) ^ α + 1 / 4) = 1 / 4 + 1 / (d : ℝ)
              · rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3,
                  ite_eq_left (by linarith : Int.fract (c0 * (m : ℝ) ^ α + 1 / 4) ≤ 1 / 4 + 1 / (d : ℝ) - δ + δ), heq]
                have hzero : (1 / 4 + 1 / (d : ℝ) - δ + δ - (1 / 4 + 1 / (d : ℝ))) / δ = 0 := by ring
                rw [hzero]
              · rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3,
                  ite_eq_right (fun h => heq (le_antisymm (by linarith only [h]) hge))]
      _ = cnt := by simp [cnt, Finset.sum_boole]
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hup
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hlo
  have hup_div : cnt / (M : ℝ) ≤
      (∑ m ∈ Finset.Icc 1 M,
        (∑ h ∈ Finset.Ioo (-(Lu : ℤ)) Lu, cu h * e ((h : ℝ) * (c0 * (m : ℝ) ^ α + 1 / 4))).re) / (M : ℝ) +
      ε / 4 := by
    rw [div_le_iff₀ hMpos, add_mul, div_mul_cancel₀ _ hMpos.ne']; linarith
  have hlo_div :
      (∑ m ∈ Finset.Icc 1 M,
        (∑ h ∈ Finset.Ioo (-(Ll : ℤ)) Ll, cl h * e ((h : ℝ) * (c0 * (m : ℝ) ^ α + 1 / 4))).re) / (M : ℝ) -
      ε / 4 ≤ cnt / (M : ℝ) := by
    rw [le_div_iff₀ hMpos, sub_mul, div_mul_cancel₀ _ hMpos.ne']; linarith
  have hcu0_re : (if (0 : ℤ) ∈ Finset.Ioo (-(Lu : ℤ)) Lu then cu 0 else 0).re =
      if 0 < Lu then 1 / (d : ℝ) + δ else 0 := by
    by_cases hL : 0 < Lu
    · have hmem : (0 : ℤ) ∈ Finset.Ioo (-(Lu : ℤ)) Lu := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      rw [ite_eq_left hmem, ite_eq_left hL, hcu0]; simp only [Complex.ofReal_re]; ring
    · have hnot : (0 : ℤ) ∉ Finset.Ioo (-(Lu : ℤ)) Lu := by simp only [Finset.mem_Ioo]; omega
      rw [ite_eq_right hnot, ite_eq_right hL]; rfl
  have hcl0_re : (if (0 : ℤ) ∈ Finset.Ioo (-(Ll : ℤ)) Ll then cl 0 else 0).re =
      if 0 < Ll then 1 / (d : ℝ) - δ else 0 := by
    by_cases hL : 0 < Ll
    · have hmem : (0 : ℤ) ∈ Finset.Ioo (-(Ll : ℤ)) Ll := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
      rw [ite_eq_left hmem, ite_eq_left hL, hcl0]; simp only [Complex.ofReal_re]; ring
    · have hnot : (0 : ℤ) ∉ Finset.Ioo (-(Ll : ℤ)) Ll := by simp only [Finset.mem_Ioo]; omega
      rw [ite_eq_right hnot, ite_eq_right hL]; rfl
  have hLu_pos : 0 < Lu := by
    by_contra h0; push Not at h0; have hL0 : Lu = 0 := by omega
    have hbad := hcu (1 / 4)
    have htr : trapReal (1 / 4) (1 / 4 + 1 / (d : ℝ)) δ (1 / 4) = 1 := by
      rw [trapReal_of_mem_Icc _ _ _ (by norm_num) (by norm_num)]
      rw [ite_eq_right (by linarith : ¬((1 / 4 : ℝ) ≤ 1 / 4 - δ)), ite_eq_left le_rfl]; field_simp [hδ.ne']; ring
    rw [hL0] at hbad; simp only [Nat.cast_zero, neg_zero, Finset.Ioo_self, Finset.sum_empty,
      Complex.zero_re, sub_zero, htr, abs_one] at hbad; linarith
  have hLl_pos : 0 < Ll := by
    by_contra h0; push Not at h0; have hL0 : Ll = 0 := by omega
    have hbad := hcl (1 / 4 + δ)
    have htr : trapReal (1 / 4 + δ) (1 / 4 + 1 / (d : ℝ) - δ) δ (1 / 4 + δ) = 1 := by
      rw [trapReal_of_mem_Icc _ _ _ (by linarith) (by linarith)]
      rw [ite_eq_right (by linarith : ¬((1 / 4 + δ : ℝ) ≤ 1 / 4 + δ - δ)), ite_eq_left le_rfl]; field_simp [hδ.ne']; ring
    rw [hL0] at hbad; simp only [Nat.cast_zero, neg_zero, Finset.Ioo_self, Finset.sum_empty,
      Complex.zero_re, sub_zero, htr, abs_one] at hbad; linarith
  rw [Real.dist_eq] at huM hlM
  rw [hcu0_re, ite_eq_left hLu_pos] at huM
  rw [hcl0_re, ite_eq_left hLl_pos] at hlM
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [(abs_lt.mp hlM).1]
  · linarith [(abs_lt.mp huM).2]

end JSP000954
