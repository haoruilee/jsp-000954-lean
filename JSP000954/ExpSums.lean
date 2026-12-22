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

public import Mathlib

@[expose] public section

/-!
# Elementary Exponential-Sum Tools for JSP-000954

Provides:
- Additive character `e x = exp (2 * π * I * x)` and basic identities.
- Fejér kernel upper bounds for counting points with `Int.fract (a m) < δ`.
- Kusmin–Landau lemma for monotone phase increments in `[δ, 1/2]`.
- Second-derivative exponential-sum test.
- Weyl differencing inequality.
- Recursive `HasDerivBound` predicate and elementary `(j + 2)`-th derivative test.
- Specialization to power phases `x ↦ c * x ^ β` with `β ∉ ℤ`.
-/

namespace JSP000954

open Finset Filter Set
open scoped Topology BigOperators

/-- Standard additive character $e(x) = e^{2\pi i x}$. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

lemma e_zero : e 0 = 1 := by simp [e]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma e_neg (x : ℝ) : e (-x) = star (e x) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]

lemma e_sub (x y : ℝ) : e (x - y) = e x * star (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

lemma e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_add_int (x : ℝ) (n : ℤ) : e (x + n) = e x := by
  rw [e_add, e_int, mul_one]

lemma e_sub_int (x : ℝ) (n : ℤ) : e (x - n) = e x := by
  rw [sub_eq_add_neg, ← Int.cast_neg, e_add_int]

lemma e_fract (x : ℝ) : e (Int.fract x) = e x := by
  rw [Int.fract, e_sub_int]

lemma re_e (x : ℝ) : (e x).re = Real.cos (2 * Real.pi * x) := by
  unfold e
  have h : (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

lemma im_e (x : ℝ) : (e x).im = Real.sin (2 * Real.pi * x) := by
  unfold e
  have h : (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_im]

lemma e_ne_one_of_mem_Ioc {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) : e x ≠ 1 := by
  intro heq
  have hre := congrArg Complex.re heq
  rw [re_e, Complex.one_re] at hre
  have hpos : 0 < 2 * Real.pi * x := by positivity
  have hle : 2 * Real.pi * x ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hlt : Real.cos (2 * Real.pi * x) < Real.cos 0 :=
    Real.strictAntiOn_cos (by constructor <;> linarith [Real.pi_pos])
      (by constructor <;> linarith [Real.pi_pos]) hpos
  rw [Real.cos_zero] at hlt
  linarith

lemma e_mul_nat (k : ℕ) (x : ℝ) : e (k * x) = (e x) ^ k := by
  induction k with
  | zero => simp [e_zero]
  | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, e_add, ih, pow_succ]

lemma e_mul_int (h : ℤ) (x : ℝ) : e (h * x) = (e x) ^ h := by
  cases h with
  | ofNat k => simp [e_mul_nat]
  | negSucc k =>
      have : (Int.negSucc k : ℝ) * x = -(((k + 1 : ℕ) : ℝ) * x) := by push_cast; ring
      rw [this, e_neg, e_mul_nat, zpow_negSucc, Complex.star_def]
      have hinv : (e x)⁻¹ = (starRingEnd ℂ) (e x) := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, norm_e]; simp
      rw [← inv_pow, hinv, ← map_pow]

/-- Real-valued Fejér kernel $F_L(x) = \frac{1}{L} \left|\sum_{k=0}^{L-1} e(kx)\right|^2$. -/
noncomputable def fejer (L : ℕ) (x : ℝ) : ℝ :=
  (1 / (L : ℝ)) * ‖∑ k ∈ Finset.range L, e (k * x)‖ ^ 2

lemma fejer_nonneg (L : ℕ) (x : ℝ) : 0 ≤ fejer L x := by
  unfold fejer; positivity

lemma fejer_add_int (L : ℕ) (x : ℝ) (n : ℤ) : fejer L (x + n) = fejer L x := by
  unfold fejer
  congr 3
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (k : ℝ) * (x + n) = (k : ℝ) * x + (((k : ℤ) * n : ℤ) : ℝ) := by push_cast; ring
  rw [this, e_add_int]

lemma fejer_fract (L : ℕ) (x : ℝ) : fejer L (Int.fract x) = fejer L x := by
  have := fejer_add_int L (Int.fract x) ⌊x⌋
  rw [Int.fract_add_floor] at this
  exact this.symm

lemma fejer_eq_sum {L : ℕ} (hL : 1 ≤ L) (x : ℝ) :
    ((fejer L x : ℝ) : ℂ) =
      ∑ h ∈ Finset.Ioo (-(L : ℤ)) L, ((1 - |(h : ℝ)| / (L : ℝ) : ℝ) : ℂ) * e (h * x) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hsq : ((‖∑ k ∈ Finset.range L, e (k * x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L, e (((j : ℤ) - (k : ℤ) : ℤ) * x) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, map_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [← Complex.star_def, ← e_neg, ← e_add]
    congr 1; push_cast; ring
  have hcount : ∀ h ∈ Finset.Ioo (-(L : ℤ)) L,
      ((Finset.range L ×ˢ Finset.range L).filter
        (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = h)).card = L - h.natAbs := by
    intro h hh
    simp only [Finset.mem_Ioo] at hh
    by_cases hpos : 0 ≤ h
    · set a := h.toNat
      have ha : (a : ℤ) = h := Int.toNat_of_nonneg hpos
      have habs : h.natAbs = a := by omega
      rw [habs, ← Finset.card_range (L - a)]
      refine Finset.card_bij (fun (p : ℕ × ℕ) _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        exact Prod.ext (by omega) heq
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨(k + a, k), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
    · set a := (-h).toNat
      have ha : (a : ℤ) = -h := Int.toNat_of_nonneg (by omega)
      have habs : h.natAbs = a := by omega
      rw [habs, ← Finset.card_range (L - a)]
      refine Finset.card_bij (fun (p : ℕ × ℕ) _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        exact Prod.ext heq (by omega)
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨(j, j + a), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
  have hgroup :
      ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range L, e (((j : ℤ) - (k : ℤ) : ℤ) * x) =
      ∑ h ∈ Finset.Ioo (-(L : ℤ)) L, ((L - h.natAbs : ℕ) : ℂ) * e (h * x) := by
    rw [← Finset.sum_product']
    have hmap : ∀ p ∈ Finset.range L ×ˢ Finset.range L,
        (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Ioo (-(L : ℤ)) L := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ioo] at hp ⊢
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl ?_
    intro h hh
    calc
      ∑ p ∈ (Finset.range L ×ˢ Finset.range L).filter
          (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = h), e (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) * x)
        = ∑ _p ∈ (Finset.range L ×ˢ Finset.range L).filter
            (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = h), e (h * x) := by
          refine Finset.sum_congr rfl ?_
          intro p hp
          simp only [Finset.mem_filter] at hp
          rw [hp.2]
      _ = ((L - h.natAbs : ℕ) : ℂ) * e (h * x) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcount h hh]
  unfold fejer
  rw [Complex.ofReal_mul, hsq, hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro h hh
  simp only [Finset.mem_Ioo] at hh
  have hle : h.natAbs ≤ L := by omega
  have hcast : ((L - h.natAbs : ℕ) : ℝ) = (L : ℝ) - |(h : ℝ)| := by
    rw [Nat.cast_sub hle]
    congr 1
    rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
  rw [← mul_assoc]
  congr 1
  have : ((1 / (L : ℝ) : ℝ) : ℂ) * ((L - h.natAbs : ℕ) : ℂ) =
      (((1 / (L : ℝ)) * ((L - h.natAbs : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [this, hcast]
  congr 1
  field_simp

lemma fejer_ge_of_abs_le {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx : |x| ≤ 1 / (6 * (L : ℝ))) :
    (L : ℝ) / 4 ≤ fejer L x := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hre : (L : ℝ) / 2 ≤ (∑ k ∈ Finset.range L, e (k * x)).re := by
    rw [Complex.re_sum]
    calc
      (L : ℝ) / 2 = ∑ _k ∈ Finset.range L, (1 / 2 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ k ∈ Finset.range L, (e (k * x)).re := by
        refine Finset.sum_le_sum ?_
        intro k hk
        rw [re_e]
        have hklt : (k : ℝ) ≤ L := by
          have := Finset.mem_range.mp hk
          exact_mod_cast this.le
        have harg : |2 * Real.pi * ((k : ℝ) * x)| ≤ Real.pi / 3 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg k)]
          calc
            2 * Real.pi * ((k : ℝ) * |x|) ≤ 2 * Real.pi * ((L : ℝ) * (1 / (6 * (L : ℝ)))) := by
              gcongr
            _ = Real.pi / 3 := by field_simp; ring
        have hcos : Real.cos (Real.pi / 3) ≤ Real.cos (2 * Real.pi * ((k : ℝ) * x)) := by
          rw [← Real.cos_abs (2 * Real.pi * ((k : ℝ) * x))]
          exact Real.antitoneOn_cos
            (by constructor; exact abs_nonneg _; linarith [Real.pi_pos])
            (by constructor <;> linarith [Real.pi_pos]) harg
        rwa [Real.cos_pi_div_three] at hcos
  have hnorm : (L : ℝ) / 2 ≤ ‖∑ k ∈ Finset.range L, e (k * x)‖ :=
    hre.trans (Complex.re_le_norm _)
  unfold fejer
  have hsq : ((L : ℝ) / 2) ^ 2 ≤ ‖∑ k ∈ Finset.range L, e (k * x)‖ ^ 2 := by
    nlinarith
  calc
    (L : ℝ) / 4 = (1 / (L : ℝ)) * ((L : ℝ) / 2) ^ 2 := by field_simp; ring
    _ ≤ (1 / (L : ℝ)) * ‖∑ k ∈ Finset.range L, e (k * x)‖ ^ 2 := by gcongr

/-- Fejér sum upper bound over any shifted interval of width `1 / (3L)`. -/
lemma sum_fejer_le (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∑ m ∈ s, fejer L (a m - t) ≤
      (s.card : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 L, ‖∑ m ∈ s, e ((h : ℝ) * a m)‖ := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hsum_eq : ((∑ m ∈ s, fejer L (a m - t) : ℝ) : ℂ) =
      ∑ h ∈ Finset.Ioo (-(L : ℤ)) L,
        ((1 - |(h : ℝ)| / (L : ℝ) : ℝ) : ℂ) * e (-(h : ℝ) * t) *
          ∑ m ∈ s, e ((h : ℝ) * a m) := by
    push_cast
    conv_lhs =>
      arg 2; ext m
      rw [fejer_eq_sum hL]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro h _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    have : (h : ℝ) * (a m - t) = -(h : ℝ) * t + (h : ℝ) * a m := by ring
    rw [this, e_add, mul_assoc]
    simp [Complex.ofReal_sub, Complex.ofReal_div]
  have hle : ∑ m ∈ s, fejer L (a m - t) ≤
      ∑ h ∈ Finset.Ioo (-(L : ℤ)) L,
        (1 - |(h : ℝ)| / (L : ℝ)) * ‖∑ m ∈ s, e ((h : ℝ) * a m)‖ := by
    have hre : ∑ m ∈ s, fejer L (a m - t) =
        (((∑ m ∈ s, fejer L (a m - t) : ℝ) : ℂ)).re := by simp
    rw [hre]
    refine (Complex.re_le_norm _).trans ?_
    rw [hsum_eq]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum ?_
    intro h hh
    simp only [Finset.mem_Ioo] at hh
    have hw : 0 ≤ 1 - |(h : ℝ)| / (L : ℝ) := by
      have h1 : |(h : ℝ)| ≤ (L : ℝ) := by
        rw [← Int.cast_abs]
        have : |h| ≤ (L : ℤ) := abs_le.mpr ⟨hh.1.le, hh.2.le⟩
        exact_mod_cast this
      have : |(h : ℝ)| / (L : ℝ) ≤ 1 := (div_le_one hLpos).mpr h1
      linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, norm_e, mul_one]
  refine hle.trans ?_
  -- Split `Ioo (-L) L` into `0`, `Ico 1 L`, and negative mirror
  have hneg : ∀ h ∈ Finset.Ico 1 L,
      ‖∑ m ∈ s, e ((-((h : ℤ)) : ℝ) * a m)‖ = ‖∑ m ∈ s, e ((h : ℝ) * a m)‖ := by
    intro h _
    have : ∑ m ∈ s, e ((-((h : ℤ)) : ℝ) * a m) = star (∑ m ∈ s, e ((h : ℝ) * a m)) := by
      rw [star_sum]
      refine Finset.sum_congr rfl ?_
      intro m _
      simp [← e_neg]
    rw [this, norm_star]
  have hsplit :
      ∑ h ∈ Finset.Ioo (-(L : ℤ)) L,
        (1 - |(h : ℝ)| / (L : ℝ)) * ‖∑ m ∈ s, e ((h : ℝ) * a m)‖ =
      (s.card : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 L,
        (1 - (h : ℝ) / (L : ℝ)) * ‖∑ m ∈ s, e ((h : ℝ) * a m)‖ := by
    have hset : Finset.Ioo (-(L : ℤ)) L =
        insert (0 : ℤ) (((Finset.Ico 1 L).image (fun h : ℕ => (h : ℤ))) ∪
          ((Finset.Ico 1 L).image (fun h : ℕ => -(h : ℤ)))) := by
      ext x
      simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, Finset.mem_Ico]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · left; exact hx0
        · right
          by_cases hxp : 0 < x
          · left; exact ⟨x.toNat, by omega, by omega⟩
          · right; exact ⟨(-x).toNat, by omega, by omega⟩
      · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have h0not : (0 : ℤ) ∉ ((Finset.Ico 1 L).image (fun h : ℕ => (h : ℤ))) ∪
        ((Finset.Ico 1 L).image (fun h : ℕ => -(h : ℤ))) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
      push Not
      constructor <;> intro k hk <;> omega
    have hdisj : Disjoint ((Finset.Ico 1 L).image (fun h : ℕ => (h : ℤ)))
        ((Finset.Ico 1 L).image (fun h : ℕ => -(h : ℤ))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_Ico] at hx1 hx2
      obtain ⟨k₁, hk₁, rfl⟩ := hx1
      obtain ⟨k₂, hk₂, heq⟩ := hx2
      omega
    have h0term : (1 - |((0 : ℤ) : ℝ)| / (L : ℝ)) *
        ‖∑ m ∈ s, e (((0 : ℤ) : ℝ) * a m)‖ = (s.card : ℝ) := by
      simp [e_zero]
    rw [hset, Finset.sum_insert h0not, Finset.sum_union hdisj,
      Finset.sum_image (by intro a _ b _ h; dsimp at h; exact_mod_cast h),
      Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
    rw [h0term]
    have hpos_eq : ∑ x ∈ Finset.Ico 1 L,
        (1 - |(((x : ℤ)) : ℝ)| / (L : ℝ)) * ‖∑ m ∈ s, e ((((x : ℤ)) : ℝ) * a m)‖ =
        ∑ x ∈ Finset.Ico 1 L, (1 - (x : ℝ) / (L : ℝ)) * ‖∑ m ∈ s, e ((x : ℝ) * a m)‖ := by
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg x)]
    have hneg_eq : ∑ x ∈ Finset.Ico 1 L,
        (1 - |(((-(x : ℤ)) : ℤ) : ℝ)| / (L : ℝ)) * ‖∑ m ∈ s, e ((((-(x : ℤ)) : ℤ) : ℝ) * a m)‖ =
        ∑ x ∈ Finset.Ico 1 L, (1 - (x : ℝ) / (L : ℝ)) * ‖∑ m ∈ s, e ((x : ℝ) * a m)‖ := by
      refine Finset.sum_congr rfl ?_
      intro x hx
      have h2 := hneg x hx
      have habs : |(((-(x : ℤ)) : ℤ) : ℝ)| = (x : ℝ) := by
        rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg x)]
      rw [habs, Int.cast_neg]
      exact congrArg ((1 - (x : ℝ) / (L : ℝ)) * ·) h2
    rw [hpos_eq, hneg_eq]
    ring
  rw [hsplit]
  gcongr with h _
  have : 0 ≤ (h : ℝ) / (L : ℝ) := by positivity
  calc
    (1 - (h : ℝ) / (L : ℝ)) * ‖∑ m ∈ s, e ((h : ℝ) * a m)‖
      ≤ 1 * ‖∑ m ∈ s, e ((h : ℝ) * a m)‖ := by gcongr; linarith
    _ = ‖∑ m ∈ s, e ((h : ℝ) * a m)‖ := one_mul _

/-- Fejér upper bound for `#{m ∈ s | fract(a m) < δ}` whenever `δ ≤ 1 / (3L)`. -/
lemma card_fract_lt_le_fejer (s : Finset ℕ) (a : ℕ → ℝ) {L : ℕ} (hL : 1 ≤ L)
    {δ : ℝ} (hδ : δ ≤ 1 / (3 * (L : ℝ))) :
    ((s.filter fun m => Int.fract (a m) < δ).card : ℝ) ≤
      (4 / (L : ℝ)) * (s.card : ℝ) +
        (8 / (L : ℝ)) * ∑ h ∈ Finset.Ico 1 L, ‖∑ m ∈ s, e ((h : ℝ) * a m)‖ := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hpoint : ((s.filter fun m => Int.fract (a m) < δ).card : ℝ) ≤
      ∑ m ∈ s, (4 / (L : ℝ)) * fejer L (a m - 1 / (6 * (L : ℝ))) := by
    calc
      ((s.filter fun m => Int.fract (a m) < δ).card : ℝ)
        = ∑ m ∈ s.filter (fun m => Int.fract (a m) < δ), (1 : ℝ) := by simp
      _ ≤ ∑ m ∈ s.filter (fun m => Int.fract (a m) < δ),
            (4 / (L : ℝ)) * fejer L (a m - 1 / (6 * (L : ℝ))) := by
          refine Finset.sum_le_sum ?_
          intro m hm
          have hfm := (Finset.mem_filter.mp hm).2
          have hf0 : 0 ≤ Int.fract (a m) := Int.fract_nonneg _
          have habs : |Int.fract (a m) - 1 / (6 * (L : ℝ))| ≤ 1 / (6 * (L : ℝ)) := by
            rw [abs_le]
            constructor <;> linarith [show 1 / (3 * (L : ℝ)) = 2 * (1 / (6 * (L : ℝ))) by ring]
          have hper : fejer L (a m - 1 / (6 * (L : ℝ))) =
              fejer L (Int.fract (a m) - 1 / (6 * (L : ℝ))) := by
            have := fejer_add_int L (Int.fract (a m) - 1 / (6 * (L : ℝ))) ⌊a m⌋
            have heq : Int.fract (a m) - 1 / (6 * (L : ℝ)) + ⌊a m⌋ = a m - 1 / (6 * (L : ℝ)) := by
              linarith [Int.fract_add_floor (a m)]
            rw [heq] at this
            exact this
          rw [hper]
          have hge := fejer_ge_of_abs_le hL habs
          calc
            (1 : ℝ) = (4 / (L : ℝ)) * ((L : ℝ) / 4) := by field_simp
            _ ≤ (4 / (L : ℝ)) * fejer L (Int.fract (a m) - 1 / (6 * (L : ℝ))) := by gcongr
      _ ≤ ∑ m ∈ s, (4 / (L : ℝ)) * fejer L (a m - 1 / (6 * (L : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro m _ _
          exact mul_nonneg (by positivity) (fejer_nonneg _ _)
  refine hpoint.trans ?_
  rw [← Finset.mul_sum]
  have hs := sum_fejer_le s a (1 / (6 * (L : ℝ))) hL
  calc
    (4 / (L : ℝ)) * ∑ m ∈ s, fejer L (a m - 1 / (6 * (L : ℝ)))
      ≤ (4 / (L : ℝ)) *
          ((s.card : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 L, ‖∑ m ∈ s, e ((h : ℝ) * a m)‖) := by gcongr
    _ = (4 / (L : ℝ)) * (s.card : ℝ) +
          (8 / (L : ℝ)) * ∑ h ∈ Finset.Ico 1 L, ‖∑ m ∈ s, e ((h : ℝ) * a m)‖ := by ring

/-- Covering `[0, 1/d)` by three shifted Fejér bumps of width `1 / (3d)`. -/
lemma card_fract_lt_le_fejer_cover (s : Finset ℕ) (a : ℕ → ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ((s.filter fun m => Int.fract (a m) < 1 / (d : ℝ)).card : ℝ) ≤
      (12 / (d : ℝ)) * (s.card : ℝ) +
        (24 / (d : ℝ)) * ∑ h ∈ Finset.Ico 1 d, ‖∑ m ∈ s, e ((h : ℝ) * a m)‖ := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hpoint : ((s.filter fun m => Int.fract (a m) < 1 / (d : ℝ)).card : ℝ) ≤
      ∑ j ∈ Finset.range 3,
        (4 / (d : ℝ)) * ∑ m ∈ s, fejer d (a m - ((2 * (j : ℝ) + 1) / (6 * (d : ℝ)))) := by
    have h1 : ∀ m ∈ s.filter (fun m => Int.fract (a m) < 1 / (d : ℝ)),
        (1 : ℝ) ≤ ∑ j ∈ Finset.range 3,
          (4 / (d : ℝ)) * fejer d (a m - ((2 * (j : ℝ) + 1) / (6 * (d : ℝ)))) := by
      intro m hm
      have hfm := (Finset.mem_filter.mp hm).2
      have hf0 : 0 ≤ Int.fract (a m) := Int.fract_nonneg _
      have hper : ∀ t : ℝ, fejer d (a m - t) = fejer d (Int.fract (a m) - t) := by
        intro t
        have := fejer_add_int d (Int.fract (a m) - t) ⌊a m⌋
        have heq : Int.fract (a m) - t + ⌊a m⌋ = a m - t := by
          linarith [Int.fract_add_floor (a m)]
        rwa [heq] at this
      have hchoose : ∃ j ∈ Finset.range 3,
          |Int.fract (a m) - (2 * (j : ℝ) + 1) / (6 * (d : ℝ))| ≤ 1 / (6 * (d : ℝ)) := by
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
        by_cases h1 : Int.fract (a m) ≤ 1 / (3 * (d : ℝ))
        · refine ⟨0, by decide, ?_⟩
          rw [abs_le]; push_cast
          have h1' : Int.fract (a m) ≤ 2 / (6 * (d : ℝ)) := by
            convert h1 using 1; ring
          have hsub : (2 * (0 : ℝ) + 1) / (6 * (d : ℝ)) = 1 / (6 * (d : ℝ)) := by ring
          constructor
          · linarith [show 0 ≤ 1 / (6 * (d : ℝ)) by positivity]
          · linarith [show 2 / (6 * (d : ℝ)) = 2 * (1 / (6 * (d : ℝ))) by ring]
        · by_cases h2 : Int.fract (a m) ≤ 2 / (3 * (d : ℝ))
          · refine ⟨1, by decide, ?_⟩
            rw [abs_le]; push_cast
            have h1' : 2 / (6 * (d : ℝ)) < Int.fract (a m) := by
              have : 1 / (3 * (d : ℝ)) = 2 / (6 * (d : ℝ)) := by ring
              linarith
            have h2' : Int.fract (a m) ≤ 4 / (6 * (d : ℝ)) := by
              convert h2 using 1; ring
            have hsub1 : (2 * (1 : ℝ) + 1) / (6 * (d : ℝ)) - 1 / (6 * (d : ℝ)) = 2 / (6 * (d : ℝ)) := by ring
            have hsub2 : (2 * (1 : ℝ) + 1) / (6 * (d : ℝ)) + 1 / (6 * (d : ℝ)) = 4 / (6 * (d : ℝ)) := by ring
            constructor <;> linarith
          · refine ⟨2, by decide, ?_⟩
            rw [abs_le]; push_cast
            have h2' : 4 / (6 * (d : ℝ)) < Int.fract (a m) := by
              have : 2 / (3 * (d : ℝ)) = 4 / (6 * (d : ℝ)) := by ring
              linarith
            have h3' : Int.fract (a m) < 6 / (6 * (d : ℝ)) := by
              convert hfm using 1; ring
            have hsub1 : (2 * (2 : ℝ) + 1) / (6 * (d : ℝ)) - 1 / (6 * (d : ℝ)) = 4 / (6 * (d : ℝ)) := by ring
            have hsub2 : (2 * (2 : ℝ) + 1) / (6 * (d : ℝ)) + 1 / (6 * (d : ℝ)) = 6 / (6 * (d : ℝ)) := by ring
            constructor <;> linarith
      obtain ⟨j, hj, habs⟩ := hchoose
      have hsingle : (1 : ℝ) ≤
          (4 / (d : ℝ)) * fejer d (a m - (2 * (j : ℝ) + 1) / (6 * (d : ℝ))) := by
        rw [hper]
        have hge := fejer_ge_of_abs_le hd habs
        calc
          (1 : ℝ) = (4 / (d : ℝ)) * ((d : ℝ) / 4) := by field_simp
          _ ≤ (4 / (d : ℝ)) * fejer d (Int.fract (a m) - (2 * (j : ℝ) + 1) / (6 * (d : ℝ))) := by
            gcongr
      refine hsingle.trans ?_
      exact Finset.single_le_sum (f := fun i : ℕ => (4 / (d : ℝ)) * fejer d (a m - (2 * (i : ℝ) + 1) / (6 * (d : ℝ))))
        (fun i _ => mul_nonneg (by positivity) (fejer_nonneg _ _)) hj
    calc
      ((s.filter fun m => Int.fract (a m) < 1 / (d : ℝ)).card : ℝ)
        = ∑ m ∈ s.filter (fun m => Int.fract (a m) < 1 / (d : ℝ)), (1 : ℝ) := by simp
      _ ≤ ∑ m ∈ s.filter (fun m => Int.fract (a m) < 1 / (d : ℝ)),
            ∑ j ∈ Finset.range 3,
              (4 / (d : ℝ)) * fejer d (a m - (2 * (j : ℝ) + 1) / (6 * (d : ℝ))) :=
          Finset.sum_le_sum h1
      _ ≤ ∑ m ∈ s, ∑ j ∈ Finset.range 3,
            (4 / (d : ℝ)) * fejer d (a m - (2 * (j : ℝ) + 1) / (6 * (d : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (fejer_nonneg _ _)
      _ = ∑ j ∈ Finset.range 3, (4 / (d : ℝ)) *
            ∑ m ∈ s, fejer d (a m - (2 * (j : ℝ) + 1) / (6 * (d : ℝ))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  refine hpoint.trans ?_
  calc
    ∑ j ∈ Finset.range 3, (4 / (d : ℝ)) *
        ∑ m ∈ s, fejer d (a m - (2 * (j : ℝ) + 1) / (6 * (d : ℝ)))
      ≤ ∑ _j ∈ Finset.range 3, (4 / (d : ℝ)) *
          ((s.card : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 d, ‖∑ m ∈ s, e ((h : ℝ) * a m)‖) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hs := sum_fejer_le s a ((2 * (j : ℝ) + 1) / (6 * (d : ℝ))) hd
        gcongr
    _ = (12 / (d : ℝ)) * (s.card : ℝ) +
          (24 / (d : ℝ)) * ∑ h ∈ Finset.Ico 1 d, ‖∑ m ∈ s, e ((h : ℝ) * a m)‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Elementary Kusmin–Landau lemma for monotone increments in `[δ, 1/2]`. -/
lemma kusmin_landau_pos (a : ℕ → ℝ) (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hlo : ∀ m, m + 1 < n → δ ≤ a (m + 1) - a m)
    (hhi : ∀ m, m + 1 < n → a (m + 1) - a m ≤ 1 / 2)
    (hmono : (∀ m₁ m₂, m₁ ≤ m₂ → m₂ + 1 < n → a (m₁ + 1) - a m₁ ≤ a (m₂ + 1) - a m₂) ∨
      (∀ m₁ m₂, m₁ ≤ m₂ → m₂ + 1 < n → a (m₂ + 1) - a m₂ ≤ a (m₁ + 1) - a m₁)) :
    ‖∑ m ∈ Finset.range n, e (a m)‖ ≤ 2 / δ := by
  by_cases hn2 : n < 2
  · have htriv : ‖∑ m ∈ Finset.range n, e (a m)‖ ≤ n := by
      refine (norm_sum_le _ _).trans ?_
      simp [norm_e]
    have h1 : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
    have : (1 : ℝ) ≤ 2 / δ := by
      rw [le_div_iff₀ hδ0]; linarith
    linarith
  set M := n - 1 with hM_def
  have hM1 : 1 ≤ M := by omega
  have hn_eq : n = M + 1 := by omega
  -- Define Δ m = a (m+1) - a m and w m = 1 / (1 - e (Δ m))
  let Δ : ℕ → ℝ := fun m => a (m + 1) - a m
  let w : ℕ → ℂ := fun m => (1 - e (Δ m))⁻¹
  have hsin_ge : ∀ x : ℝ, δ ≤ x → x ≤ 1 / 2 → 2 * δ ≤ Real.sin (Real.pi * x) := by
    intro x hx0 hx1
    have h1 := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (by linarith : 0 ≤ x)) (by nlinarith [Real.pi_pos])
    have h2 : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp [Real.pi_ne_zero]
    linarith
  have hw_formula : ∀ m < M,
      w m = (1 / 2 : ℂ) + (Complex.I / 2) *
        ((Real.cos (Real.pi * Δ m) / Real.sin (Real.pi * Δ m) : ℝ) : ℂ) := by
    intro m hm
    have hΔ0 : δ ≤ Δ m := hlo m (by omega)
    have hΔ1 : Δ m ≤ 1 / 2 := hhi m (by omega)
    have hsinpos : 0 < Real.sin (Real.pi * Δ m) := by linarith [hsin_ge (Δ m) hΔ0 hΔ1]
    have hne : 1 - e (Δ m) ≠ 0 := sub_ne_zero.mpr (e_ne_one_of_mem_Ioc (by linarith) hΔ1).symm
    have hprod : (1 - e (Δ m)) *
        ((1 / 2 : ℂ) + (Complex.I / 2) *
          ((Real.cos (Real.pi * Δ m) / Real.sin (Real.pi * Δ m) : ℝ) : ℂ)) = 1 := by
      have hreim : e (Δ m) = (Real.cos (2 * Real.pi * Δ m) : ℂ) +
          Complex.I * (Real.sin (2 * Real.pi * Δ m) : ℂ) := by
        apply Complex.ext
        · rw [re_e, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]; ring
        · rw [im_e, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]; ring
      have hcos2 : Real.cos (2 * Real.pi * Δ m) = 1 - 2 * Real.sin (Real.pi * Δ m) ^ 2 := by
        rw [show 2 * Real.pi * Δ m = 2 * (Real.pi * Δ m) by ring, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (Real.pi * Δ m)]
      have hsin2 : Real.sin (2 * Real.pi * Δ m) =
          2 * Real.sin (Real.pi * Δ m) * Real.cos (Real.pi * Δ m) := by
        rw [show 2 * Real.pi * Δ m = 2 * (Real.pi * Δ m) by ring, Real.sin_two_mul]
      rw [hreim, hcos2, hsin2]
      have hsinC : (Real.sin (Real.pi * Δ m) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinpos.ne'
      have h2s : (2 * (Real.sin (Real.pi * Δ m) : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hsinC
      have hfrac : (1 / 2 : ℂ) + (Complex.I / 2) *
          ((Real.cos (Real.pi * Δ m) / Real.sin (Real.pi * Δ m) : ℝ) : ℂ) =
          ((Real.sin (Real.pi * Δ m) : ℂ) + Complex.I * (Real.cos (Real.pi * Δ m) : ℂ)) /
            (2 * (Real.sin (Real.pi * Δ m) : ℂ)) := by
        rw [Complex.ofReal_div]
        field_simp [hsinC]
      rw [hfrac, ← mul_div_assoc, div_eq_iff h2s, one_mul]
      have hpyth : (Real.sin (Real.pi * Δ m) : ℂ) ^ 2 + (Real.cos (Real.pi * Δ m) : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi * Δ m)
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one]
      have h2cast : ((2 : ℝ) : ℂ) = 2 := by norm_num
      rw [h2cast]
      generalize (Real.sin (Real.pi * Δ m) : ℂ) = s at hpyth ⊢
      generalize (Real.cos (Real.pi * Δ m) : ℂ) = c at hpyth ⊢
      linear_combination 2 * s * hpyth - 2 * s * c ^ 2 * hI2
    exact mul_left_cancel₀ hne (by rw [mul_inv_cancel₀ hne, hprod])
  have hw_norm : ∀ m < M, ‖w m‖ ≤ 1 / (4 * δ) := by
    intro m hm
    have hΔ0 : δ ≤ Δ m := hlo m (by omega)
    have hΔ1 : Δ m ≤ 1 / 2 := hhi m (by omega)
    have hsin := hsin_ge (Δ m) hΔ0 hΔ1
    have hsinpos : 0 < Real.sin (Real.pi * Δ m) := by linarith
    have h1 : ‖1 - e (Δ m)‖ = 2 * Real.sin (Real.pi * Δ m) := by
      have hsq : ‖1 - e (Δ m)‖ ^ 2 = (2 * Real.sin (Real.pi * Δ m)) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, re_e, Complex.sub_im, Complex.one_im, im_e,
          zero_sub, neg_mul]
        have hcos2 : Real.cos (2 * Real.pi * Δ m) = 1 - 2 * Real.sin (Real.pi * Δ m) ^ 2 := by
          rw [show 2 * Real.pi * Δ m = 2 * (Real.pi * Δ m) by ring, Real.cos_two_mul']
          linarith [Real.sin_sq_add_cos_sq (Real.pi * Δ m)]
        have hsin2 : Real.sin (2 * Real.pi * Δ m) =
            2 * Real.sin (Real.pi * Δ m) * Real.cos (Real.pi * Δ m) := by
          rw [show 2 * Real.pi * Δ m = 2 * (Real.pi * Δ m) by ring, Real.sin_two_mul]
        rw [hcos2, hsin2]
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * Δ m)]
      nlinarith [norm_nonneg (1 - e (Δ m))]
    simp only [w, norm_inv, h1]
    rw [one_div]
    exact inv_anti₀ (by positivity : (0 : ℝ) < 4 * δ) (by linarith)
  -- Summation by parts on `range M`
  have hsbp : ∑ m ∈ Finset.range M, e (a m) =
      w 0 * e (a 0) - w (M - 1) * e (a M) +
        ∑ m ∈ Finset.range (M - 1), (w (m + 1) - w m) * e (a (m + 1)) := by
    have hstep : ∀ m < M, e (a m) = w m * (e (a m) - e (a (m + 1))) := by
      intro m hm
      have hΔ0 : δ ≤ Δ m := hlo m (by omega)
      have hΔ1 : Δ m ≤ 1 / 2 := hhi m (by omega)
      have hne : 1 - e (Δ m) ≠ 0 := sub_ne_zero.mpr (e_ne_one_of_mem_Ioc (by linarith) hΔ1).symm
      have hfac : e (a m) - e (a (m + 1)) = e (a m) * (1 - e (Δ m)) := by
        have : a (m + 1) = a m + Δ m := by simp [Δ]
        rw [this, e_add]; ring
      rw [hfac, show w m * (e (a m) * (1 - e (Δ m))) = e (a m) * (w m * (1 - e (Δ m))) by ring,
        inv_mul_cancel₀ hne, mul_one]
    have hsum_eq : ∑ m ∈ Finset.range M, e (a m) =
        ∑ m ∈ Finset.range M, w m * (e (a m) - e (a (m + 1))) :=
      Finset.sum_congr rfl fun m hm => hstep m (Finset.mem_range.mp hm)
    rw [hsum_eq]
    have hgen : ∀ k : ℕ, 1 ≤ k →
        ∑ m ∈ Finset.range k, w m * (e (a m) - e (a (m + 1))) =
        w 0 * e (a 0) - w (k - 1) * e (a k) +
          ∑ m ∈ Finset.range (k - 1), (w (m + 1) - w m) * e (a (m + 1)) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
          cases k with
          | zero => simp; ring
          | succ k' =>
              have hk' := ih (by omega)
              rw [Finset.sum_range_succ, hk']
              simp only [Nat.add_sub_cancel]
              rw [Finset.sum_range_succ]
              ring
    exact hgen M hM1
  -- Bound the telescoping cotangent sum
  let c : ℕ → ℝ := fun m => Real.cos (Real.pi * Δ m) / Real.sin (Real.pi * Δ m)
  have hc_nonneg : ∀ m < M, 0 ≤ c m := by
    intro m hm
    have hΔ0 : δ ≤ Δ m := hlo m (by omega)
    have hΔ1 : Δ m ≤ 1 / 2 := hhi m (by omega)
    apply div_nonneg
    · exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    · linarith [hsin_ge (Δ m) hΔ0 hΔ1]
  have hc_le : ∀ m < M, c m ≤ 1 / (2 * δ) := by
    intro m hm
    have hΔ0 : δ ≤ Δ m := hlo m (by omega)
    have hΔ1 : Δ m ≤ 1 / 2 := hhi m (by omega)
    have hsin := hsin_ge (Δ m) hΔ0 hΔ1
    have hcos : Real.cos (Real.pi * Δ m) ≤ 1 := Real.cos_le_one _
    calc
      c m = Real.cos (Real.pi * Δ m) / Real.sin (Real.pi * Δ m) := rfl
      _ ≤ 1 / Real.sin (Real.pi * Δ m) := div_le_div_of_nonneg_right hcos (by linarith)
      _ ≤ 1 / (2 * δ) := one_div_le_one_div_of_le (by positivity) hsin
  have hcot_anti : ∀ {x y : ℝ}, δ ≤ x → x ≤ y → y ≤ 1 / 2 →
      Real.cos (Real.pi * y) / Real.sin (Real.pi * y) ≤
        Real.cos (Real.pi * x) / Real.sin (Real.pi * x) := by
    intro x y hx hxy hy
    have hsx : 0 < Real.sin (Real.pi * x) := by linarith [hsin_ge x hx (hxy.trans hy)]
    have hsy : 0 < Real.sin (Real.pi * y) := by linarith [hsin_ge y (hx.trans hxy) hy]
    have hcx : 0 ≤ Real.cos (Real.pi * x) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hcy : 0 ≤ Real.cos (Real.pi * y) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hsin_le : Real.sin (Real.pi * x) ≤ Real.sin (Real.pi * y) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hcos_le : Real.cos (Real.pi * y) ≤ Real.cos (Real.pi * x) :=
      Real.antitoneOn_cos
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        (by nlinarith [Real.pi_pos])
    exact div_le_div₀ hcx hcos_le hsx hsin_le
  have hdiff_norm : ∀ m < M - 1, ‖w (m + 1) - w m‖ = (1 / 2 : ℝ) * |c (m + 1) - c m| := by
    intro m hm
    rw [hw_formula (m + 1) (by omega), hw_formula m (by omega)]
    have heq : ((1 / 2 : ℂ) + (Complex.I / 2) * (c (m + 1) : ℂ)) -
        ((1 / 2 : ℂ) + (Complex.I / 2) * (c m : ℂ)) =
        (Complex.I / 2) * (((c (m + 1) - c m : ℝ) : ℂ)) := by push_cast; ring
    rw [heq, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs]
  have htele : ∑ m ∈ Finset.range (M - 1), |c (m + 1) - c m| ≤ 1 / (2 * δ) := by
    have hsum_anti : ∀ (g : ℕ → ℝ) (k : ℕ),
        (∀ m < k, g (m + 1) ≤ g m) →
        ∑ m ∈ Finset.range k, |g (m + 1) - g m| = g 0 - g k := by
      intro g k hg
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, ih (fun m hm => hg m (by omega))]
          have hgk := hg k (by omega)
          rw [abs_of_nonpos (by linarith)]
          ring
    have hsum_mono : ∀ (g : ℕ → ℝ) (k : ℕ),
        (∀ m < k, g m ≤ g (m + 1)) →
        ∑ m ∈ Finset.range k, |g (m + 1) - g m| = g k - g 0 := by
      intro g k hg
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, ih (fun m hm => hg m (by omega))]
          have hgk := hg k (by omega)
          rw [abs_of_nonneg (by linarith)]
          ring
    rcases hmono with hm | hm
    · rw [hsum_anti c (M - 1) fun m hlt =>
        hcot_anti (hlo m (by omega)) (hm m (m + 1) (Nat.le_succ m) (by omega)) (hhi (m + 1) (by omega))]
      linarith [hc_le 0 (by omega), hc_nonneg (M - 1) (by omega)]
    · rw [hsum_mono c (M - 1) fun m hlt =>
        hcot_anti (hlo (m + 1) (by omega)) (hm m (m + 1) (Nat.le_succ m) (by omega)) (hhi m (by omega))]
      linarith [hc_le (M - 1) (by omega), hc_nonneg 0 (by omega)]
  have hmain : ‖∑ m ∈ Finset.range M, e (a m)‖ ≤ 3 / (4 * δ) := by
    rw [hsbp]
    calc
      ‖w 0 * e (a 0) - w (M - 1) * e (a M) +
          ∑ m ∈ Finset.range (M - 1), (w (m + 1) - w m) * e (a (m + 1))‖
        ≤ ‖w 0 * e (a 0) - w (M - 1) * e (a M)‖ +
            ‖∑ m ∈ Finset.range (M - 1), (w (m + 1) - w m) * e (a (m + 1))‖ := norm_add_le _ _
      _ ≤ ‖w 0 * e (a 0)‖ + ‖w (M - 1) * e (a M)‖ +
            ∑ m ∈ Finset.range (M - 1), ‖(w (m + 1) - w m) * e (a (m + 1))‖ := by
          gcongr
          · exact norm_sub_le _ _
          · exact norm_sum_le _ _
      _ = ‖w 0‖ + ‖w (M - 1)‖ + ∑ m ∈ Finset.range (M - 1), ‖w (m + 1) - w m‖ := by
          simp [norm_e]
      _ ≤ 1 / (4 * δ) + 1 / (4 * δ) +
            ∑ m ∈ Finset.range (M - 1), (1 / 2 : ℝ) * |c (m + 1) - c m| := by
          gcongr
          · exact hw_norm 0 (by omega)
          · exact hw_norm (M - 1) (by omega)
          · exact (hdiff_norm _ (Finset.mem_range.mp ‹_›)).le
      _ = 1 / (4 * δ) + 1 / (4 * δ) +
            (1 / 2 : ℝ) * ∑ m ∈ Finset.range (M - 1), |c (m + 1) - c m| := by
          rw [← Finset.mul_sum]
      _ ≤ 1 / (4 * δ) + 1 / (4 * δ) + (1 / 2 : ℝ) * (1 / (2 * δ)) := by gcongr
      _ = 3 / (4 * δ) := by ring
  rw [hn_eq, Finset.sum_range_succ]
  calc
    ‖(∑ m ∈ Finset.range M, e (a m)) + e (a M)‖
      ≤ ‖∑ m ∈ Finset.range M, e (a m)‖ + ‖e (a M)‖ := norm_add_le _ _
    _ ≤ 3 / (4 * δ) + 1 := by rw [norm_e]; gcongr
    _ ≤ 2 / δ := by
        have hinv : (1 : ℝ) ≤ 1 / (2 * δ) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have : 3 / (4 * δ) + 1 / (2 * δ) = 5 / (4 * δ) := by ring
        have : 5 / (4 * δ) ≤ 2 / δ := by
          rw [div_le_div_iff₀ (by positivity) hδ0]; linarith
        linarith

/-- Symmetric Kusmin–Landau lemma for negative monotone increments in `[-1/2, -δ]`. -/
lemma kusmin_landau_neg (a : ℕ → ℝ) (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hlo : ∀ m, m + 1 < n → δ ≤ -(a (m + 1) - a m))
    (hhi : ∀ m, m + 1 < n → -(a (m + 1) - a m) ≤ 1 / 2)
    (hmono : (∀ m₁ m₂, m₁ ≤ m₂ → m₂ + 1 < n → a (m₁ + 1) - a m₁ ≤ a (m₂ + 1) - a m₂) ∨
      (∀ m₁ m₂, m₁ ≤ m₂ → m₂ + 1 < n → a (m₂ + 1) - a m₂ ≤ a (m₁ + 1) - a m₁)) :
    ‖∑ m ∈ Finset.range n, e (a m)‖ ≤ 2 / δ := by
  have hconj : ‖∑ m ∈ Finset.range n, e (a m)‖ = ‖∑ m ∈ Finset.range n, e (-a m)‖ := by
    rw [← norm_star, star_sum]
    congr 1; refine Finset.sum_congr rfl fun m _ => (e_neg _).symm
  rw [hconj]
  refine kusmin_landau_pos (fun m => -a m) n hδ0 hδ1 ?_ ?_ ?_
  · intro m hm; have := hlo m hm; linarith
  · intro m hm; have := hhi m hm; linarith
  · rcases hmono with h | h
    · right; intro m₁ m₂ h12 h2; have := h m₁ m₂ h12 h2; linarith
    · left; intro m₁ m₂ h12 h2; have := h m₁ m₂ h12 h2; linarith

/-- Shifted Weyl differencing inequality (clean zero-padded proof). -/
lemma weyl_differencing (z : ℕ → ℂ) (hz : ∀ m, ‖z m‖ = 1) (M : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    ‖∑ m ∈ Finset.range M, z m‖ ^ 2 ≤
      (((M + H : ℕ) : ℝ) / (H : ℝ)) *
        ((M : ℝ) + 2 * ∑ r ∈ Finset.Ico 1 H,
          ‖∑ m ∈ Finset.range (M - r), z (m + r) * star (z m)‖) := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  -- Extend z by 0 outside [0, M)
  let w : ℤ → ℂ := fun k => if 0 ≤ k ∧ k < M then z k.toNat else 0
  have hw_shift : ∀ h ∈ Finset.range H,
      ∑ k ∈ Finset.range (M + H), w ((k : ℤ) - (h : ℤ)) = ∑ m ∈ Finset.range M, z m := by
    intro h hh
    have hhlt : h < H := Finset.mem_range.mp hh
    have hsplit : ∑ k ∈ Finset.range (M + H), w ((k : ℤ) - (h : ℤ)) =
        ∑ k ∈ (Finset.range (M + H)).filter (fun k => h ≤ k ∧ k < M + h),
          w ((k : ℤ) - (h : ℤ)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k hk hnot
      have hk_lt : k < M + H := Finset.mem_range.mp hk
      simp only [Finset.mem_filter, not_and_or, not_le, not_lt] at hnot
      have hc : ¬(0 ≤ (k : ℤ) - (h : ℤ) ∧ (k : ℤ) - (h : ℤ) < (M : ℤ)) := by
        rcases hnot with h0 | h1 | h2
        · exfalso; exact h0 hk
        · omega
        · omega
      exact ite_eq_right_iff.mpr fun h => absurd h hc
    rw [hsplit]
    refine Finset.sum_bij (fun (k : ℕ) _ => k - h) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      omega
    · intro m hm
      simp only [Finset.mem_range] at hm
      refine ⟨m + h, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hc : 0 ≤ (k : ℤ) - (h : ℤ) ∧ (k : ℤ) - (h : ℤ) < (M : ℤ) := by omega
      change (if 0 ≤ (k : ℤ) - (h : ℤ) ∧ (k : ℤ) - (h : ℤ) < (M : ℤ) then z ((k : ℤ) - (h : ℤ)).toNat else 0) = z (k - h)
      rw [ite_eq_left_iff.mpr (fun h => absurd hc h), show ((k : ℤ) - (h : ℤ)).toNat = k - h by omega]
  have hHS : (H : ℝ) * ‖∑ m ∈ Finset.range M, z m‖ ≤
      ∑ k ∈ Finset.range (M + H), ‖∑ h ∈ Finset.range H, w ((k : ℤ) - (h : ℤ))‖ := by
    calc
      (H : ℝ) * ‖∑ m ∈ Finset.range M, z m‖
        = ‖∑ h ∈ Finset.range H, ∑ m ∈ Finset.range M, z m‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, norm_mul,
            Complex.norm_natCast]
      _ = ‖∑ h ∈ Finset.range H, ∑ k ∈ Finset.range (M + H), w ((k : ℤ) - (h : ℤ))‖ := by
          congr 1; exact Finset.sum_congr rfl fun h hh => (hw_shift h hh).symm
      _ = ‖∑ k ∈ Finset.range (M + H), ∑ h ∈ Finset.range H, w ((k : ℤ) - (h : ℤ))‖ := by
          rw [Finset.sum_comm]
      _ ≤ ∑ k ∈ Finset.range (M + H), ‖∑ h ∈ Finset.range H, w ((k : ℤ) - (h : ℤ))‖ :=
          norm_sum_le _ _
  have hcs : ((H : ℝ) * ‖∑ m ∈ Finset.range M, z m‖) ^ 2 ≤
      ((M + H : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (M + H), ‖∑ h ∈ Finset.range H, w ((k : ℤ) - (h : ℤ))‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hHS 2
    refine h1.trans ?_
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range (M + H))
      (f := fun k => ‖∑ h ∈ Finset.range H, w ((k : ℤ) - (h : ℤ))‖)
    simpa [Finset.card_range] using h2
  -- Expand the inner L^2 sum
  have hexpand :
      ((∑ k ∈ Finset.range (M + H), ‖∑ h ∈ Finset.range H, w ((k : ℤ) - (h : ℤ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
        ∑ k ∈ Finset.range (M + H), w ((k : ℤ) - (h₁ : ℤ)) * star (w ((k : ℤ) - (h₂ : ℤ))) := by
    push_cast
    conv_lhs =>
      arg 2; ext k
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ h₂, ∑ k ∈ Finset.range (M + H),
        (starRingEnd ℂ) (w ((k : ℤ) - (h₂ : ℤ))) * ∑ h₁ ∈ Finset.range H, w ((k : ℤ) - (h₁ : ℤ)) =
        ∑ h₁ ∈ Finset.range H, ∑ k ∈ Finset.range (M + H),
          w ((k : ℤ) - (h₁ : ℤ)) * star (w ((k : ℤ) - (h₂ : ℤ))) := by
      intro h₂
      conv_lhs => arg 2; ext k; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, mul_comm]
    conv_lhs => arg 2; ext h₂; rw [this h₂]
    exact Finset.sum_comm
  have hcorr : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H,
      ‖∑ k ∈ Finset.range (M + H), w ((k : ℤ) - (h₁ : ℤ)) * star (w ((k : ℤ) - (h₂ : ℤ)))‖ =
      if h₁ = h₂ then (M : ℝ)
      else if h₁ < h₂ then ‖∑ m ∈ Finset.range (M - (h₂ - h₁)), z (m + (h₂ - h₁)) * star (z m)‖
      else ‖∑ m ∈ Finset.range (M - (h₁ - h₂)), z (m + (h₁ - h₂)) * star (z m)‖ := by
    intro h₁ hh₁ h₂ hh₂
    have hh₁' : h₁ < H := Finset.mem_range.mp hh₁
    have hh₂' : h₂ < H := Finset.mem_range.mp hh₂
    have hdiag : ∀ a b : ℕ, a ≤ b → b < H →
        ∑ k ∈ Finset.range (M + H), w ((k : ℤ) - (a : ℤ)) * star (w ((k : ℤ) - (b : ℤ))) =
        ∑ m ∈ Finset.range (M - (b - a)), z (m + (b - a)) * star (z m) := by
      intro a b hab hb
      have hsub : ∑ k ∈ Finset.range (M + H),
          w ((k : ℤ) - (a : ℤ)) * star (w ((k : ℤ) - (b : ℤ))) =
          ∑ k ∈ (Finset.range (M + H)).filter (fun k => b ≤ k ∧ k < M + a),
            w ((k : ℤ) - (a : ℤ)) * star (w ((k : ℤ) - (b : ℤ))) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro k hk hnot
        have hk_lt : k < M + H := Finset.mem_range.mp hk
        simp only [Finset.mem_filter, not_and_or, not_le, not_lt] at hnot
        rcases hnot with h0 | h1 | h2
        · exfalso; exact h0 hk
        · have hc : ¬(0 ≤ (k : ℤ) - (b : ℤ) ∧ (k : ℤ) - (b : ℤ) < (M : ℤ)) := by omega
          have hw0 : w ((k : ℤ) - (b : ℤ)) = 0 := ite_eq_right_iff.mpr fun h => absurd h hc
          rw [hw0, star_zero, mul_zero]
        · have hc : ¬(0 ≤ (k : ℤ) - (a : ℤ) ∧ (k : ℤ) - (a : ℤ) < (M : ℤ)) := by omega
          have hw0 : w ((k : ℤ) - (a : ℤ)) = 0 := ite_eq_right_iff.mpr fun h => absurd h hc
          rw [hw0, zero_mul]
      rw [hsub]
      refine Finset.sum_bij (fun (k : ℕ) _ => k - b) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂; omega
      · intro m hm
        simp only [Finset.mem_range] at hm
        refine ⟨m + b, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hc1 : 0 ≤ (k : ℤ) - (a : ℤ) ∧ (k : ℤ) - (a : ℤ) < (M : ℤ) := by omega
        have hc2 : 0 ≤ (k : ℤ) - (b : ℤ) ∧ (k : ℤ) - (b : ℤ) < (M : ℤ) := by omega
        change (if 0 ≤ (k : ℤ) - (a : ℤ) ∧ (k : ℤ) - (a : ℤ) < (M : ℤ) then z ((k : ℤ) - (a : ℤ)).toNat else 0) *
          star (if 0 ≤ (k : ℤ) - (b : ℤ) ∧ (k : ℤ) - (b : ℤ) < (M : ℤ) then z ((k : ℤ) - (b : ℤ)).toNat else 0) =
          z (k - b + (b - a)) * star (z (k - b))
        rw [ite_eq_left_iff.mpr (fun h => absurd hc1 h), ite_eq_left_iff.mpr (fun h => absurd hc2 h),
          show ((k : ℤ) - (a : ℤ)).toNat = k - b + (b - a) by omega,
          show ((k : ℤ) - (b : ℤ)).toNat = k - b by omega]
    by_cases heq : h₁ = h₂
    · simp only [heq, ↓reduceIte]
      have hd := hdiag h₂ h₂ le_rfl hh₂'
      rw [hd]
      simp only [Nat.sub_self, Nat.sub_zero, add_zero]
      have hterm : ∀ m, z m * star (z m) = 1 := by
        intro m
        rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq, hz m]
        norm_num
      simp_rw [hterm]; simp
    · simp only [heq, ↓reduceIte]
      by_cases hlt : h₁ < h₂
      · simp only [hlt, ↓reduceIte, hdiag h₁ h₂ hlt.le hh₂']
      · simp only [hlt, ↓reduceIte]
        have hgt : h₂ ≤ h₁ := by omega
        have hstar : ∑ k ∈ Finset.range (M + H),
            w ((k : ℤ) - (h₁ : ℤ)) * star (w ((k : ℤ) - (h₂ : ℤ))) =
            star (∑ k ∈ Finset.range (M + H),
              w ((k : ℤ) - (h₂ : ℤ)) * star (w ((k : ℤ) - (h₁ : ℤ)))) := by
          rw [star_sum]
          refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
        rw [hstar, norm_star, hdiag h₂ h₁ hgt hh₁']
  -- Bound the sum of norms of correlations by `H * (M + 2 * ∑_{r=1}^{H-1} |S_r|)`
  let S : ℕ → ℝ := fun r => ‖∑ m ∈ Finset.range (M - r), z (m + r) * star (z m)‖
  have hinner : ∑ k ∈ Finset.range (M + H), ‖∑ h ∈ Finset.range H, w ((k : ℤ) - (h : ℤ))‖ ^ 2 ≤
      (H : ℝ) * ((M : ℝ) + 2 * ∑ r ∈ Finset.Ico 1 H, S r) := by
    have hre : ∑ k ∈ Finset.range (M + H), ‖∑ h ∈ Finset.range H, w ((k : ℤ) - (h : ℤ))‖ ^ 2 =
        (((∑ k ∈ Finset.range (M + H),
          ‖∑ h ∈ Finset.range H, w ((k : ℤ) - (h : ℤ))‖ ^ 2 : ℝ) : ℂ)).re :=
      (Complex.ofReal_re _).symm
    rw [hre]
    refine (Complex.re_le_norm _).trans ?_
    rw [hexpand]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun h₁ _ => norm_sum_le _ _).trans ?_
    have hrewrite :
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
          ‖∑ k ∈ Finset.range (M + H), w ((k : ℤ) - (h₁ : ℤ)) * star (w ((k : ℤ) - (h₂ : ℤ)))‖ =
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
          (if h₁ = h₂ then (M : ℝ) else if h₁ < h₂ then S (h₂ - h₁) else S (h₁ - h₂)) :=
      Finset.sum_congr rfl fun h₁ hh₁ => Finset.sum_congr rfl fun h₂ hh₂ => hcorr h₁ hh₁ h₂ hh₂
    rw [hrewrite]
    have hpair :
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
          (if h₁ = h₂ then (M : ℝ) else if h₁ < h₂ then S (h₂ - h₁) else S (h₁ - h₂)) ≤
        (H : ℝ) * (M : ℝ) + 2 * ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.Ico (h₁ + 1) H, S (h₂ - h₁) := by
      have hsplit : ∀ h₁ ∈ Finset.range H,
          ∑ h₂ ∈ Finset.range H,
            (if h₁ = h₂ then (M : ℝ) else if h₁ < h₂ then S (h₂ - h₁) else S (h₁ - h₂)) =
          (M : ℝ) + ∑ h₂ ∈ Finset.Ico (h₁ + 1) H, S (h₂ - h₁) +
            ∑ h₂ ∈ Finset.range h₁, S (h₁ - h₂) := by
        intro h₁ hh₁
        have hh₁' : h₁ < H := Finset.mem_range.mp hh₁
        have hunion : Finset.range H = insert h₁ (Finset.range h₁ ∪ Finset.Ico (h₁ + 1) H) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
          omega
        have hnot : h₁ ∉ Finset.range h₁ ∪ Finset.Ico (h₁ + 1) H := by
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hd : Disjoint (Finset.range h₁) (Finset.Ico (h₁ + 1) H) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
        rw [hunion, Finset.sum_insert hnot, Finset.sum_union hd]
        simp only [↓reduceIte]
        have hs1 : ∑ h₂ ∈ Finset.range h₁,
            (if h₁ = h₂ then (M : ℝ) else if h₁ < h₂ then S (h₂ - h₁) else S (h₁ - h₂)) =
            ∑ h₂ ∈ Finset.range h₁, S (h₁ - h₂) := by
          refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
          have : h₂ < h₁ := Finset.mem_range.mp hh₂
          simp [show h₁ ≠ h₂ by omega, show ¬(h₁ < h₂) by omega]
        have hs2 : ∑ h₂ ∈ Finset.Ico (h₁ + 1) H,
            (if h₁ = h₂ then (M : ℝ) else if h₁ < h₂ then S (h₂ - h₁) else S (h₁ - h₂)) =
            ∑ h₂ ∈ Finset.Ico (h₁ + 1) H, S (h₂ - h₁) := by
          refine Finset.sum_congr rfl fun h₂ hh₂ => ?_
          have := (Finset.mem_Ico.mp hh₂).1
          simp [show h₁ ≠ h₂ by omega, show h₁ < h₂ by omega]
        rw [hs1, hs2]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hconst : ∑ _h₁ ∈ Finset.range H, (M : ℝ) = (H : ℝ) * (M : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hsym : ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range h₁, S (h₁ - h₂) =
          ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.Ico (h₁ + 1) H, S (h₂ - h₁) := by
        rw [Finset.sum_sigma' (Finset.range H) (fun h₁ => Finset.range h₁) (fun h₁ h₂ => S (h₁ - h₂)),
          Finset.sum_sigma' (Finset.range H) (fun h₁ => Finset.Ico (h₁ + 1) H) (fun h₁ h₂ => S (h₂ - h₁))]
        refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ => (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega
        · intro p₁ _ p₂ _ heq
          cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq
          refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
          simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · intro p _; rfl
      rw [hconst, hsym]; linarith
    refine hpair.trans ?_
    have hupper : ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.Ico (h₁ + 1) H, S (h₂ - h₁) ≤
        (H : ℝ) * ∑ r ∈ Finset.Ico 1 H, S r := by
      calc
        ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.Ico (h₁ + 1) H, S (h₂ - h₁)
          ≤ ∑ _h₁ ∈ Finset.range H, ∑ r ∈ Finset.Ico 1 H, S r := by
            refine Finset.sum_le_sum fun h₁ _ => ?_
            have himg : ∑ h₂ ∈ Finset.Ico (h₁ + 1) H, S (h₂ - h₁) =
                ∑ r ∈ (Finset.Ico (h₁ + 1) H).image (fun h₂ => h₂ - h₁), S r := by
              symm
              refine Finset.sum_image ?_
              intro a ha b hb heq
              have ha1 := (Finset.mem_Ico.mp ha).1
              have hb1 := (Finset.mem_Ico.mp hb).1
              have ha2 := (Finset.mem_Ico.mp ha).2
              have hb2 := (Finset.mem_Ico.mp hb).2
              dsimp at heq
              omega
            rw [himg]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
            intro r hr
            simp only [Finset.mem_image, Finset.mem_Ico] at hr ⊢
            obtain ⟨h₂, hh₂, rfl⟩ := hr
            omega
        _ = (H : ℝ) * ∑ r ∈ Finset.Ico 1 H, S r := by
            simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hsq := hcs.trans (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _))
  have hdiv : ‖∑ m ∈ Finset.range M, z m‖ ^ 2 ≤
      (((M + H : ℕ) : ℝ) * ((H : ℝ) * ((M : ℝ) + 2 * ∑ r ∈ Finset.Ico 1 H, S r))) / (H : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine hdiv.trans_eq ?_
  have hHne : (H : ℝ) ≠ 0 := hHpos.ne'
  push_cast
  field_simp [hHne]
  ring

/-- Second-derivative test on `[A, A + M]`, assuming `λ ≤ f''(x) ≤ K * λ`. -/
lemma second_deriv_test_pos (f f' f'' : ℝ → ℝ) (A : ℝ) (M : ℕ)
    {lam K : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hf : ∀ x ∈ Icc A (A + M), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc A (A + M), HasDerivAt f' (f'' x) x)
    (hlo : ∀ x ∈ Icc A (A + M), lam ≤ f'' x)
    (hhi : ∀ x ∈ Icc A (A + M), f'' x ≤ K * lam) :
    ‖∑ m ∈ Finset.range M, e (f (A + m))‖ ≤
      80 * K * ((M : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam + 1) := by
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hf'_mono : StrictMonoOn f' (Icc A (A + M)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact fun x hx => (hf' x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hf' x (Ioo_subset_Icc_self hx)).deriv]
      linarith [hlo x (Ioo_subset_Icc_self hx)]
  have hf'_inc : ∀ x y, x ∈ Icc A (A + M) → y ∈ Icc A (A + M) → x ≤ y →
      lam * (y - x) ≤ f' y - f' x := by
    intro x y hx hy hxy
    by_cases heq : x = y
    · subst heq; simp
    · have hlt : x < y := lt_of_le_of_ne hxy heq
      obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope f' hlt
        (fun t ht => (hf' t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => (hf' t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩).differentiableAt.differentiableWithinAt)
      have hsub : c ∈ Icc A (A + M) := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
      rw [(hf' c hsub).deriv] at hceq
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hceq
      nlinarith [hlo c hsub]
  have hf'_dec : ∀ x y, x ∈ Icc A (A + M) → y ∈ Icc A (A + M) → x ≤ y →
      f' y - f' x ≤ K * lam * (y - x) := by
    intro x y hx hy hxy
    by_cases heq : x = y
    · subst heq; simp
    · have hlt : x < y := lt_of_le_of_ne hxy heq
      obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope f' hlt
        (fun t ht => (hf' t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => (hf' t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩).differentiableAt.differentiableWithinAt)
      have hsub : c ∈ Icc A (A + M) := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
      rw [(hf' c hsub).deriv] at hceq
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hceq
      nlinarith [hhi c hsub]
  let Δ : ℕ → ℝ := fun m => f (A + (m + 1 : ℕ)) - f (A + m)
  have hΔ_bounds : ∀ m < M, f' (A + m) ≤ Δ m ∧ Δ m ≤ f' (A + (m + 1 : ℕ)) := by
    intro m hm
    have hlt : A + (m : ℝ) < A + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : A + (m : ℝ) ∈ Icc A (A + M) := ⟨by linarith [Nat.cast_nonneg (α := ℝ) m],
      by have : (m : ℝ) ≤ M := Nat.cast_le.mpr hm.le; linarith⟩
    have h2 : A + ((m + 1 : ℕ) : ℝ) ∈ Icc A (A + M) := ⟨by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)],
      by have : ((m + 1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr hm; linarith⟩
    obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope f hlt
      (fun t ht => (hf t ⟨h1.1.trans ht.1, ht.2.trans h2.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => (hf t ⟨h1.1.trans ht.1.le, ht.2.le.trans h2.2⟩).differentiableAt.differentiableWithinAt)
    have hc_mem : c ∈ Icc A (A + M) := ⟨h1.1.trans hc.1.le, hc.2.le.trans h2.2⟩
    rw [(hf c hc_mem).deriv] at hceq
    have hd1 : A + ((m + 1 : ℕ) : ℝ) - (A + (m : ℝ)) = 1 := by push_cast; ring
    have hΔeq : Δ m = f' c := by
      simp only [Δ]; rw [hd1, div_one] at hceq; exact hceq.symm
    rw [hΔeq]
    exact ⟨hf'_mono.monotoneOn h1 hc_mem hc.1.le, hf'_mono.monotoneOn hc_mem h2 hc.2.le⟩
  have hΔ_mono : ∀ m₁ m₂, m₁ ≤ m₂ → m₂ < M → Δ m₁ ≤ Δ m₂ := by
    intro m₁ m₂ h12 h2
    by_cases heq : m₁ = m₂
    · subst heq; exact le_rfl
    · have hmem1 : A + ((m₁ + 1 : ℕ) : ℝ) ∈ Icc A (A + M) :=
        ⟨by linarith [Nat.cast_nonneg (α := ℝ) (m₁ + 1)],
         by have : ((m₁ + 1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr (by omega : m₁ + 1 ≤ M); linarith⟩
      have hmem2 : A + (m₂ : ℝ) ∈ Icc A (A + M) :=
        ⟨by linarith [Nat.cast_nonneg (α := ℝ) m₂],
         by have : (m₂ : ℝ) ≤ M := Nat.cast_le.mpr h2.le; linarith⟩
      exact (hΔ_bounds m₁ (by omega)).2.trans
        ((hf'_mono.monotoneOn hmem1 hmem2 (by linarith [Nat.cast_le (α := ℝ).mpr (by omega : m₁ + 1 ≤ m₂)])).trans
          (hΔ_bounds m₂ h2).1)
  set δ := min (1 / 2 : ℝ) (Real.sqrt lam)
  have hδ0 : 0 < δ := lt_min (by norm_num) hsqrt_pos
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  let j₀ : ℤ := ⌊f' A + 1 / 2⌋
  let j₁ : ℤ := ⌊f' (A + M) + 1 / 2⌋
  have hj_le : j₀ ≤ j₁ := Int.floor_mono (by
    linarith [hf'_mono.monotoneOn ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)])
  let rnd : ℕ → ℤ := fun m => ⌊Δ m + 1 / 2⌋
  have hrnd_mem : ∀ m ∈ Finset.range (M - 1), rnd m ∈ Finset.Icc j₀ j₁ := by
    intro m hm
    have hm' : m < M - 1 := Finset.mem_range.mp hm
    have hb := hΔ_bounds m (by omega)
    have hm1 : A + (m : ℝ) ∈ Icc A (A + M) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) m],
       by have : (m : ℝ) ≤ M := Nat.cast_le.mpr (by omega : m ≤ M); linarith⟩
    have hm2 : A + ((m + 1 : ℕ) : ℝ) ∈ Icc A (A + M) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)],
       by have : ((m + 1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr (by omega : m + 1 ≤ M); linarith⟩
    have hlo' : f' A ≤ Δ m :=
      (hf'_mono.monotoneOn ⟨le_rfl, by linarith⟩ hm1 (by linarith [Nat.cast_nonneg (α := ℝ) m])).trans hb.1
    have hhi' : Δ m ≤ f' (A + M) :=
      hb.2.trans (hf'_mono.monotoneOn hm2 ⟨by linarith, le_rfl⟩
        (by have : ((m + 1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr (by omega : m + 1 ≤ M); linarith))
    simp only [Finset.mem_Icc, rnd, j₀, j₁]
    exact ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩
  have hfiber : ∀ j : ℤ,
      ‖∑ m ∈ (Finset.range (M - 1)).filter (fun m => rnd m = j), e (f (A + m))‖ ≤
        10 / Real.sqrt lam := by
    intro j
    set S := (Finset.range (M - 1)).filter (fun m => rnd m = j)
    have hcard_interval : ∀ (T : Finset ℕ), T ⊆ S →
        (∀ m ∈ T, (j : ℝ) - δ < Δ m ∧ Δ m < (j : ℝ) + δ) →
        (T.card : ℝ) ≤ 2 + 2 * δ / lam := by
      intro T hTS hT
      by_cases hne : T.Nonempty
      · let m₁ := T.min' hne
        let m₂ := T.max' hne
        have hm1 : m₁ ∈ T := Finset.min'_mem T hne
        have hm2 : m₂ ∈ T := Finset.max'_mem T hne
        have hm1_lt : m₁ < M - 1 := Finset.mem_range.mp (Finset.mem_filter.mp (hTS hm1)).1
        have hm2_lt : m₂ < M - 1 := Finset.mem_range.mp (Finset.mem_filter.mp (hTS hm2)).1
        have hle12 : m₁ ≤ m₂ := Finset.min'_le T m₂ hm2
        have hcard : T.card ≤ m₂ - m₁ + 1 := by
          have hsub : T ⊆ Finset.Icc m₁ m₂ := fun m hm =>
            Finset.mem_Icc.mpr ⟨Finset.min'_le T m hm, Finset.le_max' T m hm⟩
          have hc := Finset.card_le_card hsub
          rw [Nat.card_Icc] at hc
          exact hc.trans (by omega)
        by_cases hgap : m₁ + 1 ≤ m₂
        · have hb1 := (hΔ_bounds m₁ (by omega)).2
          have hb2 := (hΔ_bounds m₂ (by omega)).1
          have hi1 := (hT m₁ hm1).1
          have hi2 := (hT m₂ hm2).2
          have hmem1 : A + ((m₁ + 1 : ℕ) : ℝ) ∈ Icc A (A + M) :=
            ⟨by linarith [Nat.cast_nonneg (α := ℝ) (m₁ + 1)],
             by have : ((m₁ + 1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr (by omega : m₁ + 1 ≤ M); linarith⟩
          have hmem2 : A + (m₂ : ℝ) ∈ Icc A (A + M) :=
            ⟨by linarith [Nat.cast_nonneg (α := ℝ) m₂],
             by have : (m₂ : ℝ) ≤ M := Nat.cast_le.mpr (by omega : m₂ ≤ M); linarith⟩
          have hinc := hf'_inc _ _ hmem1 hmem2 (by
            have : ((m₁ + 1 : ℕ) : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hgap
            linarith)
          have hdiff : lam * ((m₂ : ℝ) - (m₁ : ℝ) - 1) ≤ 2 * δ := by
            have : (A + (m₂ : ℝ)) - (A + ((m₁ + 1 : ℕ) : ℝ)) = (m₂ : ℝ) - (m₁ : ℝ) - 1 := by
              push_cast; ring
            rw [this] at hinc; linarith
          have hspan : (m₂ : ℝ) - (m₁ : ℝ) - 1 ≤ 2 * δ / lam := by
            rw [le_div_iff₀ hlam]; linarith
          have hcast : (T.card : ℝ) ≤ (m₂ : ℝ) - (m₁ : ℝ) + 1 := by
            have h1 : (T.card : ℝ) ≤ ((m₂ - m₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
            rw [Nat.cast_add, Nat.cast_sub hle12, Nat.cast_one] at h1
            exact h1
          linarith
        · have : (T.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : T.card ≤ 1)
          have : 0 ≤ 2 * δ / lam := by positivity
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
    -- Case split: if √λ > 1/2, the entire fiber fits in one interval of width 1!
    by_cases hhalf : Real.sqrt lam ≤ 1 / 2
    · have hδeq : δ = Real.sqrt lam := min_eq_right hhalf
      let S₁ := S.filter (fun m => Δ m ≤ (j : ℝ) - δ)
      let S₂ := S.filter (fun m => (j : ℝ) - δ < Δ m ∧ Δ m < (j : ℝ) + δ)
      let S₃ := S.filter (fun m => (j : ℝ) + δ ≤ Δ m)
      have hcov : S = S₁ ∪ S₂ ∪ S₃ := by
        ext m; simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hm
          by_cases h1 : Δ m ≤ (j : ℝ) - δ
          · left; left; exact ⟨hm, h1⟩
          · by_cases h2 : Δ m < (j : ℝ) + δ
            · left; right; exact ⟨hm, by linarith, h2⟩
            · right; exact ⟨hm, by linarith⟩
        · rintro ((⟨hm, _⟩ | ⟨hm, _⟩) | ⟨hm, _⟩) <;> exact hm
      have hcont : ∀ (T : Finset ℕ),
          (∀ m₁ m₂ m₃, m₁ ∈ T → m₃ ∈ T → m₁ ≤ m₂ → m₂ ≤ m₃ → m₂ ∈ T) →
          T.Nonempty → ∃ a l, T = (Finset.range l).image (fun i => a + i) := by
        intro T hcv hne
        let a := T.min' hne
        let b := T.max' hne
        refine ⟨a, b - a + 1, ?_⟩
        ext x; simp only [Finset.mem_image, Finset.mem_range]
        constructor
        · intro hx
          exact ⟨x - a, by have := Finset.min'_le T x hx; have := Finset.le_max' T x hx; omega,
            by have := Finset.min'_le T x hx; omega⟩
        · rintro ⟨i, hi, rfl⟩
          have hab : a ≤ b := Finset.min'_le T b (Finset.max'_mem T hne)
          exact hcv a (a + i) b (Finset.min'_mem T hne) (Finset.max'_mem T hne) (by omega) (by omega)
      have hS₁ : ‖∑ m ∈ S₁, e (f (A + m))‖ ≤ 2 / δ := by
        by_cases hne : S₁.Nonempty
        · have hcv : ∀ m₁ m₂ m₃, m₁ ∈ S₁ → m₃ ∈ S₁ → m₁ ≤ m₂ → m₂ ≤ m₃ → m₂ ∈ S₁ := by
            intro m₁ m₂ m₃ h1 h3 h12 h23
            simp only [S₁, S, Finset.mem_filter, Finset.mem_range, rnd] at h1 h3 ⊢
            have h1m := hΔ_mono m₁ m₂ h12 (by omega)
            have h2m := hΔ_mono m₂ m₃ h23 (by omega)
            exact ⟨⟨by omega, le_antisymm
              (by rw [← h3.1.2]; exact Int.floor_mono (by linarith))
              (by rw [← h1.1.2]; exact Int.floor_mono (by linarith))⟩, h2m.trans h3.2⟩
          obtain ⟨a, l, hTeq⟩ := hcont S₁ hcv hne
          rw [hTeq, Finset.sum_image (fun x _ y _ h => by omega)]
          have heq_e : ∀ i : ℕ, e (f (A + ((a + i : ℕ) : ℝ))) =
              e (f (A + ((a + i : ℕ) : ℝ)) - (j : ℝ) * (i : ℝ)) := by
            intro i
            rw [show f (A + ((a + i : ℕ) : ℝ)) - (j : ℝ) * (i : ℝ) =
              f (A + ((a + i : ℕ) : ℝ)) - (((j * (i : ℤ)) : ℤ) : ℝ) by push_cast; ring, e_sub_int]
          rw [Finset.sum_congr rfl fun i _ => heq_e i]
          refine kusmin_landau_neg (fun i => f (A + ((a + i : ℕ) : ℝ)) - (j : ℝ) * (i : ℝ)) l hδ0 hδ1
            ?_ ?_ ?_
          · intro i hi
            have hm : a + i ∈ S₁ := hTeq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
            have hinc : (f (A + ((a + (i + 1) : ℕ) : ℝ)) - (j : ℝ) * ((i + 1 : ℕ) : ℝ)) -
                (f (A + ((a + i : ℕ) : ℝ)) - (j : ℝ) * (i : ℝ)) = Δ (a + i) - (j : ℝ) := by
              simp only [Δ, Nat.cast_add, Nat.cast_one]; ring
            rw [hinc]; linarith [(Finset.mem_filter.mp hm).2]
          · intro i hi
            have hm : a + i ∈ S₁ := hTeq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
            have hfl := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
            have hge : (j : ℝ) ≤ Δ (a + i) + 1 / 2 := by
              have := Int.floor_le (Δ (a + i) + 1 / 2); simp only [rnd] at hfl; rwa [hfl] at this
            have hinc : (f (A + ((a + (i + 1) : ℕ) : ℝ)) - (j : ℝ) * ((i + 1 : ℕ) : ℝ)) -
                (f (A + ((a + i : ℕ) : ℝ)) - (j : ℝ) * (i : ℝ)) = Δ (a + i) - (j : ℝ) := by
              simp only [Δ, Nat.cast_add, Nat.cast_one]; ring
            rw [hinc]; linarith
          · left; intro i₁ i₂ h12 h2
            have hm2 : a + i₂ ∈ S₁ := hTeq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
            have hm2lt : a + i₂ < M - 1 :=
              Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm2).1).1
            have hinc1 : (f (A + ((a + (i₁ + 1) : ℕ) : ℝ)) - (j : ℝ) * ((i₁ + 1 : ℕ) : ℝ)) -
                (f (A + ((a + i₁ : ℕ) : ℝ)) - (j : ℝ) * (i₁ : ℝ)) = Δ (a + i₁) - (j : ℝ) := by
              simp only [Δ, Nat.cast_add, Nat.cast_one]; ring
            have hinc2 : (f (A + ((a + (i₂ + 1) : ℕ) : ℝ)) - (j : ℝ) * ((i₂ + 1 : ℕ) : ℝ)) -
                (f (A + ((a + i₂ : ℕ) : ℝ)) - (j : ℝ) * (i₂ : ℝ)) = Δ (a + i₂) - (j : ℝ) := by
              simp only [Δ, Nat.cast_add, Nat.cast_one]; ring
            rw [hinc1, hinc2]; linarith [hΔ_mono (a + i₁) (a + i₂) (by omega) (by omega)]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
      have hS₃ : ‖∑ m ∈ S₃, e (f (A + m))‖ ≤ 2 / δ := by
        by_cases hne : S₃.Nonempty
        · have hcv : ∀ m₁ m₂ m₃, m₁ ∈ S₃ → m₃ ∈ S₃ → m₁ ≤ m₂ → m₂ ≤ m₃ → m₂ ∈ S₃ := by
            intro m₁ m₂ m₃ h1 h3 h12 h23
            simp only [S₃, S, Finset.mem_filter, Finset.mem_range, rnd] at h1 h3 ⊢
            have h1m := hΔ_mono m₁ m₂ h12 (by omega)
            have h2m := hΔ_mono m₂ m₃ h23 (by omega)
            exact ⟨⟨by omega, le_antisymm
              (by rw [← h3.1.2]; exact Int.floor_mono (by linarith))
              (by rw [← h1.1.2]; exact Int.floor_mono (by linarith))⟩, h1.2.trans h1m⟩
          obtain ⟨a, l, hTeq⟩ := hcont S₃ hcv hne
          rw [hTeq, Finset.sum_image (fun x _ y _ h => by omega)]
          have heq_e : ∀ i : ℕ, e (f (A + ((a + i : ℕ) : ℝ))) =
              e (f (A + ((a + i : ℕ) : ℝ)) - (j : ℝ) * (i : ℝ)) := by
            intro i
            rw [show f (A + ((a + i : ℕ) : ℝ)) - (j : ℝ) * (i : ℝ) =
              f (A + ((a + i : ℕ) : ℝ)) - (((j * (i : ℤ)) : ℤ) : ℝ) by push_cast; ring, e_sub_int]
          rw [Finset.sum_congr rfl fun i _ => heq_e i]
          refine kusmin_landau_pos (fun i => f (A + ((a + i : ℕ) : ℝ)) - (j : ℝ) * (i : ℝ)) l hδ0 hδ1
            ?_ ?_ ?_
          · intro i hi
            have hm : a + i ∈ S₃ := hTeq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
            have hinc : (f (A + ((a + (i + 1) : ℕ) : ℝ)) - (j : ℝ) * ((i + 1 : ℕ) : ℝ)) -
                (f (A + ((a + i : ℕ) : ℝ)) - (j : ℝ) * (i : ℝ)) = Δ (a + i) - (j : ℝ) := by
              simp only [Δ, Nat.cast_add, Nat.cast_one]; ring
            rw [hinc]; linarith [(Finset.mem_filter.mp hm).2]
          · intro i hi
            have hm : a + i ∈ S₃ := hTeq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
            have hfl := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
            have hlt : Δ (a + i) + 1 / 2 < (j : ℝ) + 1 := by
              have := Int.lt_floor_add_one (Δ (a + i) + 1 / 2); simp only [rnd] at hfl; rwa [hfl] at this
            have hinc : (f (A + ((a + (i + 1) : ℕ) : ℝ)) - (j : ℝ) * ((i + 1 : ℕ) : ℝ)) -
                (f (A + ((a + i : ℕ) : ℝ)) - (j : ℝ) * (i : ℝ)) = Δ (a + i) - (j : ℝ) := by
              simp only [Δ, Nat.cast_add, Nat.cast_one]; ring
            rw [hinc]; linarith
          · left; intro i₁ i₂ h12 h2
            have hm2 : a + i₂ ∈ S₃ := hTeq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
            have hm2lt : a + i₂ < M - 1 :=
              Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm2).1).1
            have hinc1 : (f (A + ((a + (i₁ + 1) : ℕ) : ℝ)) - (j : ℝ) * ((i₁ + 1 : ℕ) : ℝ)) -
                (f (A + ((a + i₁ : ℕ) : ℝ)) - (j : ℝ) * (i₁ : ℝ)) = Δ (a + i₁) - (j : ℝ) := by
              simp only [Δ, Nat.cast_add, Nat.cast_one]; ring
            have hinc2 : (f (A + ((a + (i₂ + 1) : ℕ) : ℝ)) - (j : ℝ) * ((i₂ + 1 : ℕ) : ℝ)) -
                (f (A + ((a + i₂ : ℕ) : ℝ)) - (j : ℝ) * (i₂ : ℝ)) = Δ (a + i₂) - (j : ℝ) := by
              simp only [Δ, Nat.cast_add, Nat.cast_one]; ring
            rw [hinc1, hinc2]; linarith [hΔ_mono (a + i₁) (a + i₂) (by omega) (by omega)]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
      have hS₂ : ‖∑ m ∈ S₂, e (f (A + m))‖ ≤ 2 + 2 * δ / lam :=
        ((norm_sum_le _ _).trans (by simp [norm_e])).trans
          (hcard_interval S₂ (Finset.filter_subset _ _) fun m hm => (Finset.mem_filter.mp hm).2)
      have hdisj12 : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]; intro m h1 h2
        simp only [S₁, S₂, Finset.mem_filter] at h1 h2; linarith
      have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := by
        rw [Finset.disjoint_left]; intro m h12 h3
        simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter] at h12 h3
        rcases h12 with h1 | h2 <;> linarith
      rw [hcov, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
      calc
        _ ≤ ‖∑ m ∈ S₁, e (f (A + m))‖ + ‖∑ m ∈ S₂, e (f (A + m))‖ +
            ‖∑ m ∈ S₃, e (f (A + m))‖ := (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
        _ ≤ 2 / δ + (2 + 2 * δ / lam) + 2 / δ := by gcongr
        _ = 6 / Real.sqrt lam + 2 := by
            rw [hδeq]
            have hdiv_eq : Real.sqrt lam / lam = 1 / Real.sqrt lam := by
              rw [div_eq_div_iff hlam.ne' hsqrt_pos.ne']
              nlinarith [Real.mul_self_sqrt hlam.le]
            linear_combination 2 * hdiv_eq
        _ ≤ 10 / Real.sqrt lam := by
            have hsq1 : Real.sqrt lam ≤ 1 := Real.sqrt_le_one.mpr hlam1
            have h2 : (2 : ℝ) ≤ 4 / Real.sqrt lam := by rw [le_div_iff₀ hsqrt_pos]; linarith
            calc 6 / Real.sqrt lam + 2 ≤ 6 / Real.sqrt lam + 4 / Real.sqrt lam := by linarith
              _ = 10 / Real.sqrt lam := by ring
    · -- Case √λ > 1/2: so λ > 1/4, and the whole fiber has cardinality ≤ 6 ≤ 10 / √λ
      have hlam_gt : (1 / 4 : ℝ) < lam := by
        have h := not_le.mp hhalf
        nlinarith [Real.sq_sqrt hlam.le]
      have htriv : ‖∑ m ∈ S, e (f (A + m))‖ ≤ (S.card : ℝ) :=
        (norm_sum_le _ _).trans (by simp [norm_e])
      have hScard : (S.card : ℝ) ≤ 6 := by
        by_cases hne : S.Nonempty
        · let m₁ := S.min' hne
          let m₂ := S.max' hne
          have hm1 : m₁ ∈ S := Finset.min'_mem S hne
          have hm2 : m₂ ∈ S := Finset.max'_mem S hne
          have hm1_lt : m₁ < M - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm1).1
          have hm2_lt : m₂ < M - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm2).1
          have hle12 : m₁ ≤ m₂ := Finset.min'_le S m₂ hm2
          have hcard : S.card ≤ m₂ - m₁ + 1 := by
            have hsub : S ⊆ Finset.Icc m₁ m₂ := fun m hm =>
              Finset.mem_Icc.mpr ⟨Finset.min'_le S m hm, Finset.le_max' S m hm⟩
            have hc := Finset.card_le_card hsub
            rw [Nat.card_Icc] at hc
            exact hc.trans (by omega)
          by_cases hgap : m₁ + 1 ≤ m₂
          · have hfl1 := (Finset.mem_filter.mp hm1).2
            have hfl2 := (Finset.mem_filter.mp hm2).2
            have hge1 : (j : ℝ) - 1 / 2 ≤ Δ m₁ := by
              have := Int.floor_le (Δ m₁ + 1 / 2); simp only [rnd] at hfl1; rw [hfl1] at this; linarith
            have hlt2 : Δ m₂ < (j : ℝ) + 1 / 2 := by
              have := Int.lt_floor_add_one (Δ m₂ + 1 / 2); simp only [rnd] at hfl2; rw [hfl2] at this; linarith
            have hmem1 : A + ((m₁ + 1 : ℕ) : ℝ) ∈ Icc A (A + M) :=
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) (m₁ + 1)],
               by have : ((m₁ + 1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr (by omega : m₁ + 1 ≤ M); linarith⟩
            have hmem2 : A + (m₂ : ℝ) ∈ Icc A (A + M) :=
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) m₂],
               by have : (m₂ : ℝ) ≤ M := Nat.cast_le.mpr (by omega : m₂ ≤ M); linarith⟩
            have hinc := hf'_inc _ _ hmem1 hmem2 (by
              have : ((m₁ + 1 : ℕ) : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hgap
              linarith)
            have hdiff : lam * ((m₂ : ℝ) - (m₁ : ℝ) - 1) ≤ 1 := by
              have : (A + (m₂ : ℝ)) - (A + ((m₁ + 1 : ℕ) : ℝ)) = (m₂ : ℝ) - (m₁ : ℝ) - 1 := by
                push_cast; ring
              rw [this] at hinc
              linarith [(hΔ_bounds m₁ (by omega)).2, (hΔ_bounds m₂ (by omega)).1]
            have hspan : (m₂ : ℝ) - (m₁ : ℝ) - 1 ≤ 4 := by nlinarith
            have hcast : (S.card : ℝ) ≤ (m₂ : ℝ) - (m₁ : ℝ) + 1 := by
              have h1 : (S.card : ℝ) ≤ ((m₂ - m₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
              rw [Nat.cast_add, Nat.cast_sub hle12, Nat.cast_one] at h1
              exact h1
            linarith
          · have : (S.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : S.card ≤ 1)
            linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; norm_num
      have hsq1 : Real.sqrt lam ≤ 1 := Real.sqrt_le_one.mpr hlam1
      exact htriv.trans (hScard.trans (by rw [le_div_iff₀ hsqrt_pos]; linarith))
  -- Sum over all fibers j ∈ Icc j₀ j₁
  have hsum_split : ∑ m ∈ Finset.range (M - 1), e (f (A + m)) =
      ∑ j ∈ Finset.Icc j₀ j₁,
        ∑ m ∈ (Finset.range (M - 1)).filter (fun m => rnd m = j), e (f (A + m)) :=
    (Finset.sum_fiberwise_of_maps_to hrnd_mem _).symm
  have hcard_j : ((Finset.Icc j₀ j₁).card : ℝ) ≤ K * lam * (M : ℝ) + 2 := by
    have hdiff : f' (A + M) - f' A ≤ K * lam * (M : ℝ) := by
      have := hf'_dec A (A + M) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      simpa using this
    have hfl_diff : ((j₁ - j₀ : ℤ) : ℝ) ≤ K * lam * (M : ℝ) + 1 := by
      have h1 := Int.floor_le (f' (A + M) + 1 / 2)
      have h2 := Int.lt_floor_add_one (f' A + 1 / 2)
      push_cast; simp only [j₀, j₁] at *; linarith
    have hc : (Finset.Icc j₀ j₁).card = (j₁ + 1 - j₀).toNat := by simp [Int.card_Icc]
    rw [hc]
    have hcast : ((j₁ + 1 - j₀).toNat : ℝ) = ((j₁ - j₀ : ℤ) : ℝ) + 1 := by
      have h1 : ((j₁ + 1 - j₀).toNat : ℤ) = j₁ + 1 - j₀ := Int.toNat_of_nonneg (by omega)
      have h2 := congrArg (fun z : ℤ => (z : ℝ)) h1
      simp only [Int.cast_natCast, Int.cast_sub, Int.cast_add, Int.cast_one] at h2 ⊢
      linarith
    linarith
  have hlast : ∑ m ∈ Finset.range M, e (f (A + m)) =
      ∑ m ∈ Finset.range (M - 1), e (f (A + m)) + e (f (A + ((M - 1 : ℕ) : ℝ))) := by
    have : M = (M - 1) + 1 := by omega
    conv_lhs => rw [this, Finset.sum_range_succ]
  rw [hlast]
  calc
    ‖∑ m ∈ Finset.range (M - 1), e (f (A + m)) + e (f (A + ((M - 1 : ℕ) : ℝ)))‖
      ≤ ‖∑ m ∈ Finset.range (M - 1), e (f (A + m))‖ + ‖e (f (A + ((M - 1 : ℕ) : ℝ)))‖ :=
        norm_add_le _ _
    _ ≤ ∑ j ∈ Finset.Icc j₀ j₁,
          ‖∑ m ∈ (Finset.range (M - 1)).filter (fun m => rnd m = j), e (f (A + m))‖ + 1 := by
        rw [hsum_split, norm_e]; gcongr; exact norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.Icc j₀ j₁, (10 / Real.sqrt lam) + 1 := by
        gcongr; exact hfiber _
    _ = ((Finset.Icc j₀ j₁).card : ℝ) * (10 / Real.sqrt lam) + 1 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K * lam * (M : ℝ) + 2) * (10 / Real.sqrt lam) + 1 := by gcongr
    _ = 10 * K * (M : ℝ) * (lam / Real.sqrt lam) + 20 / Real.sqrt lam + 1 := by ring
    _ = 10 * K * (M : ℝ) * Real.sqrt lam + 20 / Real.sqrt lam + 1 := by
        have hdiv : lam / Real.sqrt lam = Real.sqrt lam := by
          rw [div_eq_iff hsqrt_pos.ne']; exact (Real.mul_self_sqrt hlam.le).symm
        rw [mul_assoc, mul_assoc, hdiv]; ring
    _ ≤ 80 * K * ((M : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam + 1) := by
        have ht1 : 0 ≤ (M : ℝ) * Real.sqrt lam := by positivity
        have ht2 : 0 ≤ 1 / Real.sqrt lam := by positivity
        have h1 : 10 * K * ((M : ℝ) * Real.sqrt lam) ≤ 80 * K * ((M : ℝ) * Real.sqrt lam) := by
          gcongr; norm_num
        have h2 : 20 / Real.sqrt lam ≤ 80 * K * (1 / Real.sqrt lam) := by
          rw [show 20 / Real.sqrt lam = 20 * (1 / Real.sqrt lam) by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) ht2
        have h3 : (1 : ℝ) ≤ 80 * K * 1 := by linarith
        linarith

/-- Symmetric second-derivative test allowing either sign of `f''`. -/
lemma second_deriv_test (f f' f'' : ℝ → ℝ) (A : ℝ) (M : ℕ)
    {lam K : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hf : ∀ x ∈ Icc A (A + M), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc A (A + M), HasDerivAt f' (f'' x) x)
    (hbound : (∀ x ∈ Icc A (A + M), lam ≤ f'' x ∧ f'' x ≤ K * lam) ∨
      (∀ x ∈ Icc A (A + M), lam ≤ -f'' x ∧ -f'' x ≤ K * lam)) :
    ‖∑ m ∈ Finset.range M, e (f (A + m))‖ ≤
      80 * K * ((M : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam + 1) := by
  rcases hbound with hpos | hneg
  · exact second_deriv_test_pos f f' f'' A M hlam hlam1 hK hM hf hf'
      (fun x hx => (hpos x hx).1) (fun x hx => (hpos x hx).2)
  · have hconj : ‖∑ m ∈ Finset.range M, e (f (A + m))‖ =
        ‖∑ m ∈ Finset.range M, e (-f (A + m))‖ := by
      rw [← norm_star, star_sum]
      congr 1; exact Finset.sum_congr rfl fun m _ => (e_neg _).symm
    rw [hconj]
    exact second_deriv_test_pos (fun x => -f x) (fun x => -f' x) (fun x => -f'' x) A M
      hlam hlam1 hK hM
      (fun x hx => (hf x hx).neg) (fun x hx => (hf' x hx).neg)
      (fun x hx => (hneg x hx).1) (fun x hx => (hneg x hx).2)

/-- Recursive witness that `f` has `n` derivatives on `[A, B]` with `n`-th derivative in `[lo, hi]`. -/
def HasDerivBound : ℕ → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → Prop
  | 0, f, A, B, lo, hi => ∀ x ∈ Icc A B, lo ≤ f x ∧ f x ≤ hi
  | n + 1, f, A, B, lo, hi =>
      ∃ f', (∀ x ∈ Icc A B, HasDerivAt f (f' x) x) ∧ HasDerivBound n f' A B lo hi

lemma HasDerivBound.mono_interval {n : ℕ} {f : ℝ → ℝ} {A B A' B' lo hi : ℝ}
    (h : HasDerivBound n f A B lo hi) (hA : A ≤ A') (hB : B' ≤ B) :
    HasDerivBound n f A' B' lo hi := by
  induction n generalizing f with
  | zero => exact fun x hx => h x ⟨hA.trans hx.1, hx.2.trans hB⟩
  | succ n ih =>
      obtain ⟨f', hf', hdb⟩ := h
      exact ⟨f', fun x hx => hf' x ⟨hA.trans hx.1, hx.2.trans hB⟩, ih hdb⟩

lemma HasDerivBound.forward_diff {n : ℕ} {f : ℝ → ℝ} {A B r lo hi : ℝ}
    (hr : 0 ≤ r) (h : HasDerivBound (n + 1) f A (B + r) lo hi) :
    HasDerivBound n (fun x => f (x + r) - f x) A B (r * lo) (r * hi) := by
  induction n generalizing f with
  | zero =>
      obtain ⟨f', hf', hbd⟩ := h
      intro x hx
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hlt : x < x + r := by linarith [lt_of_le_of_ne hr (Ne.symm hr0)]
        obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope f hlt
          (fun t ht => (hf' t ⟨hx.1.trans ht.1, ht.2.trans (by linarith [hx.2])⟩).continuousAt.continuousWithinAt)
          (fun t ht => (hf' t ⟨hx.1.trans ht.1.le, ht.2.le.trans (by linarith [hx.2])⟩).differentiableAt.differentiableWithinAt)
        have hcmem : c ∈ Icc A (B + r) := ⟨hx.1.trans hc.1.le, hc.2.le.trans (by linarith [hx.2])⟩
        rw [(hf' c hcmem).deriv, show x + r - x = r by ring, eq_div_iff (by linarith : r ≠ 0)] at hceq
        have ⟨hlo, hhi⟩ := hbd c hcmem
        constructor <;> nlinarith
  | succ n ih =>
      obtain ⟨f', hf', hdb⟩ := h
      refine ⟨fun x => f' (x + r) - f' x, ?_, ih hdb⟩
      intro x hx
      have h1 : HasDerivAt (fun t => f (t + r)) (f' (x + r)) x := by
        have hcomp := HasDerivAt.comp x
          (hf' (x + r) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          ((hasDerivAt_id x).add_const r)
        exact hcomp.congr_deriv (by ring)
      have h2 : HasDerivAt f (f' x) x := hf' x ⟨hx.1, by linarith [hx.2]⟩
      exact h1.sub h2

/-- Constant `C(j, K)` in the elementary `(j + 2)`-th derivative test. -/
noncomputable def derivTestConst : ℕ → ℝ → ℝ
  | 0, K => 80 * K
  | j + 1, K => 10 * Real.sqrt (1 + 2 * derivTestConst j K)

lemma derivTestConst_ge_one (j : ℕ) {K : ℝ} (hK : 1 ≤ K) : 1 ≤ derivTestConst j K := by
  induction j with
  | zero => simp only [derivTestConst]; linarith
  | succ j ih =>
      simp only [derivTestConst]
      have : (1 : ℝ) ≤ Real.sqrt (1 + 2 * derivTestConst j K) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      linarith

set_option maxHeartbeats 600000 in
/-- Elementary `(j + 2)`-th derivative test via iterated Weyl differencing and `second_deriv_test`. -/
lemma deriv_test_iter (j : ℕ) (K : ℝ) (hK : 1 ≤ K) :
    ∀ (f : ℝ → ℝ) (A : ℝ) (M : ℕ) (lam : ℝ), 1 ≤ M → 0 < lam →
      (HasDerivBound (j + 2) f A (A + M) lam (K * lam) ∨
        HasDerivBound (j + 2) f A (A + M) (-K * lam) (-lam)) →
      ‖∑ m ∈ Finset.range M, e (f (A + m))‖ ≤
        derivTestConst j K * (M : ℝ) *
          (lam ^ (1 / (4 ^ (j + 1) : ℝ)) +
            ((M : ℝ) ^ (j + 2) * lam) ^ (-(1 / (4 ^ (j + 1) : ℝ))) +
            (M : ℝ) ^ (-(1 / (2 ^ (j + 1) : ℝ)))) := by
  induction j with
  | zero =>
      intro f A M lam hM hlam hdb
      have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
      have hC : derivTestConst 0 K = 80 * K := rfl
      rw [hC]
      have htriv : ‖∑ m ∈ Finset.range M, e (f (A + m))‖ ≤ (M : ℝ) :=
        (norm_sum_le _ _).trans (by simp [norm_e])
      by_cases hcond : lam ≤ 1 ∧ 1 ≤ (M : ℝ) ^ 2 * lam
      · obtain ⟨hlam1, hprod1⟩ := hcond
        obtain ⟨f', f'', hf, hf', hbd⟩ :
            ∃ (f' f'' : ℝ → ℝ), (∀ x ∈ Icc A (A + M), HasDerivAt f (f' x) x) ∧
              (∀ x ∈ Icc A (A + M), HasDerivAt f' (f'' x) x) ∧
              ((∀ x ∈ Icc A (A + M), lam ≤ f'' x ∧ f'' x ≤ K * lam) ∨
                (∀ x ∈ Icc A (A + M), lam ≤ -f'' x ∧ -f'' x ≤ K * lam)) := by
          rcases hdb with ⟨f', hf, h1⟩ | ⟨f', hf, h1⟩
          · obtain ⟨f'', hf', hb⟩ := h1
            exact ⟨f', f'', hf, hf', Or.inl hb⟩
          · obtain ⟨f'', hf', hb⟩ := h1
            exact ⟨f', f'', hf, hf', Or.inr fun x hx =>
              ⟨by linarith [(hb x hx).2], by linarith [(hb x hx).1]⟩⟩
        have hs := second_deriv_test f f' f'' A M hlam hlam1 hK hM hf hf' hbd
        refine hs.trans ?_
        have hp1 : Real.sqrt lam ≤ lam ^ (1 / (4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by norm_num)
        have hp2 : 1 / ((M : ℝ) * Real.sqrt lam) ≤
            ((M : ℝ) ^ 2 * lam) ^ (-(1 / (4 : ℝ))) := by
          have h1 : 1 / ((M : ℝ) * Real.sqrt lam) = ((M : ℝ) ^ 2 * lam) ^ (-(1 / (2 : ℝ))) := by
            rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
              Real.sqrt_mul (by positivity), Real.sqrt_sq hMpos.le, one_div]
          rw [h1]
          exact Real.rpow_le_rpow_of_exponent_le hprod1 (by norm_num)
        have hp3 : (1 : ℝ) / (M : ℝ) ≤ (M : ℝ) ^ (-(1 / (2 : ℝ))) := by
          rw [show (1 : ℝ) / (M : ℝ) = (M : ℝ) ^ (-(1 : ℝ)) by rw [Real.rpow_neg_one, one_div]]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by norm_num)
        simp only [Nat.reduceAdd, pow_one]
        have hmul : (M : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam + 1 =
            (M : ℝ) * (Real.sqrt lam + 1 / ((M : ℝ) * Real.sqrt lam) + 1 / (M : ℝ)) := by
          field_simp
        rw [hmul]
        have hCpos : 0 ≤ 80 * K * (M : ℝ) := by positivity
        nlinarith
      · have hpos1 : 0 ≤ lam ^ (1 / (4 ^ (0 + 1) : ℝ)) := by positivity
        have hpos2 : 0 ≤ ((M : ℝ) ^ 2 * lam) ^ (-(1 / (4 ^ (0 + 1) : ℝ))) := by positivity
        have hpos3 : 0 ≤ (M : ℝ) ^ (-(1 / (2 ^ (0 + 1) : ℝ))) := by positivity
        have h1 : 1 ≤ lam ^ (1 / (4 ^ (0 + 1) : ℝ)) +
            ((M : ℝ) ^ 2 * lam) ^ (-(1 / (4 ^ (0 + 1) : ℝ))) +
            (M : ℝ) ^ (-(1 / (2 ^ (0 + 1) : ℝ))) := by
          by_cases h1' : 1 < lam
          · linarith [Real.one_le_rpow h1'.le (by positivity : (0 : ℝ) ≤ 1 / (4 ^ (0 + 1) : ℝ))]
          · have h2' : (M : ℝ) ^ 2 * lam < 1 := by push Not at hcond; exact hcond (not_lt.mp h1')
            linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) h2'.le
              (by norm_num : -(1 / (4 ^ (0 + 1) : ℝ)) ≤ 0)]
        refine htriv.trans ?_
        have hCM : (M : ℝ) ≤ 80 * K * (M : ℝ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg M) (by linarith)
        exact hCM.trans (le_mul_of_one_le_right (by positivity) h1)
  | succ j ih =>
      intro f A M lam hM hlam hdb
      have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
      set a : ℝ := 1 / (4 ^ (j + 1) : ℝ)
      set b : ℝ := 1 / (2 ^ (j + 1) : ℝ)
      have ha_pos : 0 < a := by positivity
      have ha_lt_one : a < 1 := by
        simp only [a]
        rw [div_lt_one (by positivity)]
        have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ j + 1)
          simpa using this
        linarith
      have hb_pos : 0 < b := by positivity
      have htriv : ‖∑ m ∈ Finset.range M, e (f (A + m))‖ ≤ (M : ℝ) :=
        (norm_sum_le _ _).trans (by simp [norm_e])
      have hC_ge : 1 ≤ derivTestConst (j + 1) K := derivTestConst_ge_one (j + 1) hK
      have h_all_nonneg : ∀ (u v w : ℝ), 0 ≤ u → 0 ≤ v → 0 ≤ w →
          1 ≤ u + v + w → (M : ℝ) ≤ derivTestConst (j + 1) K * (M : ℝ) * (u + v + w) := by
        intro u v w _ _ _ h1
        exact (le_mul_of_one_le_left (Nat.cast_nonneg M) hC_ge).trans
          (le_mul_of_one_le_right (by positivity) h1)
      by_cases hcond : lam ≤ 1 ∧ 1 ≤ (M : ℝ) ^ (j + 3) * lam ∧ 4 ≤ M
      · obtain ⟨hlam1, hprod1, hM4⟩ := hcond
        set H := min (M / 2) ⌊lam ^ (-(1 / 2 : ℝ))⌋₊ with hH_def
        have hfl_ge1 : 1 ≤ ⌊lam ^ (-(1 / 2 : ℝ))⌋₊ :=
          Nat.le_floor (by simpa using Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam1 (by norm_num))
        have hH1 : 1 ≤ H := le_min (by omega) hfl_ge1
        have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
        have hH_le_M : (H : ℝ) ≤ M := by
          have : H ≤ M / 2 := min_le_left _ _
          exact_mod_cast (by omega : H ≤ M)
        have hH_le_lam : (H : ℝ) ≤ lam ^ (-(1 / 2 : ℝ)) :=
          (by exact_mod_cast min_le_right _ _ : (H : ℝ) ≤ ⌊lam ^ (-(1 / 2 : ℝ))⌋₊).trans
            (Nat.floor_le (by positivity))
        have hH_ge_min : min ((M : ℝ) / 4) ((1 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ))) ≤ (H : ℝ) := by
          rcases min_cases (M / 2) ⌊lam ^ (-(1 / 2 : ℝ))⌋₊ with ⟨heq, _⟩ | ⟨heq, _⟩
          · rw [hH_def, heq]
            refine (min_le_left _ _).trans ?_
            have : (M : ℝ) ≤ 4 * ((M / 2 : ℕ) : ℝ) := by
              have : M ≤ 4 * (M / 2) := by omega
              exact_mod_cast this
            linarith
          · rw [hH_def, heq]
            refine (min_le_right _ _).trans ?_
            have hge1 : 1 ≤ lam ^ (-(1 / 2 : ℝ)) :=
              Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam1 (by norm_num)
            have := Nat.lt_floor_add_one (lam ^ (-(1 / 2 : ℝ)))
            have hfl1 : (1 : ℝ) ≤ (⌊lam ^ (-(1 / 2 : ℝ))⌋₊ : ℝ) := by exact_mod_cast hfl_ge1
            linarith
        -- Apply Weyl differencing
        have hweyl := weyl_differencing (fun m => e (f (A + m))) (fun _ => norm_e _) M hH1
        have hMH : (((M + H : ℕ) : ℝ) / (H : ℝ)) ≤ 2 * (M : ℝ) / (H : ℝ) := by
          push_cast; rw [div_le_div_iff₀ hHpos hHpos]; nlinarith
        -- Bound each correlation term r ∈ Ico 1 H by IH
        have hcorr_bd : ∀ r ∈ Finset.Ico 1 H,
            ‖∑ m ∈ Finset.range (M - r), e (f (A + ((m + r : ℕ) : ℝ))) * star (e (f (A + m)))‖ ≤
              derivTestConst j K * (M : ℝ) *
                (((r : ℝ) * lam) ^ a +
                  (((M : ℝ) / 2) ^ (j + 2) * ((r : ℝ) * lam)) ^ (-a) +
                  ((M : ℝ) / 2) ^ (-b)) := by
          intro r hr
          have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
          have hrlt : r < H := (Finset.mem_Ico.mp hr).2
          have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
          have hMr_ge : M / 2 ≤ M - r := by
            have : H ≤ M / 2 := min_le_left _ _
            omega
          have hMr1 : 1 ≤ M - r := by omega
          have hMr_geR : (M : ℝ) / 2 ≤ ((M - r : ℕ) : ℝ) := by
            have : M ≤ 2 * (M - r) := by
              have : H ≤ M / 2 := min_le_left _ _
              omega
            have : (M : ℝ) ≤ 2 * ((M - r : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have hMr_leR : ((M - r : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M r
          have hsum_eq : ∑ m ∈ Finset.range (M - r),
              e (f (A + ((m + r : ℕ) : ℝ))) * star (e (f (A + m))) =
              ∑ m ∈ Finset.range (M - r), e ((fun x => f (x + r) - f x) (A + m)) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← e_sub]; congr 1; push_cast; ring
          rw [hsum_eq]
          have hdiff_bd : HasDerivBound (j + 2) (fun x => f (x + r) - f x) A (A + ((M - r : ℕ) : ℝ))
              ((r : ℝ) * lam) (K * ((r : ℝ) * lam)) ∨
              HasDerivBound (j + 2) (fun x => f (x + r) - f x) A (A + ((M - r : ℕ) : ℝ))
                (-K * ((r : ℝ) * lam)) (-((r : ℝ) * lam)) := by
            have hB : A + ((M - r : ℕ) : ℝ) + (r : ℝ) ≤ A + (M : ℝ) := by
              have : ((M - r : ℕ) : ℝ) + (r : ℝ) = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : r ≤ M)
              linarith
            rcases hdb with h | h
            · left
              have := (h.mono_interval le_rfl hB).forward_diff hrpos.le
              convert this using 1; ring
            · right
              have := (h.mono_interval le_rfl hB).forward_diff hrpos.le
              convert this using 1 <;> ring
          have hih := ih (fun x => f (x + r) - f x) A (M - r) ((r : ℝ) * lam) hMr1 (by positivity) hdiff_bd
          refine hih.trans ?_
          have hCpos : 0 ≤ derivTestConst j K := by linarith [derivTestConst_ge_one j hK]
          have hp2 : (((M - r : ℕ) : ℝ) ^ (j + 2) * ((r : ℝ) * lam)) ^ (-a) ≤
              (((M : ℝ) / 2) ^ (j + 2) * ((r : ℝ) * lam)) ^ (-a) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
          have hp3 : ((M - r : ℕ) : ℝ) ^ (-b) ≤ ((M : ℝ) / 2) ^ (-b) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hMr_geR (by linarith)
          have hfac : derivTestConst j K * ((M - r : ℕ) : ℝ) ≤ derivTestConst j K * (M : ℝ) := by
            gcongr
          calc
            _ ≤ derivTestConst j K * ((M - r : ℕ) : ℝ) *
                (((r : ℝ) * lam) ^ a +
                  (((M : ℝ) / 2) ^ (j + 2) * ((r : ℝ) * lam)) ^ (-a) +
                  ((M : ℝ) / 2) ^ (-b)) := by gcongr
            _ ≤ derivTestConst j K * (M : ℝ) *
                (((r : ℝ) * lam) ^ a +
                  (((M : ℝ) / 2) ^ (j + 2) * ((r : ℝ) * lam)) ^ (-a) +
                  ((M : ℝ) / 2) ^ (-b)) := by gcongr
        -- Bound `∑ r ∈ Ico 1 H, r ^ (-a) ≤ (1 / (1 - a)) * H ^ (1 - a)`
        have hrpow_sum : ∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ (-a) ≤
            (1 / (1 - a)) * (H : ℝ) ^ (1 - a) := by
          have hstep : ∀ r ∈ Finset.Ico 1 H,
              (r : ℝ) ^ (-a) ≤ ((r : ℝ) ^ (1 - a) - ((r - 1 : ℕ) : ℝ) ^ (1 - a)) / (1 - a) := by
            intro r hr
            have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
            have hlt : ((r - 1 : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : r - 1 < r)
            have h1ma : 0 < 1 - a := by linarith
            obtain ⟨c, hc, hceq⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ (1 - a)) hlt
              (fun t ht => (Real.continuousAt_rpow_const t (1 - a)
                (Or.inr h1ma.le)).continuousWithinAt)
              (fun t ht => (Real.hasDerivAt_rpow_const (Or.inl (by
                have : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
                linarith [ht.1]))).differentiableAt.differentiableWithinAt)
            have hderiv := (Real.hasDerivAt_rpow_const (p := 1 - a) (Or.inl (by
              have h0 : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
              have hcpos : (0 : ℝ) < c := lt_of_le_of_lt h0 hc.1
              exact hcpos.ne'))).deriv
            rw [hderiv, show (1 - a) - 1 = -a by ring,
              show (r : ℝ) - ((r - 1 : ℕ) : ℝ) = 1 by
                rw [Nat.cast_sub hr1, Nat.cast_one]; ring,
              div_one] at hceq
            have hle : (r : ℝ) ^ (-a) ≤ c ^ (-a) :=
              Real.rpow_le_rpow_of_nonpos (lt_of_le_of_lt (Nat.cast_nonneg (α := ℝ) (r - 1)) hc.1)
                hc.2.le (by linarith)
            rw [le_div_iff₀ h1ma]
            have hm := mul_le_mul_of_nonneg_left hle h1ma.le
            linarith [hceq]
          calc
            ∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ (-a)
              ≤ ∑ r ∈ Finset.Ico 1 H,
                  ((r : ℝ) ^ (1 - a) - ((r - 1 : ℕ) : ℝ) ^ (1 - a)) / (1 - a) :=
                Finset.sum_le_sum hstep
            _ = (∑ r ∈ Finset.Ico 1 H, ((r : ℝ) ^ (1 - a) - ((r - 1 : ℕ) : ℝ) ^ (1 - a))) / (1 - a) := by
                rw [← Finset.sum_div]
            _ = (((H - 1 : ℕ) : ℝ) ^ (1 - a) - (0 : ℝ) ^ (1 - a)) / (1 - a) := by
                congr 1
                have htel : ∀ k : ℕ, 1 ≤ k →
                    ∑ r ∈ Finset.Ico 1 k, ((r : ℝ) ^ (1 - a) - ((r - 1 : ℕ) : ℝ) ^ (1 - a)) =
                    ((k - 1 : ℕ) : ℝ) ^ (1 - a) - (0 : ℝ) ^ (1 - a) := by
                  intro k hk
                  induction k with
                  | zero => omega
                  | succ k ihk =>
                      cases k with
                      | zero => simp
                      | succ k' =>
                          rw [Finset.sum_Ico_succ_top (by omega), ihk (by omega)]
                          simp only [Nat.add_sub_cancel]; ring
                exact htel H hH1
            _ ≤ (H : ℝ) ^ (1 - a) / (1 - a) := by
                rw [Real.zero_rpow (by linarith), sub_zero]
                gcongr
                exact_mod_cast Nat.sub_le H 1
            _ = (1 / (1 - a)) * (H : ℝ) ^ (1 - a) := by ring
        -- Assemble bound on `‖S‖^2`
        have hsum_corr : ∑ r ∈ Finset.Ico 1 H,
            ‖∑ m ∈ Finset.range (M - r), e (f (A + ((m + r : ℕ) : ℝ))) * star (e (f (A + m)))‖ ≤
            derivTestConst j K * (M : ℝ) * (H : ℝ) *
              (lam ^ (a / 2) +
                8 * ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2)) +
                2 * (M : ℝ) ^ (-b)) := by
          have h1 := Finset.sum_le_sum hcorr_bd
          refine h1.trans ?_
          rw [← Finset.mul_sum]
          have hCpos : 0 ≤ derivTestConst j K := by linarith [derivTestConst_ge_one j hK]
          have hsplit3 : ∑ r ∈ Finset.Ico 1 H,
              (((r : ℝ) * lam) ^ a +
                (((M : ℝ) / 2) ^ (j + 2) * ((r : ℝ) * lam)) ^ (-a) +
                ((M : ℝ) / 2) ^ (-b)) =
              (∑ r ∈ Finset.Ico 1 H, ((r : ℝ) * lam) ^ a) +
              (∑ r ∈ Finset.Ico 1 H, (((M : ℝ) / 2) ^ (j + 2) * ((r : ℝ) * lam)) ^ (-a)) +
              (∑ _r ∈ Finset.Ico 1 H, ((M : ℝ) / 2) ^ (-b)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          rw [hsplit3]
          have ht1 : ∑ r ∈ Finset.Ico 1 H, ((r : ℝ) * lam) ^ a ≤ (H : ℝ) * lam ^ (a / 2) := by
            calc
              ∑ r ∈ Finset.Ico 1 H, ((r : ℝ) * lam) ^ a
                ≤ ∑ _r ∈ Finset.Ico 1 H, ((H : ℝ) * lam) ^ a := by
                  refine Finset.sum_le_sum fun r hr => ?_
                  exact Real.rpow_le_rpow (by positivity)
                    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hr).2.le) hlam.le)
                    ha_pos.le
              _ ≤ (H : ℝ) * ((H : ℝ) * lam) ^ a := by
                  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
                  gcongr; exact_mod_cast Nat.sub_le H 1
              _ ≤ (H : ℝ) * (lam ^ (-(1 / 2 : ℝ)) * lam) ^ a := by gcongr
              _ = (H : ℝ) * lam ^ (a / 2) := by
                  congr 1
                  rw [show lam ^ (-(1 / 2 : ℝ)) * lam = lam ^ (1 / 2 : ℝ) by
                    conv_lhs => arg 2; rw [← Real.rpow_one lam]
                    rw [← Real.rpow_add hlam]; norm_num]
                  rw [← Real.rpow_mul hlam.le]; congr 1; ring
          have ht2 : ∑ r ∈ Finset.Ico 1 H, (((M : ℝ) / 2) ^ (j + 2) * ((r : ℝ) * lam)) ^ (-a) ≤
              (H : ℝ) * (8 * ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2))) := by
            have hfac_eq : ∀ r : ℕ,
                (((M : ℝ) / 2) ^ (j + 2) * ((r : ℝ) * lam)) ^ (-a) =
                (((M : ℝ) / 2) ^ (j + 2) * lam) ^ (-a) * (r : ℝ) ^ (-a) := by
              intro r
              rw [show ((M : ℝ) / 2) ^ (j + 2) * ((r : ℝ) * lam) =
                (((M : ℝ) / 2) ^ (j + 2) * lam) * (r : ℝ) by ring]
              exact Real.mul_rpow (by positivity) (Nat.cast_nonneg r)
            rw [Finset.sum_congr rfl fun r _ => hfac_eq r, ← Finset.mul_sum]
            have hbase : (((M : ℝ) / 2) ^ (j + 2) * lam) ^ (-a) *
                ∑ r ∈ Finset.Ico 1 H, (r : ℝ) ^ (-a) ≤
                (1 / (1 - a)) * (H : ℝ) *
                  (((M : ℝ) / 2) ^ (j + 2) * lam * (H : ℝ)) ^ (-a) := by
              refine (mul_le_mul_of_nonneg_left hrpow_sum (by positivity)).trans_eq ?_
              have hHr : (H : ℝ) ^ (1 - a) = (H : ℝ) * (H : ℝ) ^ (-a) := by
                conv_rhs => arg 1; rw [← Real.rpow_one (H : ℝ)]
                rw [← Real.rpow_add hHpos, sub_eq_add_neg]
              rw [hHr, Real.mul_rpow (by positivity) hHpos.le]
              ring
            refine hbase.trans ?_
            have h1ma_le : 1 / (1 - a) ≤ 2 := by
              have ha_le : a ≤ 1 / 4 := by
                simp only [a]
                have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (j + 1) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
                have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ (4 : ℝ) ^ (j + 1))
                linarith
              rw [div_le_iff₀ (by linarith)]; linarith
            -- Lower-bound `(M/2)^(j+2) * lam * H` in terms of `M^(j+3) * lam`
            have hpow_le : ∀ k : ℕ, k + 2 ≤ 4 ^ (k + 1) := by
              intro k; induction k with
              | zero => norm_num
              | succ k' ihk =>
                  have : 4 ^ (k' + 2) = 4 * 4 ^ (k' + 1) := by ring
                  omega
            have hpow_le' : j + 2 ≤ 4 ^ (j + 1) := hpow_le j
            have h2a_le : ((2 : ℝ) ^ (j + 2)) ^ a ≤ 2 := by
              rw [show (2 : ℝ) ^ (j + 2) = (2 : ℝ) ^ ((j + 2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              calc
                (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) * a) ≤ (2 : ℝ) ^ (1 : ℝ) := by
                  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
                  simp only [a]
                  rw [mul_one_div, div_le_one (by positivity)]
                  exact_mod_cast hpow_le'
                _ = 2 := Real.rpow_one 2
            have h4a_le : (4 : ℝ) ^ a ≤ 2 := by
              have : a ≤ 1 / 2 := by
                simp only [a]; rw [one_div_le_one_div (by positivity) (by norm_num)]
                have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (j + 1) := by
                  exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
                linarith
              calc (4 : ℝ) ^ a ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) this
                _ = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
            have hprod_ge : ((M : ℝ) ^ (j + 3) * lam) ^ (1 / 2 : ℝ) / (4 * (2 : ℝ) ^ (j + 2)) ≤
                ((M : ℝ) / 2) ^ (j + 2) * lam * (H : ℝ) := by
              have hdiv_eq : ((M : ℝ) / 2) ^ (j + 2) = (M : ℝ) ^ (j + 2) / (2 : ℝ) ^ (j + 2) :=
                div_pow _ _ _
              rw [hdiv_eq]
              rcases le_total ((M : ℝ) / 4) ((1 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ))) with hm1 | hm2
              · have hH_ge : (M : ℝ) / 4 ≤ (H : ℝ) := by
                  rwa [min_eq_left hm1] at hH_ge_min
                have hbase_le : ((M : ℝ) ^ (j + 3) * lam) ^ (1 / 2 : ℝ) ≤
                    (M : ℝ) ^ (j + 3) * lam := by
                  have h := Real.rpow_le_rpow_of_exponent_le hprod1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
                  rwa [Real.rpow_one] at h
                calc
                  ((M : ℝ) ^ (j + 3) * lam) ^ (1 / 2 : ℝ) / (4 * (2 : ℝ) ^ (j + 2))
                    ≤ ((M : ℝ) ^ (j + 3) * lam) / (4 * (2 : ℝ) ^ (j + 2)) := by gcongr
                  _ = ((M : ℝ) ^ (j + 2) / (2 : ℝ) ^ (j + 2)) * lam * ((M : ℝ) / 4) := by ring
                  _ ≤ ((M : ℝ) ^ (j + 2) / (2 : ℝ) ^ (j + 2)) * lam * (H : ℝ) := by gcongr
              · have hH_ge : (1 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ)) ≤ (H : ℝ) := by
                  rwa [min_eq_right hm2] at hH_ge_min
                have hsq_le : ((M : ℝ) ^ (j + 3) * lam) ^ (1 / 2 : ℝ) ≤
                    (M : ℝ) ^ (j + 2) * lam ^ (1 / 2 : ℝ) := by
                  rw [Real.mul_rpow (by positivity) hlam.le]
                  gcongr
                  have hpow_le' : (M : ℝ) ^ (j + 3) ≤ ((M : ℝ) ^ (j + 2)) ^ 2 := by
                    rw [← pow_mul]
                    exact pow_le_pow_right₀ (by exact_mod_cast hM) (by omega)
                  calc ((M : ℝ) ^ (j + 3)) ^ (1 / 2 : ℝ)
                      ≤ (((M : ℝ) ^ (j + 2)) ^ 2) ^ (1 / 2 : ℝ) :=
                        Real.rpow_le_rpow (by positivity) hpow_le' (by norm_num)
                    _ = (M : ℝ) ^ (j + 2) := by
                        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
                have hlam_eq : lam * lam ^ (-(1 / 2 : ℝ)) = lam ^ (1 / 2 : ℝ) := by
                  conv_lhs => arg 1; rw [← Real.rpow_one lam]
                  rw [← Real.rpow_add hlam]; norm_num
                calc
                  ((M : ℝ) ^ (j + 3) * lam) ^ (1 / 2 : ℝ) / (4 * (2 : ℝ) ^ (j + 2))
                    ≤ ((M : ℝ) ^ (j + 2) * lam ^ (1 / 2 : ℝ)) / (2 * (2 : ℝ) ^ (j + 2)) := by
                      have hpos : 0 ≤ (M : ℝ) ^ (j + 2) * lam ^ (1 / 2 : ℝ) := by positivity
                      calc
                        ((M : ℝ) ^ (j + 3) * lam) ^ (1 / 2 : ℝ) / (4 * (2 : ℝ) ^ (j + 2))
                          ≤ ((M : ℝ) ^ (j + 2) * lam ^ (1 / 2 : ℝ)) / (4 * (2 : ℝ) ^ (j + 2)) := by
                            gcongr
                        _ ≤ ((M : ℝ) ^ (j + 2) * lam ^ (1 / 2 : ℝ)) / (2 * (2 : ℝ) ^ (j + 2)) := by
                            gcongr; norm_num
                  _ = ((M : ℝ) ^ (j + 2) / (2 : ℝ) ^ (j + 2)) * lam *
                        ((1 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ))) := by
                      rw [show ((M : ℝ) ^ (j + 2) / (2 : ℝ) ^ (j + 2)) * lam *
                        ((1 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ))) =
                        ((M : ℝ) ^ (j + 2) * (lam * lam ^ (-(1 / 2 : ℝ)))) / (2 * (2 : ℝ) ^ (j + 2)) by ring,
                        hlam_eq]
                  _ ≤ ((M : ℝ) ^ (j + 2) / (2 : ℝ) ^ (j + 2)) * lam * (H : ℝ) := by gcongr
            have hrpow_bd : (((M : ℝ) / 2) ^ (j + 2) * lam * (H : ℝ)) ^ (-a) ≤
                4 * ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2)) := by
              refine (Real.rpow_le_rpow_of_nonpos (by positivity) hprod_ge (by linarith)).trans ?_
              rw [Real.div_rpow (by positivity) (by positivity),
                Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
                div_inv_eq_mul, mul_comm,
                Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity),
                show (1 / 2 : ℝ) * a = a / 2 by ring]
              have hfac : (4 : ℝ) ^ a * ((2 : ℝ) ^ (j + 2)) ^ a ≤ 4 :=
                (mul_le_mul h4a_le h2a_le (by positivity) (by norm_num)).trans (by norm_num)
              exact mul_le_mul_of_nonneg_right hfac (by positivity)
            calc
              (1 / (1 - a)) * (H : ℝ) * (((M : ℝ) / 2) ^ (j + 2) * lam * (H : ℝ)) ^ (-a)
                ≤ 2 * (H : ℝ) * (4 * ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2))) := by gcongr
              _ = (H : ℝ) * (8 * ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2))) := by ring
          have ht3 : ∑ _r ∈ Finset.Ico 1 H, ((M : ℝ) / 2) ^ (-b) ≤
              (H : ℝ) * (2 * (M : ℝ) ^ (-b)) := by
            simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            have h1 : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
            have h2 : ((M : ℝ) / 2) ^ (-b) ≤ 2 * (M : ℝ) ^ (-b) := by
              rw [Real.div_rpow hMpos.le (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_neg hMpos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                div_inv_eq_mul, mul_comm]
              have h2b : (2 : ℝ) ^ b ≤ 2 := by
                have hb1 : b ≤ 1 := by
                  simp only [b]; rw [div_le_one (by positivity)]
                  have : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
                  linarith
                calc (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb1
                  _ = 2 := Real.rpow_one 2
              exact mul_le_mul_of_nonneg_right h2b (by positivity)
            exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
              (by calc (H : ℝ) * ((M : ℝ) / 2) ^ (-b) ≤ (H : ℝ) * (2 * (M : ℝ) ^ (-b)) :=
                    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg H))
          have hsum_eq' : derivTestConst j K * (M : ℝ) * ((H : ℝ) * lam ^ (a / 2) +
              (H : ℝ) * (8 * ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2))) +
              (H : ℝ) * (2 * (M : ℝ) ^ (-b))) =
              derivTestConst j K * (M : ℝ) * (H : ℝ) *
                (lam ^ (a / 2) + 8 * ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2)) + 2 * (M : ℝ) ^ (-b)) := by ring
          exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht1 ht2) ht3) (by positivity)).trans_eq hsum_eq'
        -- Plug `hsum_corr` into `hweyl` and take square roots!
        have hHinv : 1 / (H : ℝ) ≤ 4 * (M : ℝ) ^ (-b) + 2 * lam ^ (a / 2) := by
          rcases le_total ((M : ℝ) / 4) ((1 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ))) with hm1 | hm2
          · have hH_ge : (M : ℝ) / 4 ≤ (H : ℝ) := by rwa [min_eq_left hm1] at hH_ge_min
            have h1 : 1 / (H : ℝ) ≤ 4 / (M : ℝ) := by
              calc 1 / (H : ℝ) ≤ 1 / ((M : ℝ) / 4) := one_div_le_one_div_of_le (by positivity) hH_ge
                _ = 4 / (M : ℝ) := by ring
            have h2 : (1 : ℝ) / (M : ℝ) ≤ (M : ℝ) ^ (-b) := by
              rw [show (1 : ℝ) / (M : ℝ) = (M : ℝ) ^ (-(1 : ℝ)) by rw [Real.rpow_neg_one, one_div]]
              refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) ?_
              have hb1 : b ≤ 1 := by
                have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
                  have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 0 ≤ j + 1)
                  simpa using this
                exact (div_le_one (by positivity)).mpr h2p
              linarith
            have h3 : 4 / (M : ℝ) = 4 * (1 / (M : ℝ)) := by ring
            linarith [show 0 ≤ 2 * lam ^ (a / 2) by positivity]
          · have hH_ge : (1 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ)) ≤ (H : ℝ) := by
              rwa [min_eq_right hm2] at hH_ge_min
            have h1 : 1 / (H : ℝ) ≤ 2 * lam ^ (1 / 2 : ℝ) := by
              calc 1 / (H : ℝ) ≤ 1 / ((1 / 2 : ℝ) * lam ^ (-(1 / 2 : ℝ))) :=
                    one_div_le_one_div_of_le (by positivity) hH_ge
                _ = 2 * lam ^ (1 / 2 : ℝ) := by
                    rw [one_div, mul_inv, inv_div, Real.rpow_neg hlam.le, inv_inv]; ring
            have h2 : lam ^ (1 / 2 : ℝ) ≤ lam ^ (a / 2) :=
              Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by linarith)
            linarith [show 0 ≤ 4 * (M : ℝ) ^ (-b) by positivity]
        have hsq_bound : ‖∑ m ∈ Finset.range M, e (f (A + m))‖ ^ 2 ≤
            (derivTestConst (j + 1) K * (M : ℝ)) ^ 2 *
              (lam ^ (a / 2) + ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2)) + (M : ℝ) ^ (-b)) := by
          have hCpos : 0 ≤ derivTestConst j K := zero_le_one.trans (derivTestConst_ge_one j hK)
          have hstep1 : ‖∑ m ∈ Finset.range M, e (f (A + m))‖ ^ 2 ≤
              (2 * (M : ℝ) / (H : ℝ)) *
                ((M : ℝ) + 2 * (derivTestConst j K * (M : ℝ) * (H : ℝ) *
                  (lam ^ (a / 2) + 8 * ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2)) +
                    2 * (M : ℝ) ^ (-b)))) := by
            refine hweyl.trans ?_
            have hcorr_nn : 0 ≤ (M : ℝ) + 2 * ∑ r ∈ Finset.Ico 1 H,
                ‖∑ m ∈ Finset.range (M - r), e (f (A + ((m + r : ℕ) : ℝ))) * star (e (f (A + m)))‖ :=
              add_nonneg (Nat.cast_nonneg M) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
            have h2mul : 2 * ∑ r ∈ Finset.Ico 1 H,
                ‖∑ m ∈ Finset.range (M - r), e (f (A + ((m + r : ℕ) : ℝ))) * star (e (f (A + m)))‖ ≤
                2 * (derivTestConst j K * (M : ℝ) * (H : ℝ) *
                  (lam ^ (a / 2) + 8 * ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2)) +
                    2 * (M : ℝ) ^ (-b))) :=
              mul_le_mul_of_nonneg_left hsum_corr (by norm_num : (0 : ℝ) ≤ 2)
            have h2M_H_nn : 0 ≤ 2 * (M : ℝ) / (H : ℝ) :=
              div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg M)) (Nat.cast_nonneg H)
            exact mul_le_mul hMH (add_le_add (le_refl (M : ℝ)) h2mul) hcorr_nn h2M_H_nn
          have hstep2 : (2 * (M : ℝ) / (H : ℝ)) *
              ((M : ℝ) + 2 * (derivTestConst j K * (M : ℝ) * (H : ℝ) *
                (lam ^ (a / 2) + 8 * ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2)) +
                  2 * (M : ℝ) ^ (-b)))) =
              (M : ℝ) ^ 2 * (2 * (1 / (H : ℝ)) + 4 * derivTestConst j K *
                (lam ^ (a / 2) + 8 * ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2)) +
                  2 * (M : ℝ) ^ (-b))) := by
            have hHne : (H : ℝ) ≠ 0 := hHpos.ne'
            set T := lam ^ (a / 2) + 8 * ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2)) + 2 * (M : ℝ) ^ (-b)
            field_simp [hHne]
            ring
          refine hstep1.trans ?_
          rw [hstep2]
          have hp1 : 0 ≤ lam ^ (a / 2) := by positivity
          have hp2 : 0 ≤ ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2)) := by positivity
          have hp3 : 0 ≤ (M : ℝ) ^ (-b) := by positivity
          have hcoef : 2 * (1 / (H : ℝ)) + 4 * derivTestConst j K *
              (lam ^ (a / 2) + 8 * ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2)) +
                2 * (M : ℝ) ^ (-b)) ≤
              (100 * (1 + 2 * derivTestConst j K)) *
                (lam ^ (a / 2) + ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2)) + (M : ℝ) ^ (-b)) := by
            have h1 : 2 * (1 / (H : ℝ)) ≤ 8 * (M : ℝ) ^ (-b) + 4 * lam ^ (a / 2) := by linarith [hHinv]
            set u := lam ^ (a / 2)
            set v := ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2))
            set w := (M : ℝ) ^ (-b)
            set C := derivTestConst j K
            have hu : 0 ≤ u := hp1
            have hv : 0 ≤ v := hp2
            have hw : 0 ≤ w := hp3
            have hCnn : 0 ≤ C := hCpos
            linarith [mul_nonneg hCnn hu, mul_nonneg hCnn hv, mul_nonneg hCnn hw]
          have hsqC : (derivTestConst (j + 1) K) ^ 2 = 100 * (1 + 2 * derivTestConst j K) := by
            simp only [derivTestConst]
            rw [mul_pow, Real.sq_sqrt (by linarith)]
            norm_num
          calc
            _ ≤ (M : ℝ) ^ 2 * ((100 * (1 + 2 * derivTestConst j K)) *
                (lam ^ (a / 2) + ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2)) + (M : ℝ) ^ (-b))) :=
              mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
            _ = (derivTestConst (j + 1) K * (M : ℝ)) ^ 2 *
                (lam ^ (a / 2) + ((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2)) + (M : ℝ) ^ (-b)) := by
              rw [mul_pow, hsqC]; ring
        -- Take square root using √(u + v + w) ≤ √u + √v + √w
        have hsqrt_le : ‖∑ m ∈ Finset.range M, e (f (A + m))‖ ≤
            derivTestConst (j + 1) K * (M : ℝ) *
              (Real.sqrt (lam ^ (a / 2)) +
                Real.sqrt (((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2))) +
                Real.sqrt ((M : ℝ) ^ (-b))) := by
          have hroot := Real.sqrt_le_sqrt hsq_bound
          have hCnn : 0 ≤ derivTestConst (j + 1) K * (M : ℝ) := by positivity
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCnn] at hroot
          refine hroot.trans ?_
          gcongr
          have hadd : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
            intro u v hu hv
            refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
            rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
            linarith [mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
          exact (hadd _ _ (by positivity) (by positivity)).trans
            (by gcongr; exact hadd _ _ (by positivity) (by positivity))
        refine hsqrt_le.trans_eq ?_
        congr 1
        have he1 : Real.sqrt (lam ^ (a / 2)) = lam ^ (1 / (4 ^ (j + 2) : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]
          congr 1; simp only [a]
          rw [show (4 : ℝ) ^ (j + 2) = (4 : ℝ) ^ (j + 1) * 4 by rw [pow_succ]]; ring
        have he2 : Real.sqrt (((M : ℝ) ^ (j + 3) * lam) ^ (-(a / 2))) =
            ((M : ℝ) ^ (j + 3) * lam) ^ (-(1 / (4 ^ (j + 2) : ℝ))) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
          congr 1; simp only [a]
          rw [show (4 : ℝ) ^ (j + 2) = (4 : ℝ) ^ (j + 1) * 4 by rw [pow_succ]]; ring
        have he3 : Real.sqrt ((M : ℝ) ^ (-b)) = (M : ℝ) ^ (-(1 / (2 ^ (j + 2) : ℝ))) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hMpos.le]
          congr 1; simp only [b]
          rw [show (2 : ℝ) ^ (j + 2) = (2 : ℝ) ^ (j + 1) * 2 by rw [pow_succ]]; ring
        rw [he1, he2, he3]
      · -- At least one of `lam ≤ 1`, `1 ≤ M^(j+3) * lam`, `4 ≤ M` fails: trivial bound `M`!
        refine htriv.trans ?_
        by_cases h1 : 1 < lam
        · exact h_all_nonneg _ _ _ (by positivity) (by positivity) (by positivity)
            (by linarith [Real.one_le_rpow h1.le (by positivity : (0 : ℝ) ≤ 1 / (4 ^ (j + 2) : ℝ)),
              show 0 ≤ ((M : ℝ) ^ (j + 3) * lam) ^ (-(1 / (4 ^ (j + 2) : ℝ))) by positivity,
              show 0 ≤ (M : ℝ) ^ (-(1 / (2 ^ (j + 2) : ℝ))) by positivity])
        · by_cases h2 : (M : ℝ) ^ (j + 3) * lam < 1
          · exact h_all_nonneg _ _ _ (by positivity) (by positivity) (by positivity)
              (by linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) h2.le
                    (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 / (4 ^ (j + 2) : ℝ))),
                show 0 ≤ lam ^ (1 / (4 ^ (j + 2) : ℝ)) by positivity,
                show 0 ≤ (M : ℝ) ^ (-(1 / (2 ^ (j + 2) : ℝ))) by positivity])
          · have hMlt : M < 4 := by
              by_contra hge; exact hcond ⟨not_lt.mp h1, not_lt.mp h2, not_lt.mp hge⟩
            have hMle4 : (M : ℝ) ≤ 4 := by exact_mod_cast hMlt.le
            have h14 : (1 / 4 : ℝ) ≤ (M : ℝ) ^ (-(1 / (2 ^ (j + 2) : ℝ))) := by
              calc
                (1 / 4 : ℝ) = (4 : ℝ) ^ (-(1 : ℝ)) := by norm_num
                _ ≤ (4 : ℝ) ^ (-(1 / (2 ^ (j + 2) : ℝ))) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                    have : 1 / (2 ^ (j + 2) : ℝ) ≤ 1 := by
                      rw [div_le_one (by positivity)]
                      exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
                    linarith)
                _ ≤ (M : ℝ) ^ (-(1 / (2 ^ (j + 2) : ℝ))) :=
                  Real.rpow_le_rpow_of_nonpos hMpos hMle4 (neg_nonpos.mpr (by positivity))
            have hC4 : (4 : ℝ) ≤ derivTestConst (j + 1) K := by
              simp only [derivTestConst]
              have : (1 : ℝ) ≤ Real.sqrt (1 + 2 * derivTestConst j K) := by
                rw [Real.le_sqrt (by norm_num) (by linarith [derivTestConst_ge_one j hK])]
                linarith [derivTestConst_ge_one j hK]
              linarith
            have hpos1 : 0 ≤ lam ^ (1 / (4 ^ (j + 2) : ℝ)) := by positivity
            have hpos2 : 0 ≤ ((M : ℝ) ^ (j + 3) * lam) ^ (-(1 / (4 ^ (j + 2) : ℝ))) := by positivity
            calc (M : ℝ) = 4 * (M : ℝ) * (1 / 4 : ℝ) := by ring
              _ ≤ derivTestConst (j + 1) K * (M : ℝ) *
                    (lam ^ (1 / (4 ^ (j + 2) : ℝ)) +
                      ((M : ℝ) ^ (j + 3) * lam) ^ (-(1 / (4 ^ (j + 2) : ℝ))) +
                      (M : ℝ) ^ (-(1 / (2 ^ (j + 2) : ℝ)))) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hC4 (Nat.cast_nonneg M))
                  (by linarith) (by norm_num) (by positivity)

/-- Falling product `∏ i ∈ range n, (β - i)`. -/
noncomputable def fallingProd (β : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (β - (i : ℝ))

lemma fallingProd_ne_zero {β : ℝ} (hβ : β ∉ Set.range ((↑) : ℤ → ℝ)) (n : ℕ) :
    fallingProd β n ≠ 0 := by
  unfold fallingProd
  rw [Finset.prod_ne_zero_iff]
  intro i _ h0
  apply hβ
  exact ⟨(i : ℤ), by push_cast; linarith⟩

lemma hasDerivBound_rpow (n : ℕ) (c β : ℝ) {A B lo hi : ℝ} (hA : 0 < A)
    (hbd : ∀ x ∈ Icc A B, lo ≤ c * fallingProd β n * x ^ (β - n) ∧
      c * fallingProd β n * x ^ (β - n) ≤ hi) :
    HasDerivBound n (fun x => c * x ^ β) A B lo hi := by
  induction n generalizing c β lo hi with
  | zero =>
      intro x hx
      simpa [fallingProd] using hbd x hx
  | succ n ih =>
      refine ⟨fun x => (c * β) * x ^ (β - 1), ?_, ?_⟩
      · intro x hx
        have hxpos : 0 < x := hA.trans_le hx.1
        have h := (Real.hasDerivAt_rpow_const (p := β) (Or.inl hxpos.ne')).const_mul c
        convert h using 1; ring
      · refine ih (c * β) (β - 1) ?_
        intro x hx
        have heq : (c * β) * fallingProd (β - 1) n * x ^ (β - 1 - n) =
            c * fallingProd β (n + 1) * x ^ (β - ((n + 1 : ℕ) : ℝ)) := by
          have hfp : fallingProd β (n + 1) = β * fallingProd (β - 1) n := by
            unfold fallingProd
            rw [Finset.prod_range_succ']
            simp only [Nat.cast_zero, sub_zero, mul_comm]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            push_cast; ring
          have hexp : β - 1 - (n : ℝ) = β - ((n + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hfp, hexp]; ring
        rw [heq]
        exact hbd x hx

/-- Quantitative exponential-sum bound for `∑_{m=0}^{M-1} e(c * (A + m)^β)` on `[A, A + M]`
with `A ≥ 1`, `M ≤ A`, `c ≠ 0`, `β ∉ ℤ`, and `j + 2 > β`. -/
lemma rpow_exp_sum_bound (j : ℕ) {c β : ℝ} (hc : c ≠ 0)
    (hβ : β ∉ Set.range ((↑) : ℤ → ℝ)) (hβlt : β < ((j + 2 : ℕ) : ℝ))
    {A : ℝ} {M : ℕ} (hA : 1 ≤ A) (hM : 1 ≤ M) (hMA : (M : ℝ) ≤ A) :
    let K : ℝ := (2 : ℝ) ^ (((j + 2 : ℕ) : ℝ) - β)
    let lam : ℝ := |c * fallingProd β (j + 2)| * (2 * A) ^ (β - ((j + 2 : ℕ) : ℝ))
    ‖∑ m ∈ Finset.range M, e (c * (A + m) ^ β)‖ ≤
      derivTestConst j K * (M : ℝ) *
        (lam ^ (1 / (4 ^ (j + 1) : ℝ)) +
          ((M : ℝ) ^ (j + 2) * lam) ^ (-(1 / (4 ^ (j + 1) : ℝ))) +
          (M : ℝ) ^ (-(1 / (2 ^ (j + 1) : ℝ)))) := by
  intro K lam
  have hApos : 0 < A := by linarith
  have hK1 : 1 ≤ K := Real.one_le_rpow (by norm_num) (by linarith)
  have hcoef_ne : c * fallingProd β (j + 2) ≠ 0 := mul_ne_zero hc (fallingProd_ne_zero hβ (j + 2))
  have hlam_pos : 0 < lam := by
    have : 0 < |c * fallingProd β (j + 2)| := abs_pos.mpr hcoef_ne
    positivity
  have hpow_bounds : ∀ x ∈ Icc A (A + M),
      (2 * A) ^ (β - ((j + 2 : ℕ) : ℝ)) ≤ x ^ (β - ((j + 2 : ℕ) : ℝ)) ∧
      x ^ (β - ((j + 2 : ℕ) : ℝ)) ≤ K * (2 * A) ^ (β - ((j + 2 : ℕ) : ℝ)) := by
    intro x hx
    have hxpos : 0 < x := hApos.trans_le hx.1
    constructor
    · exact Real.rpow_le_rpow_of_nonpos hxpos (by linarith [hx.2]) (by linarith)
    · calc
        x ^ (β - ((j + 2 : ℕ) : ℝ)) ≤ A ^ (β - ((j + 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hApos hx.1 (by linarith)
        _ = K * (2 * A) ^ (β - ((j + 2 : ℕ) : ℝ)) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hApos.le]
          have h2 : K * (2 : ℝ) ^ (β - ((j + 2 : ℕ) : ℝ)) = 1 := by
            simp only [K]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            simp
          linear_combination -(A ^ (β - ((j + 2 : ℕ) : ℝ))) * h2
  have hdb : HasDerivBound (j + 2) (fun x => c * x ^ β) A (A + M) lam (K * lam) ∨
      HasDerivBound (j + 2) (fun x => c * x ^ β) A (A + M) (-K * lam) (-lam) := by
    by_cases hpos : 0 < c * fallingProd β (j + 2)
    · left
      refine hasDerivBound_rpow (j + 2) c β hApos fun x hx => ?_
      have ⟨hlo, hhi⟩ := hpow_bounds x hx
      have hlam_eq : lam = (c * fallingProd β (j + 2)) * (2 * A) ^ (β - ((j + 2 : ℕ) : ℝ)) := by
        simp only [lam, abs_of_pos hpos]
      rw [hlam_eq]
      constructor <;> nlinarith
    · right
      have hneg : c * fallingProd β (j + 2) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hcoef_ne
      refine hasDerivBound_rpow (j + 2) c β hApos fun x hx => ?_
      have ⟨hlo, hhi⟩ := hpow_bounds x hx
      have hlam_eq : lam = -(c * fallingProd β (j + 2)) * (2 * A) ^ (β - ((j + 2 : ℕ) : ℝ)) := by
        simp only [lam, abs_of_neg hneg]
      rw [hlam_eq]
      constructor <;> nlinarith
  exact deriv_test_iter j K hK1 (fun x => c * x ^ β) A M lam hM hlam_pos hdb

end JSP000954
