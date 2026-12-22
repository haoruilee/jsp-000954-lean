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

public import JSP000954.Equidist
public import JSP000954.TailBound

@[expose] public section

/-!
# Truncated Möbius Sieve and Main Density Theorem for JSP-000954

Combines:
- `lemma_fixed_d` (`Equidist.lean`): `countDiv α d N / N → 1 / d^2` for each fixed `d ≥ 1`.
- `lemma_tail` (`TailBound.lean`): `∑_{D < d < N} countDiv α d N / N` is arbitrarily small for large `D, N`.
- `mobius_prod_primes_tendsto`: `∏_{p ≤ D, prime} (1 - 1 / p^2) → 6 / π^2` from `hasSum_zeta_two`.
to conclude `#{1 ≤ n < N | n.Coprime ⌊n^α⌋₊} / N → 6 / π^2`.
-/

namespace JSP000954

open Finset Filter Set ArithmeticFunction
open scoped Topology BigOperators ArithmeticFunction.Moebius

/-- Product of all primes `p ≤ D`. -/
def primorial (D : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (D + 1)).filter Nat.Prime, p

lemma primorial_pos (D : ℕ) : 0 < primorial D :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos

lemma primorial_squarefree (D : ℕ) : Squarefree (primorial D) := by
  unfold primorial
  have h : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
    intro s hs
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert p s hp ih =>
        rw [Finset.prod_insert hp]
        have hp_pr : p.Prime := hs p (Finset.mem_insert_self p s)
        have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp_pr (hs_pr q hq)).mpr (fun heq => hp (heq ▸ hq))
        exact Nat.squarefree_mul hcop |>.mpr ⟨hp_pr.squarefree, ih hs_pr⟩
  exact h _ fun p hp => (Finset.mem_filter.mp hp).2

lemma prime_dvd_primorial_iff {D p : ℕ} (hp : p.Prime) :
    p ∣ primorial D ↔ p ≤ D := by
  unfold primorial
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hdvd⟩
    have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
    have hq_le : q ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp hdvd
    omega
  · intro hle
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩, dvd_rfl⟩

/-- Möbius sum over divisors of `primorial D` equals the product `∏_{p ≤ D} (1 - 1/p^2)`. -/
lemma sum_moebius_div_sq_eq_prod (D : ℕ) :
    ∑ d ∈ (primorial D).divisors, ((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2 =
      ∏ p ∈ (Finset.range (D + 1)).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ) ^ 2) := by
  unfold primorial
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ∑ d ∈ (∏ p ∈ s, p).divisors, ((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2 =
        ∏ p ∈ s, (1 - (1 : ℝ) / (p : ℝ) ^ 2) := by
    intro s hs
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert p s hp ih =>
        rw [Finset.prod_insert hp, Finset.prod_insert hp]
        have hp_pr : p.Prime := hs p (Finset.mem_insert_self p s)
        have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
        set Q := ∏ q ∈ s, q
        have hcop : Nat.Coprime p Q :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp_pr (hs_pr q hq)).mpr (fun heq => hp (heq ▸ hq))
        have hdiv : (p * Q).divisors = (p.divisors ×ˢ Q.divisors).image (fun x => x.1 * x.2) := by
          ext d
          simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
          constructor
          · rintro ⟨hdvd, hne⟩
            refine ⟨(Nat.gcd d p, Nat.gcd d Q), ⟨⟨Nat.gcd_dvd_right d p, hp_pr.ne_zero⟩,
              ⟨Nat.gcd_dvd_right d Q, (Finset.prod_pos fun q hq => (hs_pr q hq).pos).ne'⟩⟩, ?_⟩
            by_cases hpd : p ∣ d
            · obtain ⟨d', rfl⟩ := hpd
              have hgp : (p * d').gcd p = p := Nat.gcd_eq_right (dvd_mul_right p d')
              have hd'Q : d' ∣ Q := (mul_dvd_mul_iff_left hp_pr.ne_zero).mp hdvd
              have hgQ : (p * d').gcd Q = d' := by
                rw [hcop.gcd_mul_left_cancel, Nat.gcd_eq_left hd'Q]
              rw [hgp, hgQ]
            · have hcp : Nat.Coprime d p := (hp_pr.coprime_iff_not_dvd.mpr hpd).symm
              have hgp : d.gcd p = 1 := hcp
              have hdQ : d ∣ Q := hcp.dvd_of_dvd_mul_left hdvd
              have hgQ : d.gcd Q = d := Nat.gcd_eq_left hdQ
              rw [hgp, hgQ, one_mul]
          · rintro ⟨⟨a, b⟩, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, rfl⟩
            exact ⟨mul_dvd_mul ha hb, mul_ne_zero hp_pr.ne_zero
              (Finset.prod_pos fun q hq => (hs_pr q hq).pos).ne'⟩
        have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((p.divisors ×ˢ Q.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro x hx y hy heq
          simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at hx hy
          dsimp only at heq
          have hc1 : Nat.Coprime x.1 y.2 := (hcop.coprime_dvd_left hx.1.1).coprime_dvd_right hy.2.1
          have hc2 : Nat.Coprime y.1 x.2 := (hcop.coprime_dvd_left hy.1.1).coprime_dvd_right hx.2.1
          have h1 : x.1 = y.1 := Nat.dvd_antisymm
            (hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right x.1 x.2))
            (hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right y.1 y.2))
          have hx1pos : 0 < x.1 := Nat.pos_of_dvd_of_pos hx.1.1 hp_pr.pos
          have h2 : x.2 = y.2 := by
            rw [← h1] at heq; exact Nat.eq_of_mul_eq_mul_left hx1pos heq
          exact Prod.ext h1 h2
        rw [hdiv, Finset.sum_image hinj, Finset.sum_product]
        have hp_div : p.divisors = {1, p} := hp_pr.divisors
        rw [hp_div, Finset.sum_pair (by exact hp_pr.ne_one.symm)]
        have h1 : ∑ b ∈ Q.divisors, ((μ (1 * b) : ℤ) : ℝ) / ((1 * b : ℕ) : ℝ) ^ 2 =
            ∑ b ∈ Q.divisors, ((μ b : ℤ) : ℝ) / (b : ℝ) ^ 2 := by simp
        have h2 : ∑ b ∈ Q.divisors, ((μ (p * b) : ℤ) : ℝ) / ((p * b : ℕ) : ℝ) ^ 2 =
            -((1 : ℝ) / (p : ℝ) ^ 2) * ∑ b ∈ Q.divisors, ((μ b : ℤ) : ℝ) / (b : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hcop_pb : Nat.Coprime p b := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hb)
          rw [isMultiplicative_moebius.map_mul_of_coprime hcop_pb, moebius_apply_prime hp_pr]
          push_cast; ring
        rw [h1, h2, ih hs_pr]
        ring
  exact hgen _ fun p hp => (Finset.mem_filter.mp hp).2

/-- `∑_{d ∣ gcd(g, primorial D)} μ(d) = if gcd(g, primorial D) = 1 then 1 else 0`. -/
lemma sum_moebius_dvd_primorial (D g : ℕ) :
    ∑ d ∈ (primorial D).divisors.filter (· ∣ g), μ d =
      if Nat.Coprime g (primorial D) then 1 else 0 := by
  have hfilt : (primorial D).divisors.filter (· ∣ g) = (Nat.gcd g (primorial D)).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hPne : primorial D ≠ 0 := (primorial_pos D).ne'
    have hGne : Nat.gcd g (primorial D) ≠ 0 := by
      intro h0; exact hPne (Nat.eq_zero_of_gcd_eq_zero_right h0)
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, h1⟩, hGne⟩
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, hPne⟩, h1⟩
  rw [hfilt]
  have hconv := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd g (primorial D))) moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply, Nat.Coprime] at hconv ⊢
  exact hconv

/-- Euler product convergence: `∏_{p ≤ D, prime} (1 - 1 / p^2) → 6 / π^2`. -/
lemma mobius_prod_primes_tendsto :
    Tendsto
      (fun D : ℕ => ∑ d ∈ (primorial D).divisors, ((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2)
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hz2 : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hprod_eq : ∀ D : ℕ,
      (∑ d ∈ (primorial D).divisors, ((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2) * (Real.pi ^ 2 / 6) =
        ∑' n : ℕ, (if Nat.Coprime n (primorial D) then (1 : ℝ) / (n : ℝ) ^ 2 else 0) := by
    intro D
    have hsum_d : ∀ d ∈ (primorial D).divisors,
        HasSum (fun n : ℕ => if d ∣ n then ((μ d : ℤ) : ℝ) / (n : ℝ) ^ 2 else 0)
          ((((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2) * (Real.pi ^ 2 / 6)) := by
      intro d hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hscale : HasSum (fun k : ℕ => (((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2) * ((1 : ℝ) / (k : ℝ) ^ 2))
          ((((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2) * (Real.pi ^ 2 / 6)) := hz2.mul_left _
      have hinj : Function.Injective (fun k : ℕ => d * k) := fun a b h => Nat.eq_of_mul_eq_mul_left hdpos h
      have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ => d * k) →
          (if d ∣ n then ((μ d : ℤ) : ℝ) / (n : ℝ) ^ 2 else 0) = 0 := by
        intro n hn; split_ifs with hdvd
        · exfalso; obtain ⟨k, rfl⟩ := hdvd; exact hn ⟨k, rfl⟩
        · rfl
      refine (hinj.hasSum_iff hzero).mp ?_
      refine hscale.congr_fun fun k => ?_
      simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte]
      push_cast; ring
    have hfin := hasSum_sum (s := (primorial D).divisors) hsum_d
    rw [← Finset.sum_mul] at hfin
    refine hfin.tsum_eq.symm.trans ?_
    congr 1; ext n
    have hsum_n : ∑ d ∈ (primorial D).divisors, (if d ∣ n then ((μ d : ℤ) : ℝ) / (n : ℝ) ^ 2 else 0) =
        ((∑ d ∈ (primorial D).divisors.filter (· ∣ n), μ d : ℤ) : ℝ) * ((1 : ℝ) / (n : ℝ) ^ 2) := by
      rw [← Finset.sum_filter, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hsum_n, sum_moebius_dvd_primorial]
    split_ifs <;> simp
  have htsum_tendsto : Tendsto
      (fun D : ℕ => ∑' n : ℕ, (if Nat.Coprime n (primorial D) then (1 : ℝ) / (n : ℝ) ^ 2 else 0))
      atTop (𝓝 1) := by
    have htail_zero : Tendsto (fun D : ℕ => ∑' k : ℕ, (1 : ℝ) / ((k + D + 1 : ℕ) : ℝ) ^ 2)
        atTop (𝓝 0) := by
      have h := hz2.summable.tendsto_sum_tsum_nat
      have heq : ∀ D : ℕ, ∑' k : ℕ, (1 : ℝ) / ((k + (D + 1) : ℕ) : ℝ) ^ 2 =
          (Real.pi ^ 2 / 6) - ∑ n ∈ Finset.range (D + 1), (1 : ℝ) / (n : ℝ) ^ 2 := by
        intro D
        have hs := hz2.summable.sum_add_tsum_nat_add (D + 1)
        rw [hz2.tsum_eq] at hs
        linarith
      have hlim : Tendsto (fun D : ℕ => (Real.pi ^ 2 / 6) - ∑ n ∈ Finset.range (D + 1), (1 : ℝ) / (n : ℝ) ^ 2)
          atTop (𝓝 0) := by
        have hpart : Tendsto (fun D : ℕ => ∑ n ∈ Finset.range (D + 1), (1 : ℝ) / (n : ℝ) ^ 2)
            atTop (𝓝 (Real.pi ^ 2 / 6)) :=
          hz2.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        have hsub := (tendsto_const_nhds (x := Real.pi ^ 2 / 6)).sub hpart
        rwa [sub_self] at hsub
      exact hlim.congr fun D => by rw [← heq D]; simp only [add_assoc]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using htail_zero.const_add (1 : ℝ)) ?_ ?_
    · filter_upwards with D
      have hs : Summable (fun n : ℕ => if Nat.Coprime n (primorial D) then (1 : ℝ) / (n : ℝ) ^ 2 else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hz2.summable
      calc (1 : ℝ) = (if Nat.Coprime 1 (primorial D) then (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 else 0) := by simp
        _ ≤ ∑' n : ℕ, (if Nat.Coprime n (primorial D) then (1 : ℝ) / (n : ℝ) ^ 2 else 0) :=
            hs.le_tsum 1 fun _ _ => by split_ifs <;> positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with D hD1
      have hs : Summable (fun n : ℕ => if Nat.Coprime n (primorial D) then (1 : ℝ) / (n : ℝ) ^ 2 else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs <;> [exact le_rfl; positivity]) hz2.summable
      rw [← hs.sum_add_tsum_nat_add (D + 1)]
      have hhead : ∑ n ∈ Finset.range (D + 1),
          (if Nat.Coprime n (primorial D) then (1 : ℝ) / (n : ℝ) ^ 2 else 0) = 1 := by
        have h1mem : 1 ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single 1]
        · simp
        · intro n hn hne
          have hnle : n ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          by_cases hn0 : n = 0
          · subst hn0; simp
          · have hge2 : 2 ≤ n := by omega
            obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
            have hpD : p ≤ D := (Nat.le_of_dvd (by omega) hpdvd).trans hnle
            have hpP : p ∣ primorial D := (prime_dvd_primorial_iff hp).mpr hpD
            have hnotcop : ¬Nat.Coprime n (primorial D) := by
              intro hcop
              have := Nat.dvd_gcd hpdvd hpP
              rw [hcop] at this
              exact hp.not_dvd_one this
            simp [hnotcop]
        · intro h; exact absurd h1mem h
      rw [hhead]
      have hs_tail1 : Summable (fun k : ℕ => if (k + (D + 1)).Coprime (primorial D) then
          (1 : ℝ) / ((k + (D + 1) : ℕ) : ℝ) ^ 2 else 0) :=
        hs.comp_injective (add_left_injective (D + 1))
      have hs_tail2 : Summable (fun k : ℕ => (1 : ℝ) / ((k + D + 1 : ℕ) : ℝ) ^ 2) :=
        (hz2.summable.comp_injective (add_left_injective (D + 1))).congr fun k => by
          dsimp only [Function.comp_apply]; simp only [add_assoc]
      refine add_le_add le_rfl ?_
      refine (Summable.tsum_le_tsum (fun k => ?_) hs_tail1 hs_tail2).trans_eq ?_
      · split_ifs
        · simp only [add_assoc, le_refl]
        · positivity
      · congr 1; ext k; simp only [one_div, Nat.cast_add, Nat.cast_one]
  have hfinal := htsum_tendsto.div_const (Real.pi ^ 2 / 6)
  have hval : (1 : ℝ) / (Real.pi ^ 2 / 6) = 6 / Real.pi ^ 2 := by field_simp
  rw [hval] at hfinal
  refine hfinal.congr fun D => ?_
  rw [← hprod_eq D]
  have hne : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  field_simp [hne]

/-- For each fixed `d ≥ 1`, `countDiv α d N / N → 1 / d^2`. -/
lemma countDiv_tendsto {α : ℝ} (hα : 0 < α) (hα' : α ∉ Set.range ((↑) : ℤ → ℝ))
    {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ => (countDiv α d N : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (d : ℝ) ^ 2)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hM_top : Tendsto (fun N : ℕ => (N - 1) / d) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b => by
      filter_upwards [Filter.eventually_ge_atTop (b * d + 1)] with N hN
      exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have h1 := (lemma_fixed_d hα hα' hd).comp hM_top
  have hratio : Tendsto (fun N : ℕ => (((N - 1) / d : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (d : ℝ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => (1 / (d : ℝ)) - ((d + 1 : ℕ) : ℝ) / (d : ℝ) * (1 / (N : ℝ)))
      (h := fun _ => 1 / (d : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Tendsto (fun N : ℕ => ((d + 1 : ℕ) : ℝ) / (d : ℝ) * (1 / (N : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul _
      simpa using tendsto_const_nhds.sub h0
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hge : N - 1 < ((N - 1) / d + 1) * d := by
        have := Nat.div_add_mod (N - 1) d
        have := Nat.mod_lt (N - 1) (by omega : 0 < d)
        nlinarith
      have hcast : (N : ℝ) - (d + 1 : ℕ) ≤ (d : ℝ) * (((N - 1) / d : ℕ) : ℝ) := by
        have h1 : (N - 1 : ℕ) ≤ ((N - 1) / d) * d + d := by
          have : ((N - 1) / d + 1) * d = ((N - 1) / d) * d + d := by ring
          omega
        have h2 : ((N - 1 : ℕ) : ℝ) ≤ (((N - 1) / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub hN, Nat.cast_one] at h2
        push_cast; linarith
      rw [le_div_iff₀ hNpos]
      have : (1 / (d : ℝ) - ((d + 1 : ℕ) : ℝ) / (d : ℝ) * (1 / (N : ℝ))) * (N : ℝ) =
          ((N : ℝ) - ((d + 1 : ℕ) : ℝ)) / (d : ℝ) := by field_simp
      rw [this, div_le_iff₀ hd_pos]
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      calc (((N - 1) / d : ℕ) : ℝ) / (N : ℝ)
          ≤ (((N - 1 : ℕ) : ℝ) / (d : ℝ)) / (N : ℝ) := by gcongr; exact Nat.cast_div_le
        _ ≤ ((N : ℝ) / (d : ℝ)) / (N : ℝ) := by gcongr; exact_mod_cast Nat.sub_le N 1
        _ = 1 / (d : ℝ) := by field_simp
  have hprod := h1.mul hratio
  rw [show (1 / (d : ℝ)) * (1 / (d : ℝ)) = 1 / (d : ℝ) ^ 2 by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (d + 1)] with N hN
  have hMpos : (((N - 1) / d : ℕ) : ℝ) ≠ 0 := by
    have : 1 ≤ (N - 1) / d := Nat.div_pos (by omega) hd
    exact_mod_cast (by omega : (N - 1) / d ≠ 0)
  simp only [Function.comp_apply, countDiv_eq_card_m hα hd]
  rw [div_mul_div_cancel₀ hMpos]

/-- Main pure-Mathlib density theorem for JSP-000954 / Erdős Problem #1149. -/
theorem erdos_1149_tendsto {α : ℝ} (hα : 0 < α) (hα' : α ∉ Set.range ((↑) : ℤ → ℝ)) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.Ico 1 N).filter (fun n => n.Coprime ⌊(n : ℝ) ^ α⌋₊)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: pick `D₁` so `|∏_{p≤D} (1 - 1/p^2) - 6/π^2| < ε / 3` for all `D ≥ D₁`
  have hprod := mobius_prod_primes_tendsto.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))
  obtain ⟨D₁, hD₁⟩ := Filter.eventually_atTop.mp hprod
  -- Step 2: pick `D₂` so tail `< ε / 3` for all `D ≥ D₂` and large `N`
  obtain ⟨D₂, hD₂⟩ := lemma_tail hα hα' (by positivity : 0 < ε / 3)
  set D : ℕ := max 1 (max D₁ D₂)
  have hD_prod := hD₁ D (le_trans (le_max_left _ _) (le_max_right _ _))
  have hD_tail := hD₂ D (le_trans (le_max_right _ _) (le_max_right _ _))
  -- Step 3: for fixed `D`, `∑_{d ∣ P_D} μ(d) * countDiv α d N / N → ∑_{d ∣ P_D} μ(d) / d^2`
  have hmain_tendsto : Tendsto
      (fun N : ℕ => (∑ d ∈ (primorial D).divisors, ((μ d : ℤ) : ℝ) * (countDiv α d N : ℝ)) / (N : ℝ))
      atTop (𝓝 (∑ d ∈ (primorial D).divisors, ((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2)) := by
    have hsum : Tendsto
        (fun N : ℕ => ∑ d ∈ (primorial D).divisors,
          ((μ d : ℤ) : ℝ) * ((countDiv α d N : ℝ) / (N : ℝ)))
        atTop (𝓝 (∑ d ∈ (primorial D).divisors,
          ((μ d : ℤ) : ℝ) * (1 / (d : ℝ) ^ 2))) :=
      tendsto_finsetSum _ fun d hd =>
        (countDiv_tendsto hα hα' (Nat.pos_of_mem_divisors hd)).const_mul _
    refine (hsum.congr fun N => ?_).trans_eq ?_
    · rw [Finset.sum_div]; refine Finset.sum_congr rfl fun d _ => by ring
    · congr 1; refine Finset.sum_congr rfl fun d _ => by ring
  have hmain_ev := hmain_tendsto.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 1).and (hmain_ev.and hD_tail))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hN1, hmainN, htailN⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set S : ℝ := (((Finset.Ico 1 N).filter (fun n => n.Coprime ⌊(n : ℝ) ^ α⌋₊)).card : ℝ)
  set M_D : ℝ := ∑ d ∈ (primorial D).divisors, ((μ d : ℤ) : ℝ) * (countDiv α d N : ℝ)
  set T_D : ℝ := ∑ d ∈ Finset.Ioo D N, (countDiv α d N : ℝ)
  -- Express `M_D` as a sum over `n ∈ Ico 1 N`
  have hMD_eq : M_D = ∑ n ∈ Finset.Ico 1 N,
      if Nat.Coprime (Nat.gcd n ⌊(n : ℝ) ^ α⌋₊) (primorial D) then (1 : ℝ) else 0 := by
    have h1 : M_D = ∑ d ∈ (primorial D).divisors,
        ∑ n ∈ Finset.Ico 1 N, if d ∣ n ∧ d ∣ ⌊(n : ℝ) ^ α⌋₊ then ((μ d : ℤ) : ℝ) else 0 := by
      unfold M_D countDiv
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h2 : ∑ d ∈ (primorial D).divisors,
        (if d ∣ n ∧ d ∣ ⌊(n : ℝ) ^ α⌋₊ then ((μ d : ℤ) : ℝ) else 0) =
        ((∑ d ∈ (primorial D).divisors.filter (· ∣ Nat.gcd n ⌊(n : ℝ) ^ α⌋₊), μ d : ℤ) : ℝ) := by
      rw [← Finset.sum_filter]
      push_cast; congr 1
      ext d; simp [Nat.dvd_gcd_iff]
    rw [h2, sum_moebius_dvd_primorial]
    split_ifs <;> simp
  -- Inclusion-exclusion inequalities: `M_D - T_D ≤ S ≤ M_D`
  have hS_le : S ≤ M_D := by
    rw [hMD_eq]
    calc S = ∑ n ∈ Finset.Ico 1 N, if n.Coprime ⌊(n : ℝ) ^ α⌋₊ then (1 : ℝ) else 0 := by
          simp [S, Finset.sum_boole]
      _ ≤ _ := Finset.sum_le_sum fun n _ => by
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 (by rw [Nat.Coprime] at h1 ⊢; rw [h1]; exact Nat.gcd_one_left _)
          · norm_num
          · exact le_rfl
  have hMD_le : M_D - T_D ≤ S := by
    have hdiff : M_D - S ≤ T_D := by
      have hTD_eq : T_D = ∑ n ∈ Finset.Ico 1 N,
          ∑ d ∈ Finset.Ioo D N, if d ∣ n ∧ d ∣ ⌊(n : ℝ) ^ α⌋₊ then (1 : ℝ) else 0 := by
        unfold T_D countDiv
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => by simp [Finset.sum_boole]
      rw [hMD_eq, hTD_eq]
      have hS_eq : S = ∑ n ∈ Finset.Ico 1 N, if n.Coprime ⌊(n : ℝ) ^ α⌋₊ then (1 : ℝ) else 0 := by
        simp [S, Finset.sum_boole]
      rw [hS_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hnN : n < N := (Finset.mem_Ico.mp hn).2
      split_ifs with h1 h2 h3
      · simp
      · simp only [sub_zero]
        have hne1 : Nat.gcd n ⌊(n : ℝ) ^ α⌋₊ ≠ 1 := h2
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
        have hp_n : p ∣ n := hpdvd.trans (Nat.gcd_dvd_left _ _)
        have hp_f : p ∣ ⌊(n : ℝ) ^ α⌋₊ := hpdvd.trans (Nat.gcd_dvd_right _ _)
        have hp_gt : D < p := by
          by_contra hle; push Not at hle
          have hpP : p ∣ primorial D := (prime_dvd_primorial_iff hp).mpr hle
          have := Nat.dvd_gcd hpdvd hpP
          rw [h1] at this
          exact hp.not_dvd_one this
        have hp_lt : p < N := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hp_n) hnN
        have hpmem : p ∈ Finset.Ioo D N := Finset.mem_Ioo.mpr ⟨hp_gt, hp_lt⟩
        have hle1 : (if p ∣ n ∧ p ∣ ⌊(n : ℝ) ^ α⌋₊ then (1 : ℝ) else 0) ≤
            ∑ d ∈ Finset.Ioo D N, if d ∣ n ∧ d ∣ ⌊(n : ℝ) ^ α⌋₊ then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun d => if d ∣ n ∧ d ∣ ⌊(n : ℝ) ^ α⌋₊ then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hpmem
        rwa [ite_eq_left ⟨hp_n, hp_f⟩] at hle1
      · exfalso; exact h1 (by have hg : Nat.gcd n ⌊(n : ℝ) ^ α⌋₊ = 1 := h3; simp [Nat.Coprime, hg])
      · simp
    linarith
  have hS_up : S / (N : ℝ) ≤ M_D / (N : ℝ) := div_le_div_of_nonneg_right hS_le hNpos.le
  have hS_lo : M_D / (N : ℝ) - T_D / (N : ℝ) ≤ S / (N : ℝ) := by
    rw [← sub_div]; exact div_le_div_of_nonneg_right hMD_le hNpos.le
  rw [Real.dist_eq] at hD_prod hmainN
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [(abs_lt.mp hD_prod).1, (abs_lt.mp hmainN).1]
  · linarith [(abs_lt.mp hD_prod).2, (abs_lt.mp hmainN).2]

end JSP000954
