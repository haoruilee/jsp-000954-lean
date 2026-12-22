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

public import JSP000954

@[expose] public section

/-!
# Independent Pure-Mathlib Semantic Bridge for JSP-000954 (Erdős Problem #1149)

Verifies without modifying any proof file that `Erdos1149.erdos_1149` implies pure-`Mathlib`
statements whose signatures refer to zero `JSP000954` or `Set.HasDensity` definitions:

1. `ambient_erdos_1149_unfolded_ncard`: exact unfolded `Set.ncard` formulation of
   `FormalConjectures/ErdosProblems/1149.lean`.
2. `ambient_jsp_000954_catalog_gcd`: literal `JSP-000954` catalog question using `Nat.gcd`
   and `Finset.Icc 1 N`.
3. `ambient_erdos_1149_floor_int`: integer-floor `⌊(n : ℝ) ^ α⌋` (`ℤ`) equivalence.
-/

open Filter Set
open scoped Topology

namespace JSP000954Audit

/-- Pure-Mathlib unfolded `Set.ncard` statement matching `FormalConjectures/ErdosProblems/1149.lean`. -/
theorem ambient_erdos_1149_unfolded_ncard (α : ℝ) (hα : 0 < α)
    (hα' : α ∉ Set.range ((↑) : ℤ → ℝ)) :
    Tendsto
      (fun b : ℕ =>
        (({n : ℕ | 1 ≤ n ∧ n.Coprime ⌊(n : ℝ) ^ α⌋₊} ∩ Set.univ) ∩ Set.Iio b).ncard /
          ((Set.univ ∩ Set.Iio b).ncard : ℝ))
      atTop (𝓝 (6 / Real.pi ^ 2)) :=
  Erdos1149.erdos_1149 α hα hα'

/-- Literal `JSP-000954` catalog formulation using `Nat.gcd` over `{1, ..., N}`. -/
theorem ambient_jsp_000954_catalog_gcd (α : ℝ) (hα : 0 < α)
    (hα' : α ∉ Set.range ((↑) : ℤ → ℝ)) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => Nat.gcd n ⌊(n : ℝ) ^ α⌋₊ = 1)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have h1 := (JSP000954.erdos_1149_tendsto hα hα').comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine (show Tendsto (fun N : ℕ => 1 + (1 : ℝ) / (N : ℝ)) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.add h0).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    push_cast; field_simp [hNne]
  have hprod : Tendsto (fun N : ℕ =>
      (((Finset.Ico 1 (N + 1)).filter (fun n => n.Coprime ⌊(n : ℝ) ^ α⌋₊)).card : ℝ) /
        ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) / (N : ℝ)))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
    simpa only [Function.comp_apply, mul_one] using h1.mul hratio
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN1ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N + 1 ≠ 0)
  have hset : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  simp only [hset, Nat.Coprime]
  field_simp [hN1ne]

/-- Equivalent integer-floor formulation `Nat.gcd n ⌊(n : ℝ) ^ α⌋.toNat = 1` (`ℤ`-floor). -/
theorem ambient_erdos_1149_int_floor (α : ℝ) (hα : 0 < α)
    (hα' : α ∉ Set.range ((↑) : ℤ → ℝ)) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => Nat.Coprime n ⌊(n : ℝ) ^ α⌋.toNat)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  refine (ambient_jsp_000954_catalog_gcd α hα hα').congr fun N => ?_
  congr 2

end JSP000954Audit
