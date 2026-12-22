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
# JSP-000954 / Erdős Problem #1149 (Palomar Challenge)

The statement of `Erdos1149.erdos_1149` matches
`FormalConjectures/ErdosProblems/1149.lean` in `google-deepmind/formal-conjectures`,
and `Set.partialDensity` / `Set.HasDensity` match
`FormalConjecturesForMathlib/Data/Set/Density.lean`.
-/

open Filter Set
open scoped Topology

namespace Set

/-- Partial density definition matching `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/-- Natural density definition matching `FormalConjecturesForMathlib/Data/Set/Density.lean`. -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

end Set

namespace Erdos1149

/--
Let $\alpha > 0$ be a real number, not an integer. The density of integers $n \ge 1$ for which
$(n, \lfloor n^\alpha \rfloor) = 1$ is $6 / \pi^2$.
-/
theorem erdos_1149 (α : ℝ) (hα : 0 < α) (hα' : α ∉ Set.range ((↑) : ℤ → ℝ)) :
    {n : ℕ | 1 ≤ n ∧ n.Coprime ⌊(n : ℝ) ^ α⌋₊}.HasDensity (6 / Real.pi ^ 2) := by
  sorry

end Erdos1149
