module

public import FormalProof.Convexity

public section

/-- The sum/difference transform doubles the squared Euclidean norm. -/
theorem main_theorem (x y : ℝ) :
    (x + y) ^ 2 + (x - y) ^ 2 = 2 * energy x y := by
  rw [expand_plus, expand_minus]
  exact cancel_cross (x ^ 2) (2 * x * y) (y ^ 2)

#print axioms main_theorem

namespace Pyramid
open Matrix

/-- The minimum includes all complex unit product states and is attained. -/
theorem pyramid_minimum :
    IsLeast {t : ℝ | ∃ u w : Fin 3 → ℂ, star u ⬝ᵥ u = 1 ∧ star w ⬝ᵥ w = 1 ∧
      star (tensor u w) ⬝ᵥ (P *ᵥ tensor u w) = (t : ℂ)}
      ((1 - Real.sqrt ((3*Real.sqrt 5 - 5)/2))/2) := by
  constructor
  · obtain ⟨u, hu, he⟩ := attained
    exact ⟨u, u, hu, hu, by rw [expectation, he]; rfl⟩
  · rintro t ⟨u, w, hu, hw, ht⟩
    rw [expectation, Complex.ofReal_inj] at ht
    change epsilon ≤ t
    rw [← ht, ← epsilon_closed]
    exact complex_lower u w hu hw

#print axioms pyramid_minimum

open scoped ComplexOrder

/-- C-001. Sharp product overlap, optimal witness shift, and the white-noise test.
The strict threshold below describes detection by this witness family. -/
theorem main_theorem :
    IsLeast {t : ℝ | ∃ u w : Fin 3 → ℂ, star u ⬝ᵥ u = 1 ∧ star w ⬝ᵥ w = 1 ∧
      star (tensor u w) ⬝ᵥ (P *ᵥ tensor u w) = (t : ℂ)} epsilon ∧
    0 < epsilon ∧
    (∀ t : ℝ, (∀ ρ : Operator, IsSeparable ρ → 0 ≤ trace (witness t * ρ)) ↔ t ≤ epsilon) ∧
    trace (witness epsilon * noise (9*epsilon/5)) = 0 ∧
    ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      (noise z).PosSemidef ∧ trace (noise z) = 1 ∧
      (Matrix.of fun x y : Fin 3 × Fin 3 => noise z (y.1,x.2) (x.1,y.2)).PosSemidef ∧
      (Matrix.of fun x y : Fin 3 × Fin 3 => noise z (x.1,y.2) (y.1,x.2)).PosSemidef ∧
      trace (witness epsilon * noise z) = ((5*z/9 - epsilon : ℝ) : ℂ) ∧
      (trace (witness epsilon * noise z) < 0 ↔ z < 9*epsilon/5) ∧
      (z < 9*epsilon/5 → ¬ IsSeparable (noise z)) := by
  refine ⟨pyramid_minimum, epsilon_pos, witness_iff, ?_, ?_⟩
  · rw [noise_trace, show 5*(9*epsilon/5)/9 - epsilon = 0 by ring, Complex.ofReal_zero]
  intro z hz hz'
  obtain ⟨hpos, htr⟩ := noise_density z hz hz'
  obtain ⟨ha, hb⟩ := noise_partial z
  refine ⟨hpos, htr, ha.symm ▸ hpos, hb.symm ▸ hpos, noise_trace epsilon z,
    noise_detection z, ?_⟩
  intro h hs
  exact not_le_of_gt ((noise_detection z).mpr h)
    ((witness_iff epsilon).mpr (le_refl epsilon) (noise z) hs)

#print axioms Pyramid.main_theorem

/-- Exact separability threshold for the complex two-qutrit Pyramid white-noise line. -/
theorem noise_separable_iff (z : ℝ) (_hz : 0 ≤ z) (hz' : z ≤ 1) :
    IsSeparable (noise z) ↔ p₀ ≤ z := by
  constructor
  · intro hs
    exact le_of_not_gt fun hlt => noise_entangled_below z hlt hs
  · intro hge
    exact noise_separable_above z hge hz'

#print axioms Pyramid.noise_separable_iff

end Pyramid
