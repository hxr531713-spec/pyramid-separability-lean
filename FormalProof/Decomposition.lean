module

public import FormalProof.Separator

@[expose] public section
noncomputable section
namespace Pyramid
open Matrix

set_option maxHeartbeats 1600000 in
lemma boundary_orbits :
    noise p₀ = ((1/10 : ℝ) : ℂ) •
      (orbit (-heights.1) (-heights.2) + orbit (-heights.2) (-heights.1)) := by
  obtain ⟨_, _, hs, hm, ht, hn⟩ := threshold_moments
  have hp := threshold_root.1
  let z := 4+9*t₀
  have hz : 0 < z := by unfold z; positivity
  have ca : (1-p₀)/4 = 1/z := by
    unfold p₀ z
    field_simp
    ring
  have cb : p₀/9 = t₀/z := by unfold p₀ z; ring
  have norm (u : ℝ) : 5*u / D heights.1 heights.2 =
      5*(2*(g-1)+4*t₀)*u / z := by
    apply (div_eq_div_iff (by unfold D; positivity) hz.ne').mpr
    unfold z
    linear_combination -5*u*hn
  have swap : D (-heights.2) (-heights.1) = D heights.1 heights.2 := by unfold D; ring
  have sign : D (-heights.1) (-heights.2) = D heights.1 heights.2 := by unfold D; ring
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  simp only [noise_entry, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, orbit_entry,
    ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_inj, ca, cb, swap, sign, norm]
  unfold pattern
  linear_combination
    (band i k 4*band j l 2 - band i k 5*band j l 3 +
     band i k 2*band j l 4 + band i k 3*band j l 5)/8/z * hs -
    (band i k 1*band j l 0 + band i k 0*band j l 1)/4/z * hm -
    (band i k 1*band j l 1)/z * ht

/-- A7. Each of the ten product projectors has exactly the same weight. -/
theorem boundary_ten :
    ∃ u w : Fin 10 → Fin 3 → ℂ,
      (∀ i, star (u i) ⬝ᵥ u i = 1) ∧ (∀ i, star (w i) ⬝ᵥ w i = 1) ∧
      noise p₀ = ∑ i, ((1/10 : ℝ) : ℂ) •
        vecMulVec (tensor (u i) (w i)) (star (tensor (u i) (w i))) := by
  refine ⟨Fin.append (ray (-heights.1)) (ray (-heights.2)),
    Fin.append (fun j : Fin 5 => ray (-heights.2) (2*j))
      (fun j : Fin 5 => ray (-heights.1) (2*j)), ?_, ?_, ?_⟩
  · rw [Fin.forall_fin_add (m := 5) (n := 5)]
    constructor <;> intro j <;> simp only [Fin.append_left, Fin.append_right] <;> exact ray_unit _ _
  · rw [Fin.forall_fin_add (m := 5) (n := 5)]
    constructor <;> intro j <;> simp only [Fin.append_left, Fin.append_right] <;> exact ray_unit _ _
  · rw [boundary_orbits, Fin.sum_univ_add (a := 5) (b := 5)]
    simp only [Fin.append_left, Fin.append_right, orbit, smul_add, Finset.smul_sum]

theorem noise_separable_boundary : IsSeparable (noise p₀) := by
  obtain ⟨u, w, hu, hw, he⟩ := boundary_ten
  refine ⟨10, fun _ => 1/10, u, w, fun _ => by norm_num, ?_, hu, hw, he⟩
  norm_num

end Pyramid
end
