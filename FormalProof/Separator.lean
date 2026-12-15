module

public import FormalProof.Orbit

@[expose] public section
noncomputable section
namespace Pyramid
open Matrix

/-- The scaled two-square certificate on real entries, in zero-based indices. -/
def score (U V : ℝ) (q : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  V*(U^2+V)*(q 0 0 0 0 + q 0 1 0 1 + q 1 0 1 0 + q 1 1 1 1) +
  V*(q 2 0 2 0 + q 2 1 2 1 + q 0 2 0 2 + q 1 2 1 2) + q 2 2 2 2 +
  2*U*V*((q 2 0 0 0 - q 2 1 0 1 - 2*q 2 0 1 1) +
         (q 0 2 0 0 - q 1 2 1 0 + 2*q 0 2 1 1))

set_option maxHeartbeats 800000 in
lemma score_real (U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) (u w : Fin 3 → ℝ) :
    0 ≤ score U V (fun i j k l => u i * u k * (w j * w l)) := by
  let l := Real.sqrt (u 0^2 + u 1^2)
  let m := Real.sqrt (w 0^2 + w 1^2)
  have hl : 0 ≤ l := Real.sqrt_nonneg _
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hl2 : u 0^2 + u 1^2 = l^2 := (Real.sq_sqrt (by positivity)).symm
  have hm2 : w 0^2 + w 1^2 = m^2 := (Real.sq_sqrt (by positivity)).symm
  have L := phase_bound (u 0) (u 1) (u 2) (w 0) (w 1) l m hl hl2 hm2
  have J := phase_bound (w 0) (-(w 1)) (w 2) (u 0) (u 1) m l hm
    (by linarith only [hm2]) hl2
  calc
    0 ≤ V*(U*l*m-|u 2| * m-|w 2| * l)^2 + (V*l*m-|u 2| * |w 2|)^2 := by positivity
    _ ≤ V*(U^2+V)*l^2*m^2 + V*(|u 2|^2*m^2+|w 2|^2*l^2) + |u 2|^2*|w 2|^2 +
        2*U*V*(u 2*(u 0*(w 0^2-w 1^2)-2*u 1*w 0*w 1) +
               w 2*(w 0*(u 0^2-u 1^2)+2*w 1*u 0*u 1)) := by
      linear_combination 2*U*V*L + 2*U*V*J
    _ = _ := by
      rw [sq_abs, sq_abs, ← hl2, ← hm2]
      unfold score
      ring

/-- On Hermitian matrices, taking the real part after the first partial
transpose average implements both local transpose averages. -/
def separator (U V : ℝ) (A : Operator) : ℝ :=
  score U V (fun i j k l => (1/2)*((A (i,j) (k,l)).re + (A (k,j) (i,l)).re))

set_option maxHeartbeats 2400000 in
lemma separator_product (U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) (u w : Fin 3 → ℂ) :
    0 ≤ separator U V (vecMulVec (tensor u w) (star (tensor u w))) := by
  let A := vecMulVec (tensor u w) (star (tensor u w))
  let a₁ := fun i => (u i).re
  let a₂ := fun i => (u i).im
  let b₁ := fun i => (w i).re
  let b₂ := fun i => (w i).im
  let q := fun (s t : Fin 3 → ℝ) (i j k l : Fin 3) => s i * s k * (t j * t l)
  have split (i j k l : Fin 3) :
      (1/2)*((A (i,j) (k,l)).re + (A (k,j) (i,l)).re) =
        q a₁ b₁ i j k l + q a₁ b₂ i j k l + q a₂ b₁ i j k l + q a₂ b₂ i j k l := by
    simp [A, vecMulVec_apply, tensor, q, a₁, a₂, b₁, b₂]
    ring
  calc
    0 ≤ score U V (q a₁ b₁) + score U V (q a₁ b₂) +
        score U V (q a₂ b₁) + score U V (q a₂ b₂) := by
      exact add_nonneg (add_nonneg (add_nonneg (score_real U V hU hV a₁ b₁)
        (score_real U V hU hV a₁ b₂)) (score_real U V hU hV a₂ b₁))
        (score_real U V hU hV a₂ b₂)
    _ = separator U V A := by
      unfold separator score
      simp only [split]
      ring

set_option maxHeartbeats 2400000 in
lemma separator_separable (U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (A : Operator) (ha : IsSeparable A) : 0 ≤ separator U V A := by
  obtain ⟨n, s, u, w, hs, _, _, _, rfl⟩ := ha
  calc
    0 ≤ ∑ i, s i * separator U V
        (vecMulVec (tensor (u i) (w i)) (star (tensor (u i) (w i)))) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hs i) (separator_product U V hU hV _ _)
    _ = _ := by
      simp only [separator, score, Matrix.sum_apply, Complex.re_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring

set_option maxHeartbeats 1200000 in
lemma separator_noise (U V z : ℝ) :
    separator U V (noise z) =
      (1-z)/4 * (V*(U^2+V)*(2*(g-1)) + 2*V*(3-g) - 4*U*V*(2*(3-g)*h)) +
      z/9 * (4*V*(U^2+V)+4*V+1) := by
  simp only [separator, score, noise_entry, Complex.ofReal_re]
  norm_num [pattern, band]
  ring

lemma separator_exact (z : ℝ) :
    let U := heights.1 + heights.2
    let V := heights.1 * heights.2
    separator U V (noise z) =
      ((4+9*t₀)*(z-p₀)/36) * (4*V*(U^2+V)+4*V+1) := by
  intro U V
  obtain ⟨_, _, hs, hm, ht, _⟩ := threshold_moments
  have touch : V*(U^2+V)*(2*(g-1)) + 2*V*(3-g) - 4*U*V*(2*(3-g)*h) +
      t₀ * (4*V*(U^2+V)+4*V+1) = 0 := by
    unfold U V
    linear_combination
      2*(heights.1+heights.2)*(heights.1*heights.2)*hs - (heights.1*heights.2)*hm - ht
  have h₀ := threshold_root.1
  have scale : (4+9*t₀)*(z-p₀)/36 = z/9 - (1-z)/4*t₀ := by
    unfold p₀
    field_simp
    ring
  rw [separator_noise, scale]
  linear_combination (1-z)/4*touch

/-- A6. No assumption on the local phases or the number of terms. -/
theorem noise_entangled_below (z : ℝ) (hz : z < p₀) : ¬ IsSeparable (noise z) := by
  intro hs
  obtain ⟨hy, hyx, _⟩ := threshold_moments
  have hx : 0 < heights.1 := by linarith
  have ht := threshold_root.1
  have hn := separator_separable (heights.1+heights.2) (heights.1*heights.2)
    (by positivity) (by positivity) _ hs
  rw [separator_exact] at hn
  have hp : 0 < (4+9*t₀)*(p₀-z)/36 := by
    have hd : 0 < p₀-z := by linarith
    positivity
  exact not_le_of_gt (mul_neg_of_neg_of_pos
    (by linarith only [hp] : (4+9*t₀)*(z-p₀)/36 < 0) (by positivity)) hn

end Pyramid
end
