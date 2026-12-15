module

public import FormalProof.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

lemma expand_plus (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by
  ring

lemma expand_minus (x y : ℝ) : (x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2 := by
  ring

lemma cancel_cross (a b c : ℝ) : (a + b + c) + (a - b + c) = 2 * (a + c) := by
  ring

noncomputable section
namespace Pyramid
open Matrix

/-- Positive diagonal parameter, defined without differentiating the quotient. -/
def r : ℝ := Real.sqrt (1+a) - h

def c : ℝ := r^2/8

def N (x y : ℝ) := (1/2 + a*x^2)*(1/2 + a*y^2) - h/2*(x+y)

def D (x y : ℝ) := (1+x^2)*(1+y^2)

lemma root_data : 0 < r ∧ r < 1/2 ∧ r^2 + 2*h*r = 1 := by
  have ha : 0 < a := by linarith [a_bounds.1]
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hp : 0 < r := by
    unfold r h
    linarith [Real.sqrt_lt_sqrt ha.le (show a < 1+a by linarith)]
  have hr : r^2 + 2*h*r = 1 := by
    unfold r
    linear_combination Real.sq_sqrt (show 0 ≤ 1+a by positivity) - h_sq
  refine ⟨hp, ?_, hr⟩
  have ht : 3/4 < h := by nlinarith [a_bounds.1, h_sq]
  by_contra! hbad
  nlinarith

/-- The three coefficient matches after cancellation of the mixed term. -/
lemma sos_coeff :
    (a^2-c)*r^2 = 1/8 ∧
    2*r*((a/2-c)+(a^2-c)*r^2) = h/2 ∧
    2*(a/2-c)*r^2 + 3*(a^2-c)*r^4 = 1/4-c := by
  have hr := root_data.2.2
  have hb : (a^2-c)*r^2 = 1/8 := by
    unfold c
    linear_combination r^2*a_sq - r^2/2*h_sq + (2*h*r+1-r^2)/8*hr
  refine ⟨hb, ?_, ?_⟩
  · rw [hb]
    unfold c
    linear_combination -r*h_sq + (h/2-r/4)*hr
  · unfold c at *
    linear_combination (2+3*r^2)*hb - 2*r^2*a_sq

/-- A4, with A = a/2 - c and B = a² - c. -/
lemma A4_sos (x y : ℝ) :
    N x y - c * D x y =
      (a^2-c)*(x*y-r^2)^2 +
      (a/2-c-(a^2-c)*r^2)*((x-r)^2+(y-r)^2) +
      (a^2-c)*r^2*(x+y-2*r)^2 := by
  unfold N D
  linear_combination (x+y)*sos_coeff.2.1 - sos_coeff.2.2

lemma A4_nonneg (x y : ℝ) : 0 ≤ N x y - c * D x y := by
  obtain ⟨hp, hu, _⟩ := root_data
  have hc : c < 1/32 := by unfold c; nlinarith
  have hb : 0 < a^2-c := by nlinarith [a_sq, a_bounds.1]
  have hd : 0 < a/2-c-(a^2-c)*r^2 := by rw [sos_coeff.1]; linarith [a_bounds.1]
  rw [A4_sos]
  positivity

lemma A4_touch : N r r = c * D r r := by
  have hs := A4_sos r r
  linarith only [show N r r - c * D r r = 0 by rw [hs]; ring]

/-- Overlap for two real vectors, with no normalization assumption. -/
def realF (u w : Fin 3 → ℝ) : ℝ :=
  ∑ j, (v j ⬝ᵥ u)^2 * (v (2*j) ⬝ᵥ w)^2

/-- The sum of the five Born probabilities. -/
def F (u w : Fin 3 → ℂ) : ℝ :=
  ∑ j : Fin 5, Complex.normSq (star (p j) ⬝ᵥ tensor u w)

lemma expectation (u w : Fin 3 → ℂ) :
    star (tensor u w) ⬝ᵥ (P *ᵥ tensor u w) = (F u w : ℂ) := by
  unfold F P
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul,
    Matrix.star_dotProduct (tensor u w) (p j), Complex.star_def, mul_comm, Complex.mul_conj]

/-- A zero component receives weight zero and may use any unit direction. -/
lemma normalize_real (x : Fin 3 → ℝ) :
    0 ≤ x ⬝ᵥ x ∧ ∃ X : Fin 3 → ℝ, X ⬝ᵥ X = 1 ∧
      ∀ j, (v j ⬝ᵥ x)^2 = (x ⬝ᵥ x) * (v j ⬝ᵥ X)^2 := by
  have hx : 0 ≤ x ⬝ᵥ x := by
    simp [dotProduct, Fin.sum_univ_succ]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  refine ⟨hx, ?_⟩
  by_cases hzero : x ⬝ᵥ x = 0
  · have he : x = 0 := dotProduct_self_eq_zero.mp hzero
    refine ⟨v 0, (v_geometry 0 0).1, ?_⟩
    simp [he]
  have hn := (Real.sqrt_ne_zero hx).mpr hzero
  refine ⟨(Real.sqrt (x ⬝ᵥ x))⁻¹ • x, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp
    nlinarith [Real.sq_sqrt hx]
  · intro j
    rw [dotProduct_smul, smul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hx]

/-- Squared weight of the real component of a complex vector. -/
def weight (u : Fin 3 → ℂ) := (fun i => (u i).re) ⬝ᵥ (fun i => (u i).re)

lemma split_local (u : Fin 3 → ℂ) (hu : star u ⬝ᵥ u = 1) :
    0 ≤ weight u ∧ weight u ≤ 1 ∧
    ∃ X Y : Fin 3 → ℝ, X ⬝ᵥ X = 1 ∧ Y ⬝ᵥ Y = 1 ∧ ∀ j,
      Complex.normSq (star (fun i => (v j i : ℂ)) ⬝ᵥ u) =
        weight u * (v j ⬝ᵥ X)^2 + (1-weight u) * (v j ⬝ᵥ Y)^2 := by
  let x := fun i => (u i).re
  let y := fun i => (u i).im
  have he : x ⬝ᵥ x + y ⬝ᵥ y = 1 := by
    have hh := congrArg Complex.re hu
    simpa [dotProduct, Complex.star_def, Complex.re_sum, Finset.sum_add_distrib, x, y] using hh
  obtain ⟨hx, X, hX, fx⟩ := normalize_real x
  obtain ⟨hy, Y, hY, fy⟩ := normalize_real y
  change 0 ≤ x ⬝ᵥ x ∧ x ⬝ᵥ x ≤ 1 ∧ _
  refine ⟨hx, by linarith, X, Y, hX, hY, ?_⟩
  intro j
  have im : 1 - weight u = y ⬝ᵥ y := by change 1 - x ⬝ᵥ x = _; linarith
  rw [im, ← fy j]
  change _ = (x ⬝ᵥ x) * _ + _
  rw [← fx j]
  simp [Complex.normSq_apply, dotProduct, Complex.re_sum, Complex.im_sum, x, y, sq]

/-- A1. The four coefficients are products of the real/imaginary squared norms. -/
lemma A1_realification (u w : Fin 3 → ℂ) (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1) :
    0 ≤ weight u ∧ weight u ≤ 1 ∧ 0 ≤ weight w ∧ weight w ≤ 1 ∧
    ∃ X Y Z T : Fin 3 → ℝ,
      X ⬝ᵥ X = 1 ∧ Y ⬝ᵥ Y = 1 ∧ Z ⬝ᵥ Z = 1 ∧ T ⬝ᵥ T = 1 ∧
      F u w = weight u * weight w * realF X Z +
        weight u * (1-weight w) * realF X T +
        (1-weight u) * weight w * realF Y Z +
        (1-weight u) * (1-weight w) * realF Y T := by
  obtain ⟨u0, u1, X, Y, hX, hY, fu⟩ := split_local u hu
  obtain ⟨w0, w1, Z, T, hZ, hT, fw⟩ := split_local w hw
  refine ⟨u0, u1, w0, w1, X, Y, Z, T, hX, hY, hZ, hT, ?_⟩
  simp only [realF, Finset.mul_sum, ← Finset.sum_add_distrib, F]
  apply Finset.sum_congr rfl
  intro j _
  unfold p
  rw [tensor_dot, Complex.normSq_mul, fu j, fw (2*j)]
  ring

lemma A1_transfer (L : ℝ)
    (bound : ∀ x y : Fin 3 → ℝ, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 → L ≤ realF x y)
    (u w : Fin 3 → ℂ) (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1) :
    L ≤ F u w := by
  obtain ⟨u0, u1, w0, w1, X, Y, Z, T, hX, hY, hZ, hT, he⟩ :=
    A1_realification u w hu hw
  have u2 : 0 ≤ 1-weight u := by linarith
  have w2 : 0 ≤ 1-weight w := by linarith
  rw [he]
  linear_combination
    weight u * weight w * bound X Z hX hZ +
    weight u * (1-weight w) * bound X T hX hT +
    (1-weight u) * weight w * bound Y Z hY hZ +
    (1-weight u) * (1-weight w) * bound Y T hY hT

#print axioms A1_transfer
#print axioms expectation
#print axioms A4_nonneg

/- Orthogonality of the constant, first and second modes on the five-point orbit. -/
set_option maxHeartbeats 1200000 in
lemma orbit_sum (x u s w t y U S' W T : ℝ) :
    (∑ j : Fin 5, (x + u*C j + s*S j + w*C (2*j) + t*S (2*j)) *
      (y + U*C j + S'*S j + W*C (2*j) + T*S (2*j))) =
    5*x*y + 5/2*(u*U + s*S' + w*W + t*T) := by
  obtain ⟨hd, hd2, hb, he, had, _⟩ := pentagon
  norm_num [Fin.sum_univ_succ, C, S]
  linear_combination
    2*(x*(U+W)+y*(u+w))*hd +
    2*(u*U+w*W)*(hd2+a_sq) - 4*(u*W+w*U)*had +
    2*(s*S'+t*T)*(hb+he-a_sq)

lemma local_mode (x y z : ℝ) (j : Fin 5) :
    (x*C j + y*S j + h*z)^2 =
      ((x^2+y^2)/2 + a*z^2) + (2*h*z*x)*C j + (2*h*z*y)*S j +
        ((x^2-y^2)/2)*C (2*j) + (x*y)*S (2*j) := by
  obtain ⟨hc, hs, _⟩ := double_angle j
  have hu := plane_gram j j
  rw [sub_self] at hu
  change C j * C j + S j * S j = 1 at hu
  rw [hc, hs]
  linear_combination (x^2+y^2)/2*hu + z^2*h_sq

lemma scaled_dot (u : Fin 3 → ℝ) (j : Fin 5) :
    (1+a)*(v j ⬝ᵥ u)^2 = (u 0*C j + u 1*S j + h*u 2)^2 := by
  have ha : 0 < 1+a := by linarith [a_bounds.1]
  have hn := (Real.sqrt_pos.mpr ha).ne'
  rw [← Real.sq_sqrt ha.le, ← mul_pow]
  congr 1
  simp [v, dotProduct, Fin.sum_univ_succ]
  field_simp
  ring

/-- Homogeneous expansion, so that a vertical vector needs no choice of phase. -/
lemma A2_expansion (u w : Fin 3 → ℝ) :
    (1+a)^2 * realF u w =
      5 * (((u 0^2+u 1^2)/2 + a*u 2^2)*((w 0^2+w 1^2)/2 + a*w 2^2) +
        h/2 * (u 2 * (u 0*(w 0^2-w 1^2) - 2*u 1*w 0*w 1) +
               w 2 * (w 0*(u 0^2-u 1^2) + 2*w 1*u 0*u 1))) := by
  have hs : (1+a)^2 * realF u w =
      ∑ j : Fin 5, (u 0*C j + u 1*S j + h*u 2)^2 *
        (w 0*C (2*j) + w 1*S (2*j) + h*w 2)^2 := by
    unfold realF
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← scaled_dot, ← scaled_dot]
    ring
  rw [hs]
  have sec (j : Fin 5) :
      (w 0*C (2*j) + w 1*S (2*j) + h*w 2)^2 =
        ((w 0^2+w 1^2)/2 + a*w 2^2) + ((w 0^2-w 1^2)/2)*C j +
        (-(w 0*w 1))*S j + (2*h*w 2*w 0)*C (2*j) + (2*h*w 2*w 1)*S (2*j) := by
    rw [local_mode, (double_angle j).2.2.1, (double_angle j).2.2.2]
    ring
  simp_rw [sec, local_mode]
  rw [orbit_sum]
  ring

/-- Phase minimum in homogeneous coordinates (two radii, two absolute heights). -/
def radial (l m x y : ℝ) :=
  (l^2/2 + a*x^2)*(m^2/2 + a*y^2) - h/2*(x*l*m^2 + y*m*l^2)

lemma phase_bound (x y z X Y l m : ℝ) (hl : 0 ≤ l)
    (hl2 : x^2+y^2 = l^2) (hm2 : X^2+Y^2 = m^2) :
    -(|z| * l * m^2) ≤ z*(x*(X^2-Y^2) - 2*y*X*Y) := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity : 0 ≤ |z| * l * m^2)).1
  calc
    _ ≤ (z*(x*(X^2-Y^2) - 2*y*X*Y))^2 + (z*(y*(X^2-Y^2)+2*x*X*Y))^2 := by
      linarith only [sq_nonneg (z*(y*(X^2-Y^2)+2*x*X*Y))]
    _ = z^2*(x^2+y^2)*(X^2+Y^2)^2 := by ring
    _ = _ := by rw [hl2, hm2, mul_pow, mul_pow, sq_abs]

lemma A2_min (u w : Fin 3 → ℝ) (l m : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hl2 : u 0^2 + u 1^2 = l^2) (hm2 : w 0^2 + w 1^2 = m^2) :
    5 * radial l m |u 2| |w 2| ≤ (1+a)^2 * realF u w := by
  have H := phase_bound (u 0) (u 1) (u 2) (w 0) (w 1) l m hl hl2 hm2
  have K := phase_bound (w 0) (-(w 1)) (w 2) (u 0) (u 1) m l hm
    (by linarith only [hm2]) hl2
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  rw [A2_expansion, hl2, hm2]
  unfold radial
  rw [sq_abs, sq_abs]
  linear_combination 5*h/2*H + 5*h/2*K

/-- Homogenizing the certificate avoids any division by a planar radius. -/
lemma radial_lower (l m x y : ℝ) :
    c * (l^2+x^2) * (m^2+y^2) ≤ radial l m x y := by
  have cert : radial l m x y - c * (l^2+x^2) * (m^2+y^2) =
      (a^2-c)*(x*y-r^2*l*m)^2 +
      (a/2-c-(a^2-c)*r^2)*((x*m-r*l*m)^2+(y*l-r*l*m)^2) +
      (a^2-c)*r^2*(x*m+y*l-2*r*l*m)^2 := by
    unfold radial
    linear_combination (x*m+y*l)*l*m*sos_coeff.2.1 - (l*m)^2*sos_coeff.2.2
  obtain ⟨hp, hu, _⟩ := root_data
  have hc : c < 1/32 := by unfold c; nlinarith
  have hb : 0 < a^2-c := by nlinarith [a_sq, a_bounds.1]
  have hd : 0 < a/2-c-(a^2-c)*r^2 := by rw [sos_coeff.1]; linarith [a_bounds.1]
  have hn : 0 ≤ radial l m x y - c * (l^2+x^2) * (m^2+y^2) := by
    rw [cert]
    positivity
  linarith only [hn]

lemma real_lower (u w : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1) :
    5*c / (1+a)^2 ≤ realF u w := by
  let L (x : Fin 3 → ℝ) := Real.sqrt (x 0^2 + x 1^2)
  have plane (x : Fin 3 → ℝ) : x 0^2 + x 1^2 = L x ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm
  have unit (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) : L x ^ 2 + |x 2| ^ 2 = 1 := by
    rw [← plane x, sq_abs]
    simp [dotProduct, Fin.sum_univ_succ] at hx
    linarith only [hx]
  have H := A2_min u w (L u) (L w) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (plane u) (plane w)
  have K := radial_lower (L u) (L w) |u 2| |w 2|
  rw [unit u hu, unit w hw] at K
  have ha : 0 < 1+a := by linarith [a_bounds.1]
  apply (div_le_iff₀ (by positivity : 0 < (1+a)^2)).mpr
  linarith only [H, K]

lemma complex_lower (u w : Fin 3 → ℂ) (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1) :
    5*c / (1+a)^2 ≤ F u w :=
  A1_transfer _ real_lower u w hu hw

/-- The proposed minimum in the original radical form. -/
def epsilon : ℝ := (1 - Real.sqrt ((3*Real.sqrt 5 - 5)/2))/2

lemma epsilon_closed : 5*c / (1+a)^2 = epsilon := by
  have ha : 0 < 1+a := by linarith [a_bounds.1]
  have hg : 2 < g ∧ g < 3 := by
    have H := a_bounds
    unfold a at H
    constructor <;> linarith
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have ht : 0 < 3-g := by linarith [hg.2]
  have hs : Real.sqrt ((3*g-5)/2) = (3-g)*h*Real.sqrt (1+a) := by
    apply (Real.sqrt_eq_iff_eq_sq (by linarith [hg.1]) (by positivity)).mpr
    rw [mul_pow, mul_pow, h_sq, Real.sq_sqrt ha.le]
    unfold a
    linear_combination (17-g^2)/16*g_sq
  have hc : (3-g)*(1+2*a) = 2 := by
    unfold a
    linear_combination -g_sq/2
  calc
    5*c / (1+a)^2 = 2*(3-g)*c := by
      apply (div_eq_iff (by positivity : (1+a)^2 ≠ 0)).mpr
      unfold a
      linear_combination (g+7)*c/8*g_sq
    _ = (1 - Real.sqrt ((3*g-5)/2))/2 := by
      rw [hs]
      unfold c r
      linear_combination (3-g)/4 * (Real.sq_sqrt ha.le + h_sq) + hc/4
    _ = epsilon := rfl

/-- Normalize the direction (-1,0,r) after evaluating its homogeneous overlap. -/
lemma real_attained : ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ realF u u = epsilon := by
  let x : Fin 3 → ℝ := ![-1, 0, r]
  have hx : x ⬝ᵥ x = 1+r^2 := by
    simp [dotProduct, x, Fin.sum_univ_succ]
    ring
  have H : (1+a)^2 * realF x x = 5*c*(1+r^2)^2 := by
    rw [A2_expansion]
    have h0 := A4_touch
    unfold N D at h0
    simp [x]
    linear_combination 5*h0
  obtain ⟨_, u, hu, scale⟩ := normalize_real x
  have hs : realF x x = (1+r^2)^2 * realF u u := by
    unfold realF
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [scale, scale, hx]
    ring
  have ha : 0 < 1+a := by linarith [a_bounds.1]
  refine ⟨u, hu, ?_⟩
  rw [← epsilon_closed]
  apply (eq_div_iff (by positivity : (1+a)^2 ≠ 0)).mpr
  apply mul_left_cancel₀ (by positivity : (1+r^2)^2 ≠ 0)
  rw [hs] at H
  linear_combination H

lemma attained : ∃ u : Fin 3 → ℂ, star u ⬝ᵥ u = 1 ∧ F u u = epsilon := by
  obtain ⟨x, hx, he⟩ := real_attained
  let u := fun i => (x i : ℂ)
  have castDot (y : Fin 3 → ℝ) :
      star (fun i => (y i : ℂ)) ⬝ᵥ u = ↑(y ⬝ᵥ x) := by
    simp [u, dotProduct]
  refine ⟨u, ?_, ?_⟩
  · exact (castDot x).trans (by rw [hx, Complex.ofReal_one])
  · rw [← he]
    unfold F realF
    apply Finset.sum_congr rfl
    intro j _
    unfold p
    rw [tensor_dot, Complex.normSq_mul, castDot, castDot,
      Complex.normSq_ofReal, Complex.normSq_ofReal]
    ring

/- A5. Witnesses, finite convex mixtures and white noise. -/
open scoped ComplexOrder

abbrev Operator := Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ

def witness (t : ℝ) : Operator := P - (t : ℂ) • 1

lemma witness_pure (t : ℝ) (u w : Fin 3 → ℂ)
    (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1) :
    trace (witness t * vecMulVec (tensor u w) (star (tensor u w))) =
      ((F u w - t : ℝ) : ℂ) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  unfold witness
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, expectation,
    dotProduct_smul, tensor_dot, hu, hw, smul_eq_mul, Complex.ofReal_sub]
  ring

/-- Arbitrary finite convex combinations of normalized pure product projectors. -/
def IsSeparable (ρ : Operator) : Prop :=
  ∃ (n : ℕ) (s : Fin n → ℝ) (u w : Fin n → Fin 3 → ℂ),
    (∀ i, 0 ≤ s i) ∧ (∑ i, s i) = 1 ∧
    (∀ i, star (u i) ⬝ᵥ u i = 1) ∧ (∀ i, star (w i) ⬝ᵥ w i = 1) ∧
    ρ = ∑ i, (s i : ℂ) • vecMulVec (tensor (u i) (w i)) (star (tensor (u i) (w i)))

/-- Exactly the shifts up to the attained minimum are nonnegative on separable states. -/
lemma witness_iff (t : ℝ) :
    (∀ ρ : Operator, IsSeparable ρ → 0 ≤ trace (witness t * ρ)) ↔ t ≤ epsilon := by
  constructor
  · intro H
    obtain ⟨u, hu, he⟩ := attained
    have hs : IsSeparable (vecMulVec (tensor u u) (star (tensor u u))) := by
      refine ⟨1, fun _ => 1, fun _ => u, fun _ => u, ?_, ?_, fun _ => hu, fun _ => hu, ?_⟩
      all_goals simp
    have ht := H _ hs
    rw [witness_pure t u u hu hu, he] at ht
    exact sub_nonneg.mp ((RCLike.ofReal_nonneg (K := ℂ) (x := epsilon - t)).mp ht)
  · rintro ht _ ⟨n, s, u, w, hs, _, hu, hw, rfl⟩
    rw [Matrix.mul_sum, trace_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, witness_pure t _ _ (hu i) (hw i),
      ← Complex.ofReal_mul]
    have hi := hs i
    have hl := complex_lower (u i) (w i) (hu i) (hw i)
    rw [epsilon_closed] at hl
    have hd : 0 ≤ F (u i) (w i) - t := by linarith
    exact (RCLike.ofReal_nonneg (K := ℂ) (x := s i * (F (u i) (w i) - t))).mpr
      (by positivity)

lemma P_trace : trace P = 5 := by
  unfold P
  rw [trace_sum]
  have ht (j : Fin 5) : trace (vecMulVec (p j) (star (p j))) = 1 := by
    rw [trace_vecMulVec, dotProduct_comm, p_orthonormal]
    simp
  norm_num [ht]

lemma complement_pos : (1 - P).PosSemidef := by
  have H := posSemidef_conjTranspose_mul_self (1 - P)
  simpa [conjTranspose_sub, P_hermitian, Matrix.sub_mul, Matrix.mul_sub, P_idem] using H

/-- z is the white-noise weight. -/
def noise (z : ℝ) : Operator :=
  (((1-z)/4 : ℝ) : ℂ) • (1-P) + ((z/9 : ℝ) : ℂ) • 1

lemma noise_density (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (noise z).PosSemidef ∧ trace (noise z) = 1 := by
  constructor
  · have hq : 0 ≤ (((1-z)/4 : ℝ) : ℂ) :=
      (RCLike.ofReal_nonneg (K := ℂ) (x := (1-z)/4)).mpr (by linarith)
    have hi : 0 ≤ ((z/9 : ℝ) : ℂ) :=
      (RCLike.ofReal_nonneg (K := ℂ) (x := z/9)).mpr (by positivity)
    exact (complement_pos.smul hq).add (PosSemidef.one.smul hi)
  · norm_num [noise, trace_add, trace_smul, trace_sub, trace_one, Fintype.card_prod,
      P_trace, smul_eq_mul]

/-- Swapping the first or the second pair of local indices leaves P fixed. -/
lemma P_partial (i j k l : Fin 3) :
    P (k,j) (i,l) = P (i,j) (k,l) ∧ P (i,l) (k,j) = P (i,j) (k,l) := by
  unfold P
  constructor <;> rw [Matrix.sum_apply, Matrix.sum_apply] <;> apply Finset.sum_congr rfl
  all_goals
    intro s _
    simp [vecMulVec_apply, p, tensor]
    ring

lemma noise_partial (z : ℝ) :
    (Matrix.of fun x y : Fin 3 × Fin 3 => noise z (y.1,x.2) (x.1,y.2)) = noise z ∧
    (Matrix.of fun x y : Fin 3 × Fin 3 => noise z (x.1,y.2) (y.1,x.2)) = noise z := by
  constructor
  · apply Matrix.ext
    rintro ⟨i,j⟩ ⟨k,l⟩
    simp [noise, (P_partial i j k l).1, Matrix.one_apply, eq_comm]
  · apply Matrix.ext
    rintro ⟨i,j⟩ ⟨k,l⟩
    simp [noise, (P_partial i j k l).2, Matrix.one_apply, eq_comm]

lemma noise_trace (t z : ℝ) :
    trace (witness t * noise z) = ((5*z/9 - t : ℝ) : ℂ) := by
  unfold noise
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  unfold witness
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, P_idem,
    Matrix.smul_mul, Matrix.one_mul]
  norm_num [trace_add, trace_sub, trace_smul, trace_one, P_trace, smul_eq_mul]
  ring

lemma epsilon_pos : 0 < epsilon := by
  rw [← epsilon_closed]
  have ha : 0 < 1+a := by linarith [a_bounds.1]
  have hr := root_data.1
  unfold c
  positivity

lemma noise_detection (z : ℝ) :
    trace (witness epsilon * noise z) < 0 ↔ z < 9*epsilon/5 := by
  rw [noise_trace]
  refine (RCLike.ofReal_lt_zero (K := ℂ) (x := 5*z/9 - epsilon)).trans ?_
  constructor <;> intro h0 <;> linarith

end Pyramid
end
