module

public import FormalProof.Boundary

@[expose] public section
noncomputable section
namespace Pyramid
open Matrix

/-- Entries of the six local symmetric matrices R, Z, U, V, X, Y. -/
def band (i k : Fin 3) : Fin 6 → ℝ :=
  ![![![1,0,1,0,0,0], ![0,0,0,1,0,0], ![0,0,0,0,1,0]],
    ![![0,0,0,1,0,0], ![1,0,-1,0,0,0], ![0,0,0,0,0,1]],
    ![![0,0,0,0,1,0], ![0,0,0,0,0,1], ![0,1,0,0,0,0]]] i k

/-- Six real coefficients, in the product basis with row (i,j) and column (k,l). -/
def pattern (W A B M N' T : ℝ) (i j k l : Fin 3) : ℝ :=
  let u := band i k
  let v' := band j l
  W*(u 0*v' 0)/4 + A*(u 4*v' 2-u 5*v' 3)/4 + B*(u 2*v' 4+u 3*v' 5)/4 +
    M*(u 1*v' 0)/2 + N'*(u 0*v' 1)/2 + T*(u 1*v' 1)

set_option maxHeartbeats 500000 in
lemma band_mode (x : ℝ) (i k : Fin 3) (s : Fin 5) :
    ![C s, S s, x] i * ![C s, S s, x] k =
    (band i k 0 / 2 + x^2 * band i k 1) +
      x * band i k 4 * C s + x * band i k 5 * S s +
      (band i k 2 / 2) * C (2*s) + (band i k 3 / 2) * S (2*s) := by
  have hu := plane_gram s s
  rw [sub_self] at hu
  change C s * C s + S s * S s = 1 at hu
  rw [(double_angle s).1, (double_angle s).2.1]
  fin_cases i <;> fin_cases k <;> norm_num [band] <;> linarith only [hu]

lemma raw_orbit (x y : ℝ) (i j k l : Fin 3) :
    (∑ s : Fin 5, (![C s, S s, x] i * ![C s, S s, x] k) *
      (![C (2*s), S (2*s), y] j * ![C (2*s), S (2*s), y] l)) =
      5 * pattern 1 x y (x^2) (y^2) (x^2*y^2) i j k l := by
  have sec (s : Fin 5) :
      ![C (2*s), S (2*s), y] j * ![C (2*s), S (2*s), y] l =
      (band j l 0/2+y^2*band j l 1) + (band j l 2/2)*C s +
        (-(band j l 3/2))*S s + y*band j l 4*C (2*s) + y*band j l 5*S (2*s) := by
    rw [band_mode, (double_angle s).2.2.1, (double_angle s).2.2.2]
    ring
  simp_rw [sec, band_mode]
  rw [orbit_sum]
  unfold pattern
  ring

def ray (x : ℝ) (s : Fin 5) (i : Fin 3) : ℂ :=
  ((![C s, S s, x] i / Real.sqrt (1+x^2) : ℝ) : ℂ)

lemma ray_unit (x : ℝ) (s : Fin 5) : star (ray x s) ⬝ᵥ ray x s = 1 := by
  have hu := plane_gram s s
  rw [sub_self] at hu
  change C s * C s + S s * S s = 1 at hu
  have hx : 0 < 1+x^2 := by positivity
  simp only [dotProduct, ray, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_one, Complex.ofReal_inj]
  simp [Fin.sum_univ_succ, div_mul_div_comm, Real.mul_self_sqrt hx.le]
  field_simp
  linarith only [hu]

def orbit (x y : ℝ) : Operator :=
  ∑ s : Fin 5, vecMulVec (tensor (ray x s) (ray y (2*s)))
    (star (tensor (ray x s) (ray y (2*s))))

lemma orbit_entry (x y : ℝ) (i j k l : Fin 3) :
    orbit x y (i,j) (k,l) =
      ((5 * pattern 1 x y (x^2) (y^2) (x^2*y^2) i j k l / D x y : ℝ) : ℂ) := by
  rw [← raw_orbit, div_eq_mul_inv, Finset.sum_mul]
  unfold orbit
  rw [Matrix.sum_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [vecMulVec_apply, Pi.star_apply, tensor, ray,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj]
  have hx : 0 < 1+x^2 := by positivity
  have hy : 0 < 1+y^2 := by positivity
  have hn : Real.sqrt (1+x^2) * Real.sqrt (1+y^2) *
      (Real.sqrt (1+x^2) * Real.sqrt (1+y^2)) = D x y := by
    unfold D
    linear_combination (Real.sqrt (1+y^2))^2 * Real.sq_sqrt hx.le +
      (1+x^2) * Real.sq_sqrt hy.le
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, hn, ← div_eq_mul_inv]
  ring

lemma projector_entry (i j k l : Fin 3) :
    P (i,j) (k,l) =
      (pattern (2*(3-g)) (2*(3-g)*h) (2*(3-g)*h) (g-1) (g-1) 1 i j k l : ℂ) := by
  have hp : P = orbit h h := by
    unfold orbit ray
    rw [h_sq]
    rfl
  have hd : 2*(3-g)*D h h = 5 := by
    unfold D
    rw [h_sq]
    unfold a
    linear_combination -(7+g)/8*g_sq
  have scale (z : ℝ) : 5*z / D h h = 2*(3-g)*z := by
    apply (div_eq_iff (by unfold D; positivity : D h h ≠ 0)).mpr
    linear_combination -z*hd
  have ha : 2*(3-g)*a = g-1 := by unfold a; linear_combination -g_sq/2
  have hb : 2*(3-g)*(a*a) = 1 := by
    rw [← sq, a_sq]
    linear_combination ha/2
  rw [hp, orbit_entry, Complex.ofReal_inj, scale, h_sq]
  unfold pattern
  linear_combination (band i k 1 * band j l 0 + band i k 0 * band j l 1)/2 * ha +
    (band i k 1 * band j l 1) * hb

lemma noise_entry (z : ℝ) (i j k l : Fin 3) :
    let q := (1-z)/4
    let u := z/9
    let K := 2*(3-g)*h
    noise z (i,j) (k,l) =
      (pattern (q*(2*(g-1))+4*u) (-q*K) (-q*K) (q*(3-g)+2*u) (q*(3-g)+2*u) u
        i j k l : ℂ) := by
  have localId (s t : Fin 3) :
      band s t 0 + band s t 1 = if s = t then 1 else 0 := by
    fin_cases s <;> fin_cases t <;> norm_num [band]
  have eye : (1 : Operator) (i,j) (k,l) =
      (((band i k 0 + band i k 1)*(band j l 0 + band j l 1) : ℝ) : ℂ) := by
    rw [Matrix.one_apply, localId, localId]
    by_cases h₁ : i = k <;> by_cases h₂ : j = l <;> simp [h₁,h₂]
  dsimp only
  rw [noise, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, smul_eq_mul, eye, projector_entry, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_inj]
  unfold pattern
  ring

end Pyramid
end
