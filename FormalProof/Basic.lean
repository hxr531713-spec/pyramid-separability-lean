module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-- Squared Euclidean norm of a pair of real numbers (DEMO-00). -/
noncomputable def energy (x y : ℝ) : ℝ := x ^ 2 + y ^ 2

noncomputable section
namespace Pyramid
open Matrix

def g : ℝ := Real.sqrt 5

def a : ℝ := (1 + g) / 4

def h : ℝ := Real.sqrt a

def d : ℝ := (g - 1) / 4

def b : ℝ := Real.sqrt (10 + 2 * g) / 4

/-- Equivalent to √(10 - 2√5) / 4 by e_radical. -/
def e : ℝ := 2 * d * b

def C : Fin 5 → ℝ := ![1, d, -a, -a, d]

def S : Fin 5 → ℝ := ![0, b, e, -e, -b]

lemma g_sq : g ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma a_bounds : 3/4 < a ∧ a < 1 := by
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  unfold a
  constructor <;> nlinarith [g_sq]

lemma a_sq : a ^ 2 = a / 2 + 1 / 4 := by
  unfold a
  linear_combination g_sq / 16

lemma h_sq : h ^ 2 = a := Real.sq_sqrt (by linarith [a_bounds.1])

lemma pentagon :
    d = a - 1/2 ∧ d^2 = (1-a)/2 ∧ b^2 = (1+a)/2 ∧
    e^2 = 1-a^2 ∧ a*d = 1/4 ∧ b*e = a-1/4 ∧ 2*a*e = b := by
  have hd : d = a - 1/2 := by unfold d a; ring
  have hd2 : d^2 = (1-a)/2 := by rw [hd]; linear_combination a_sq
  have hb : b^2 = (1+a)/2 := by
    have hg : 0 ≤ g := Real.sqrt_nonneg _
    unfold b a
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have had : a*d = 1/4 := by rw [hd]; linear_combination a_sq
  refine ⟨hd, hd2, hb, ?_, had, ?_, ?_⟩
  · unfold e
    rw [mul_pow, mul_pow, hd2, hb]
    ring
  · unfold e
    linear_combination 2*d*hb + had + hd
  · unfold e
    linear_combination 4*b*had

lemma e_radical : e = Real.sqrt (10 - 2*g) / 4 := by
  obtain ⟨hd, _, _, he, _⟩ := pentagon
  have hd0 : 0 < d := by linarith [a_bounds.1]
  have h0 : 0 ≤ 10 - 2*g := by linarith [show (1+g)/4 < 1 from a_bounds.2]
  apply (sq_eq_sq₀ (by unfold e b; positivity) (by positivity)).mp
  rw [he, div_pow, Real.sq_sqrt h0, a_sq]
  unfold a
  ring

/-- One generator of the cyclic symmetry, including the wrap from 4 to 0. -/
lemma rotation (j : Fin 5) :
    C (j+1) = d*C j - b*S j ∧ S (j+1) = b*C j + d*S j := by
  obtain ⟨hd, hd2, hb, he, had, hbe, hae⟩ := pentagon
  have hdb : 2*d*b = e := rfl
  have hde : d*e = b/2 - e/2 := by linear_combination e*hd + hae/2
  have hab : a*b = e/2 + b/2 := by linear_combination hdb/2 - b*hd
  fin_cases j <;> constructor <;> norm_num [C, S] <;> linarith

set_option maxHeartbeats 800000 in
lemma plane_gram (j k : Fin 5) : C j * C k + S j * S k = C (j-k) := by
  obtain ⟨hd, hd2, hb, he, had, hbe, _⟩ := pentagon
  fin_cases j <;> fin_cases k <;> norm_num [C, S] <;> linarith only [hd, hd2, hb, he, had, hbe, a_sq]

lemma double_angle (j : Fin 5) :
    C (2*j) = C j ^ 2 - S j ^ 2 ∧ S (2*j) = 2*C j*S j ∧
    C (2*(2*j)) = C j ∧ S (2*(2*j)) = -S j := by
  obtain ⟨hd, hd2, hb, he, _, _, hae⟩ := pentagon
  have hdb : 2*d*b = e := rfl
  fin_cases j <;> norm_num [C, S] <;> (repeat' apply And.intro) <;> linarith [a_sq]

/-- Real coordinates, embedded componentwise in ℂ for the tensor product. -/
def v (j : Fin 5) (i : Fin 3) : ℝ := ![C j, S j, h] i / Real.sqrt (1+a)

lemma gram (j k : Fin 5) : v j ⬝ᵥ v k = (C (j-k) + a) / (1+a) := by
  have h0 : 0 < 1+a := by linarith [a_bounds.1]
  simp [dotProduct, Fin.sum_univ_succ, v, div_mul_div_comm, Real.mul_self_sqrt h0.le]
  rw [← plane_gram, ← h_sq]
  ring

lemma v_geometry (j k : Fin 5) :
    v j ⬝ᵥ v j = 1 ∧ (j-k = 2 ∨ j-k = 3 → v j ⬝ᵥ v k = 0) := by
  rw [gram, gram, sub_self]
  constructor
  · change (1+a)/(1+a) = 1
    exact div_self (by linarith [a_bounds.1])
  · rintro (he | he) <;> rw [he] <;> change (-a+a)/(1+a) = 0 <;> simp

/-- Coordinates in the canonical product basis of ℂ³ ⊗ ℂ³. -/
def tensor (u w : Fin 3 → ℂ) (i : Fin 3 × Fin 3) : ℂ := u i.1 * w i.2

lemma tensor_dot (u w x y : Fin 3 → ℂ) :
    star (tensor u w) ⬝ᵥ tensor x y = (star u ⬝ᵥ x) * (star w ⬝ᵥ y) := by
  simp only [dotProduct, Fintype.sum_prod_type, tensor, Pi.star_apply, star_mul,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

def p (j : Fin 5) := tensor (fun i => v j i) (fun i => v (2*j) i)

lemma p_orthonormal (j k : Fin 5) :
    star (p j) ⬝ᵥ p k = if j = k then 1 else 0 := by
  have castDot (s t : Fin 5) :
      star (fun i => (v s i : ℂ)) ⬝ᵥ (fun i => (v t i : ℂ)) = ↑(v s ⬝ᵥ v t) := by
    simp [dotProduct, Complex.star_def]
  unfold p
  rw [tensor_dot, castDot, castDot]
  split
  · subst k
    rw [(v_geometry j j).1, (v_geometry (2*j) (2*j)).1]
    simp
  · rename_i hne
    have cases5 : ∀ s t : Fin 5, s ≠ t →
        (s-t = 2 ∨ s-t = 3) ∨ (2*s-2*t = 2 ∨ 2*s-2*t = 3) := by decide
    rcases cases5 j k hne with h₁ | h₂
    · rw [(v_geometry j k).2 h₁]; simp
    · rw [(v_geometry (2*j) (2*k)).2 h₂]; simp

def P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ∑ j : Fin 5, vecMulVec (p j) (star (p j))

lemma P_hermitian : Pᴴ = P := by
  simp [P, conjTranspose_sum, conjTranspose_vecMulVec]

lemma P_idem : P * P = P := by
  unfold P
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_sum]
  rw [Finset.sum_eq_single j]
  · simp [vecMulVec_mul_vecMulVec, p_orthonormal]
  · intro k _ hkj
    simp [vecMulVec_mul_vecMulVec, p_orthonormal, Ne.symm hkj]
  · simp

#print axioms p_orthonormal
#print axioms P_hermitian
#print axioms P_idem

end Pyramid
end
