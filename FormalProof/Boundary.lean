module

public import FormalProof.Lemmas

@[expose] public section
noncomputable section
namespace Pyramid
open Matrix

def t₀ : ℝ := (3 + g - Real.sqrt (8 + 8*g)) / 2

def p₀ : ℝ := 9*t₀ / (4 + 9*t₀)

lemma threshold_root :
    0 < t₀ ∧ t₀ < 1/10 ∧ t₀^2 - (3+g)*t₀ + (3-g)/2 = 0 ∧
    0 < p₀ ∧ p₀ < 1 := by
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have h₁ : 20/9 < g := by nlinarith [g_sq]
  have h₂ : g < 7/3 := by nlinarith [g_sq]
  have he := Real.sq_sqrt (by positivity : 0 ≤ 8+8*g)
  have hn := Real.sqrt_nonneg (8+8*g)
  have ht : 0 < t₀ := by
    unfold t₀
    have hh : Real.sqrt (8+8*g) < 3+g := by nlinarith [g_sq]
    linarith
  have hu : t₀ < 1/10 := by
    unfold t₀
    have hh : 14/5+g < Real.sqrt (8+8*g) := by nlinarith [g_sq]
    linarith
  refine ⟨ht, hu, ?_, ?_, ?_⟩
  · unfold t₀
    linear_combination (he - g_sq) / 4
  · unfold p₀
    positivity
  · unfold p₀
    apply (div_lt_iff₀ (by positivity : 0 < 4+9*t₀)).mpr
    linarith

lemma threshold_delta :
    let W := 2*(g-1)+4*t₀
    let M := 3-g+2*t₀
    let K := 2*(3-g)*h
    0 < W ∧ 0 < K ∧ 0 < W*M-K^2 ∧ 0 < 2*K^2-W*M ∧
      (2*K^2-W*M)^2 = W^3*t₀ := by
  intro W M K
  obtain ⟨ht, hu, hf, _⟩ := threshold_root
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hg1 : 20/9 < g := by nlinarith [g_sq]
  have hg2 : 0 < 3-g := by nlinarith [g_sq]
  have hh : 0 < h := Real.sqrt_pos.mpr (by linarith [a_bounds.1])
  have hk : K^2 = 8*(g-2) := by
    unfold K
    rw [mul_pow, h_sq]
    unfold a
    linear_combination (g-5)*g_sq
  have hb : W*M-K^2 = 8*t₀*(1+t₀) := by
    rw [hk]
    unfold W M
    linear_combination -2*g_sq
  have hd : 2*K^2-W*M = 8*(g-2-t₀-t₀^2) := by
    linear_combination hk - hb
  refine ⟨by unfold W; linarith, by unfold K; positivity, by rw [hb]; positivity, ?_, ?_⟩
  · rw [hd]
    nlinarith
  · rw [hd]
    unfold W
    linear_combination (224-96*g)*(1+t₀)*hf + (-8*g*t₀-144*t₀^2-120*t₀+16)*g_sq

/-- The two positive slopes. The local vectors will use their negatives. -/
def heights : ℝ × ℝ :=
  let W := 2*(g-1)+4*t₀
  let M := 3-g+2*t₀
  let K := 2*(3-g)*h
  let B := Real.sqrt (W*M-K^2)
  ((K+B)/W, (K-B)/W)

set_option maxHeartbeats 800000 in
lemma threshold_moments :
    let W := 2*(g-1)+4*t₀
    let M := 3-g+2*t₀
    let K := 2*(3-g)*h
    let x := heights.1
    let y := heights.2
    0 < y ∧ y < x ∧ W*(x+y) = 2*K ∧ W*(x^2+y^2) = 2*M ∧
      W*(x^2*y^2) = t₀ ∧ W*D x y = 4+9*t₀ := by
  intro W M K x y
  have hs : 0 < W ∧ 0 < K ∧ 0 < W*M-K^2 ∧ 0 < 2*K^2-W*M ∧
      (2*K^2-W*M)^2 = W^3*t₀ := threshold_delta
  obtain ⟨hw,hk,hb,hd,he⟩ := hs
  let B := Real.sqrt (W*M-K^2)
  have bp : 0 < B := Real.sqrt_pos.mpr hb
  have bs : B^2 = W*M-K^2 := Real.sq_sqrt hb.le
  have xp : W*x = K+B := mul_div_cancel₀ _ hw.ne'
  have yp : W*y = K-B := mul_div_cancel₀ _ hw.ne'
  have hxy : W^2*(x*y) = 2*K^2-W*M := by
    rw [show W^2*(x*y) = W*x*(W*y) by ring, xp, yp]
    linear_combination -bs
  have hm : W*(x^2+y^2) = 2*M := by
    apply mul_left_cancel₀ hw.ne'
    rw [show W*(W*(x^2+y^2)) = (W*x)^2+(W*y)^2 by ring, xp, yp]
    linear_combination 2*bs
  have ht : W*(x^2*y^2) = t₀ := by
    apply mul_left_cancel₀ (by positivity : W^3 ≠ 0)
    rw [show W^3*(W*(x^2*y^2)) = (W^2*(x*y))^2 by ring, hxy, he]
  have hkb : B < K := by nlinarith only [hk, bp, bs, hd]
  refine ⟨by nlinarith only [hw, yp, hkb], by nlinarith only [hw, xp, yp, bp],
    by linarith only [xp, yp], hm, ht, ?_⟩
  have hz : W+2*M+t₀ = 4+9*t₀ := by unfold W M; ring
  unfold D
  linear_combination hm + ht + hz

end Pyramid
end
