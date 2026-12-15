module

public import FormalProof.Decomposition

@[expose] public section
noncomputable section
namespace Pyramid
open Matrix

/-- Reindex a finite product ensemble into the original Fin n definition. -/
lemma separable_ensemble {ι : Type} [Fintype ι] (s : ι → ℝ) (u w : ι → Fin 3 → ℂ)
    (hs : ∀ i, 0 ≤ s i) (ht : (∑ i, s i) = 1)
    (hu : ∀ i, star (u i) ⬝ᵥ u i = 1) (hw : ∀ i, star (w i) ⬝ᵥ w i = 1) :
    IsSeparable (∑ i, (s i : ℂ) •
      vecMulVec (tensor (u i) (w i)) (star (tensor (u i) (w i)))) := by
  let E := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => s (E i), fun i => u (E i), fun i => w (E i),
    fun i => hs _, ?_, fun i => hu _, fun i => hw _, ?_⟩
  · exact (Fintype.sum_equiv E _ s (fun _ => rfl)).trans ht
  · symm
    apply Fintype.sum_equiv E
    intro i
    rfl

/-- Pure white noise, using the nine computational basis products. -/
theorem noise_one_separable : IsSeparable (noise 1) := by
  let e₀ := fun i j : Fin 3 => if i = j then (1 : ℂ) else 0
  have unit (i : Fin 3) : star (e₀ i) ⬝ᵥ e₀ i = 1 := by
    simp [dotProduct, e₀]
  let t := fun i : Fin 3 × Fin 3 => tensor (e₀ i.1) (e₀ i.2)
  have coord (i j : Fin 3 × Fin 3) : t i j = if i = j then 1 else 0 := by
    rcases i with ⟨a₁,b₁⟩
    rcases j with ⟨a₂,b₂⟩
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [t, tensor, e₀, ha, hb]
  have he : noise 1 = ∑ i : Fin 3 × Fin 3,
      ((1/9 : ℝ) : ℂ) • vecMulVec (t i) (star (t i)) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · by_cases hij : i = j <;>
        simp [noise, vecMulVec_apply, coord, hij]
    · intro k _ hki
      simp [vecMulVec_apply, coord, hki]
    · simp
  rw [he]
  exact separable_ensemble (fun _ : Fin 3 × Fin 3 => 1/9)
    (fun i => e₀ i.1) (fun i => e₀ i.2) (fun _ => by norm_num)
    (by norm_num [Fintype.card_prod]) (fun i => unit _) (fun i => unit _)

/-- Flatten any finite convex combination, allowing a different length for each ensemble. -/
lemma separable_convex {ι : Type} [Fintype ι] (q : ι → ℝ) (A : ι → Operator)
    (hq : ∀ i, 0 ≤ q i) (hq' : (∑ i, q i) = 1) (hA : ∀ i, IsSeparable (A i)) :
    IsSeparable (∑ i, (q i : ℂ) • A i) := by
  unfold IsSeparable at hA
  choose n s u w hs ht hu hw he using hA
  let t := fun x : Σ i, Fin (n i) => q x.1 * s x.1 x.2
  let v₁ := fun x : Σ i, Fin (n i) => u x.1 x.2
  let v₂ := fun x : Σ i, Fin (n i) => w x.1 x.2
  have total : (∑ x, t x) = 1 := by
    rw [Fintype.sum_sigma]
    simpa only [t, ← Finset.mul_sum, ht, mul_one] using hq'
  have hh := separable_ensemble t v₁ v₂ (fun x => mul_nonneg (hq _) (hs _ _))
    total (fun x => hu _ _) (fun x => hw _ _)
  rw [Fintype.sum_sigma] at hh
  simpa only [he, Finset.smul_sum, smul_smul, Complex.ofReal_mul, t, v₁, v₂] using hh

/-- A8. The endpoint z = 1 was constructed independently above. -/
theorem noise_separable_above (z : ℝ) (hz : p₀ ≤ z) (hz' : z ≤ 1) :
    IsSeparable (noise z) := by
  rcases lt_or_eq_of_le hz' with hz1 | rfl
  · have hd : 0 < 1-p₀ := by linarith [threshold_root.2.2.2.2]
    let α := (1-z)/(1-p₀)
    let β := (z-p₀)/(1-p₀)
    have ha : 0 ≤ α := div_nonneg (by linarith) hd.le
    have hb : 0 ≤ β := div_nonneg (by linarith) hd.le
    have ht : α+β = 1 := by unfold α β; field_simp; ring
    have hp : α*p₀+β = z := by unfold α β; field_simp; ring
    have he : noise z = (α : ℂ) • noise p₀ + (β : ℂ) • noise 1 := by
      rw [← hp, show β = 1-α by linarith only [ht]]
      apply Matrix.ext
      intro i j
      simp only [noise, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    have hs := separable_convex ![α,β] ![noise p₀,noise 1]
      (by intro i; fin_cases i; exact ha; exact hb)
      (by rw [Fin.sum_univ_two]; exact ht)
      (by intro i; fin_cases i; exact noise_separable_boundary; exact noise_one_separable)
    rw [Fin.sum_univ_two] at hs
    rw [he]
    exact hs
  · exact noise_one_separable

end Pyramid
end
