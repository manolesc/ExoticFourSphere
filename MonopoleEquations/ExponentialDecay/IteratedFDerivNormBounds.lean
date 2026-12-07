import MonopoleEquations.ExponentialDecay.IteratedDerivAlongReal
open scoped ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace HalfCylinderDecayBounds
open PlanarFieldEquations

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem iteratedFDerivNorm_bilinear_le (B : E →L[ℝ] F →L[ℝ] G) (S : Set ℂ) (hS : IsOpen S)
    (f : ℂ → E) (g : ℂ → F) (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S) (α β : ℝ) (Cf Cg : ℕ → ℝ)
    (hCf : ∀ j, ∀ w ∈ S, iteratedFDerivNorm j f w ≤ Cf j * Real.exp (α * w.re))
    (hCg : ∀ j, ∀ w ∈ S, iteratedFDerivNorm j g w ≤ Cg j * Real.exp (β * w.re)) (j : ℕ) :
    ∀ w ∈ S, iteratedFDerivNorm j (fun x => B (f x) (g x)) w ≤
      (‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Cf i * Cg (j - i)) *
        Real.exp ((α + β) * w.re) := by
  intro w hw
  have hB := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hS.uniqueDiffOn hw (n := j)
    (WithTop.coe_le_coe.2 le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hS hw] at hB
  refine hB.trans ?_
  rw [mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  have h1 := hCf i w hw
  have h2 := hCg (j - i) w hw
  have h0 : (0:ℝ) ≤ j.choose i := Nat.cast_nonneg _
  calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f w‖ * ‖iteratedFDeriv ℝ (j - i) g w‖
      ≤ (j.choose i : ℝ) * (Cf i * Real.exp (α * w.re)) * (Cg (j - i) * Real.exp (β * w.re)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 h0) h2 (norm_nonneg _)
          (mul_nonneg h0 ((norm_nonneg _).trans h1))
    _ = _ := by rw [add_mul, Real.exp_add]; ring

theorem iteratedFDerivNorm_clm_comp_le (L : E →L[ℝ] F) (S : Set ℂ) (hS : IsOpen S) (f : ℂ → E) (hf : ContDiffOn ℝ ∞ f S)
    (α : ℝ) (C : ℕ → ℝ) (hC : ∀ j, ∀ w ∈ S, iteratedFDerivNorm j f w ≤ C j * Real.exp (α * w.re)) :
    ∀ j, ∀ w ∈ S, iteratedFDerivNorm j (fun x => L (f x)) w ≤ (‖L‖ * C j) * Real.exp (α * w.re) := by
  intro j w hw
  have h := L.norm_iteratedFDeriv_comp_left (hf.contDiffAt (hS.mem_nhds hw)) (n := j)
    (WithTop.coe_le_coe.2 le_top)
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC j w hw) (norm_nonneg _)

theorem iteratedFDerivNorm_sub_le (S : Set ℂ) (hS : IsOpen S) (f g : ℂ → E) (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) (j : ℕ) (w : ℂ) (hw : w ∈ S) :
    iteratedFDerivNorm j (fun x => f x - g x) w ≤ iteratedFDerivNorm j f w + iteratedFDerivNorm j g w := by
  have e : (fun x => f x - g x) = f - g := rfl
  simp only [iteratedFDerivNorm]
  rw [e, iteratedFDeriv_sub_apply ((hf.contDiffAt (hS.mem_nhds hw)).of_le (WithTop.coe_le_coe.2 le_top))
    ((hg.contDiffAt (hS.mem_nhds hw)).of_le (WithTop.coe_le_coe.2 le_top))]
  exact norm_sub_le _ _

theorem iteratedFDerivNorm_exp_mul_re_le (c : ℝ) (j : ℕ) (w : ℂ) :
    iteratedFDerivNorm j (fun z : ℂ => Real.exp (c * z.re)) w ≤ |c| ^ j * Real.exp (c * w.re) := by
  have h : (fun z : ℂ => Real.exp (c * z.re)) = (fun s : ℝ => Real.exp (c * s)) ∘ Complex.reCLM := rfl
  simp only [iteratedFDerivNorm]
  rw [h, ContinuousLinearMap.iteratedFDeriv_comp_right _ (by fun_prop) _ (WithTop.coe_le_coe.2 le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul]
  simp [Complex.reCLM_norm, abs_pow]

end HalfCylinderDecayBounds
end MonopoleEquations
