import MonopoleEquations.RadialAndCylinderGauges.DbarIntegrationByParts
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace DbarL2Estimates
open PlanarFieldEquations

lemma le_integral_abs_deriv_of_hasCompactSupport (φ φ' : ℝ → ℝ) (hd : ∀ s, HasDerivAt φ (φ' s) s) (hc : HasCompactSupport φ)
    (hi : Integrable φ') (x : ℝ) : φ x ≤ ∫ s, |φ' s| := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have ht : Tendsto φ atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (-R - 1)] with s hs
    symm; apply image_eq_zero_of_notMem_tsupport
    intro h; have := hR h; rw [mem_closedBall, Real.dist_eq, sub_zero] at this
    have := neg_abs_le s; linarith
  have h1 : ∫ s in Set.Iic x, φ' s = φ x - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto (hd x).continuousAt.continuousWithinAt
      (fun s _ => hd s) hi.integrableOn ht
  calc φ x = ∫ s in Set.Iic x, φ' s := by rw [h1, sub_zero]
    _ ≤ ∫ s in Set.Iic x, |φ' s| :=
      integral_mono hi.integrableOn hi.abs.integrableOn (fun s => le_abs_self _)
    _ ≤ ∫ s, |φ' s| := setIntegral_le_integral hi.abs (Eventually.of_forall fun s => abs_nonneg _)

lemma integral_sq_le_mul_integral_of_le_slice_integrals (G a b : ℝ × ℝ → ℝ) (hG0 : ∀ p, 0 ≤ G p) (ha : Integrable a) (hb : Integrable b)
    (hG2 : Integrable fun p => G p ^ 2)
    (h1 : ∀ t h, G (t, h) ≤ ∫ s, a (s, h)) (h2 : ∀ t h, G (t, h) ≤ ∫ s, b (t, s)) :
    ∫ p, G p ^ 2 ≤ (∫ p, a p) * ∫ p, b p := by
  rw [Measure.volume_eq_prod] at ha hb hG2 ⊢
  have hA := ha.integral_prod_right
  have hB := hb.integral_prod_left
  rw [integral_prod _ hG2, integral_prod_symm _ ha, integral_prod _ hb]
  have inner : ∀ t, ∫ h, G (t, h) ^ 2 ≤ (∫ h, ∫ s, a (s, h)) * ∫ s, b (t, s) := by
    intro t
    rw [← integral_mul_const]
    refine integral_mono_of_nonneg (Eventually.of_forall fun h => sq_nonneg _)
      (hA.mul_const _) (Eventually.of_forall fun h => ?_)
    show G (t, h) ^ 2 ≤ (∫ s, a (s, h)) * ∫ s, b (t, s)
    rw [sq]
    exact mul_le_mul (h1 t h) (h2 t h) (hG0 _) ((hG0 _).trans (h1 t h))
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun t => integral_nonneg fun h => sq_nonneg _)
    (hB.const_mul _) (Eventually.of_forall inner)

lemma hasCompactSupport_comp_of_abs_le_norm (g : ℂ → ℝ) (hg : HasCompactSupport g) (p : ℝ → ℂ) (hp : ∀ s, |s| ≤ ‖p s‖) :
    HasCompactSupport fun s => g (p s) := by
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun s hs => ?_
  apply image_eq_zero_of_notMem_tsupport
  intro h; have := hR h
  rw [mem_closedBall, dist_zero_right] at this
  rw [mem_closedBall, Real.dist_eq, sub_zero] at hs
  linarith [hp s]

lemma hasDerivAt_mk_left (h s : ℝ) : HasDerivAt (fun s : ℝ => (⟨s, h⟩ : ℂ)) 1 s := by
  have e : (fun s : ℝ => (⟨s, h⟩ : ℂ)) = fun s => Complex.ofRealCLM s + (h * Complex.I) := by
    funext s; apply Complex.ext <;> simp
  rw [e]; simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).add_const (h * Complex.I)

lemma hasDerivAt_mk_right (t s : ℝ) : HasDerivAt (fun s : ℝ => (⟨t, s⟩ : ℂ)) Complex.I s := by
  have e : (fun s : ℝ => (⟨t, s⟩ : ℂ)) = fun s => (t : ℂ) + Complex.ofRealCLM s * Complex.I := by
    funext s; apply Complex.ext <;> simp
  rw [e]; simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).const_add (t : ℂ)

end DbarL2Estimates
end MonopoleEquations
