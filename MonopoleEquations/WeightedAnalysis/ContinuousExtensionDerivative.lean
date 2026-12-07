import MonopoleEquations.WeightedAnalysis.TimeLinearizationErrorScaledJetNorm
open scoped Topology ContDiff RealInnerProductSpace
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace SmoothFamilyMultiplicationOperator
open WeightedPuncturedPlane

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {σ : W →L[ℝ] W} {σ' : W' →L[ℝ] W'}

theorem hasDerivAt_continuousExtension_of_representsMultiplication (hG : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) (hT : ScaledDerivBoundedCalculus) (hO : StandardScaleOperatorBounds) (hE : ContinuousExtensionProperties)
    {s : InnerProductScale (rapidEquivariantSubmodule σ)} {s' : InnerProductScale (rapidEquivariantSubmodule σ')} (hs : IsStandardScale s) (hs' : IsStandardScale s') {d : ℕ}
    {P P' : ℝ → rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ'} {B : ℝ → ℂ → W →L[ℝ] W'} (hB : IsScaledDerivBoundedFamily d B)
    (hR : ∀ t, RepresentsMultiplication (P t) (B t)) (hR' : ∀ t, RepresentsMultiplication (P' t) (paramDeriv B t)) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun r => s.continuousExtension s' (k + d) k (P r)) (s.continuousExtension s' (k + d) k (P' t)) t := by
  have hr : ∀ z, 0 < slowWeight z := fun z => lt_of_lt_of_le one_pos (hG.2.2.1 z).2.2.1
  have hl : ∀ z, 0 < lengthScale z := fun z => (hG.2.2.1 z).1
  have h12 := (hT (W →L[ℝ] W') (W →L[ℝ] W') (W →L[ℝ] W')).2.2.2.2.2.2.2.2.2.2.2.1
  have hbd := (hO W σ s hs W' σ' s' hs').2.2.2.2.1
  have hbP : ∀ r, s.IsBoundedLinear s' (k + d) k (P r) := fun r => hbd (P r) (B r) d (hR r) ((h12 _ _ hB).1 r) k
  have hbP' : s.IsBoundedLinear s' (k + d) k (P' t) :=
    hbd (P' t) (paramDeriv B t) d (hR' t) ((h12 _ _ (isScaledDerivBoundedFamily_paramDeriv hB)).1 t) k
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlin, -⟩ := hE (rapidEquivariantSubmodule σ) s (rapidEquivariantSubmodule σ') s' (k + d) k
  obtain ⟨C, hC0, hC⟩ := exists_inner_apply_le_of_scaledJetNormSq_le hG hJ hT hs hs' k d
  obtain ⟨D, hD0, hD⟩ := exists_scaledJetNormSq_timeLinearizationError_le (fun z => (hr z).le) hl hB k t
  have hQ0 : 0 ≤ √(C * D) := Real.sqrt_nonneg _
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have hε : 0 < min 1 (c / (√(C * D) + 1)) := lt_min one_pos (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with h hh
  rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_min_iff] at hh
  have hh1 : |h| ≤ 1 := hh.1.le
  have hhc : √(C * D) * |h| ≤ c := by
    have := hh.2
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [abs_nonneg h]
  set R := P (t + h) + (-1 : ℝ) • P t + (-h) • P' t with hRdef
  obtain ⟨hb1, he1⟩ := hlin (P (t + h)) (P t) (-1) (hbP _) (hbP t)
  obtain ⟨-, he2⟩ := hlin (P (t + h) + (-1 : ℝ) • P t) (P' t) (-h) hb1 hbP'
  have hext : s.continuousExtension s' (k + d) k (P (t + h)) - s.continuousExtension s' (k + d) k (P t) -
      h • s.continuousExtension s' (k + d) k (P' t) = s.continuousExtension s' (k + d) k R := by
    rw [hRdef, he2, he1]; module
  have hRep : RepresentsMultiplication R (timeLinearizationError (fun q : ℝ × ℂ => B q.1 q.2) t h) := by
    intro u z hz
    simp only [hRdef, LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
      Submodule.coe_smul, Pi.add_apply, Pi.smul_apply]
    rw [hR (t + h) u z hz, hR t u z hz, hR' t u z hz]
    simp only [timeLinearizationError, paramDeriv, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
    module
  have hip := hC R _ (D * h ^ 4) (by positivity) (contDiffOn_timeLinearizationError isOpen_puncturedPlane hB.contDiffOn t h) hRep
    (fun z hz => by have := hD h hh1 z hz; linarith)
  have hn := norm_continuousExtension_le_sqrt hE (by positivity : 0 ≤ C * (D * h ^ 4)) hip
  rw [show C * (D * h ^ 4) = (C * D) * (h ^ 2) ^ 2 by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (sq_nonneg h)] at hn
  show ‖s.continuousExtension s' (k + d) k (P (t + h)) - s.continuousExtension s' (k + d) k (P t) -
      h • s.continuousExtension s' (k + d) k (P' t)‖ ≤ c * ‖h‖
  rw [hext, Real.norm_eq_abs]
  calc _ ≤ √(C * D) * h ^ 2 := hn
    _ = (√(C * D) * |h|) * |h| := by rw [mul_assoc, ← sq, sq_abs]
    _ ≤ c * |h| := mul_le_mul_of_nonneg_right hhc (abs_nonneg h)

end SmoothFamilyMultiplicationOperator
end MonopoleEquations
