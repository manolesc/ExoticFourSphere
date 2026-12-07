import MonopoleEquations.WeightedAnalysis.NonlinearSpinorCoefficient
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbation
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

private theorem continuousSMul_real : ContinuousSMul ℝ FieldSpace := IsBoundedSMul.continuousSMul

attribute [local instance] continuousSMul_equationSpace continuousSMul_matterSpace continuousSMul_real

theorem scaledJetNormSq_nonneg {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ) (f : ℂ → A) (z : ℂ) :
    0 ≤ scaledJetNormSq k f z := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem scaledJetNormSq_mono {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (z : ℂ) {k k' : ℕ}
    (h : k ≤ k') : scaledJetNormSq k f z ≤ scaledJetNormSq k' f z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => sq_nonneg _)

theorem weightedNorm_le_higherOrder [Fact ScaleFunctionsProperties] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (x : ℂ) :
    weightedNormIntegrand 0 4 f x ≤ weightedNormIntegrand 8 8 f x := by
  unfold weightedNormIntegrand
  have hr : 1 ≤ slowWeight x := ((Fact.out : ScaleFunctionsProperties).2.2.1 x).2.2.1
  have hell : 0 < lengthScale x ^ 2 := pow_pos ((Fact.out : ScaleFunctionsProperties).2.2.1 x).1 2
  rw [div_le_div_iff_of_pos_right hell, mul_zero, Real.rpow_zero, one_mul]
  calc scaledJetNormSq 4 f x ≤ scaledJetNormSq 8 f x := scaledJetNormSq_mono f x (by norm_num)
    _ ≤ slowWeight x ^ ((2 : ℝ) * 8) * scaledJetNormSq 8 f x :=
      le_mul_of_one_le_left (scaledJetNormSq_nonneg 8 f x) (Real.one_le_rpow hr (by norm_num))

theorem exists_norm_apply_le_levelNorm [Fact ScaledJetPointwiseBound] [Fact ScaledDerivBoundedCalculus] [Fact ScaleFunctionsProperties] {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (σ : W →L[ℝ] W) (s : InnerProductScale (rapidEquivariantSubmodule σ)) (hs : IsStandardScale s) :
    ∃ K, ∀ y : rapidEquivariantSubmodule σ, ∀ z ∈ originComplement, ‖y.1 z‖ ≤ K * s.levelNorm 8 y := by
  obtain ⟨C, hC⟩ := ((Fact.out : ScaledJetPointwiseBound) W 0).2 0
  obtain ⟨C', hC'0, hC'⟩ := hs.exists_inner_self_comparable_weightedNormSq 8
  refine ⟨√(max C 0 * C'), fun y z hz => ?_⟩
  have hT : IsScaledDerivBounded (-18) y.1 := y.2.1 (-18)
  have hTc := ((Fact.out : ScaledDerivBoundedCalculus) W W W).2.2.2.1 (-18) y.1 hT
  have hi1 : Integrable (weightedNormIntegrand 0 4 y.1) := hTc.2.2.2.2 0 4 (by norm_num)
  have hi2 : Integrable (weightedNormIntegrand 8 8 y.1) := hTc.2.2.2.2 8 8 (by norm_num)
  have h1 := hC y.1 hT.contDiffOn hi1 z hz
  simp only [mul_zero, Real.rpow_zero, one_mul, zero_add] at h1
  have hjl0 : scaledJetNormSq 0 y.1 z = ‖y.1 z‖ ^ 2 := by simp [scaledJetNormSq]
  have hmono : weightedNormSq 0 4 y.1 ≤ weightedNormSq 8 8 y.1 := integral_mono hi1 hi2 (fun x => weightedNorm_le_higherOrder y.1 x)
  have hpos : 0 ≤ weightedNormSq 0 4 y.1 := integral_nonneg fun x => by
    unfold weightedNormIntegrand; exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [((Fact.out : ScaleFunctionsProperties).2.2.1 x).2.2.1]) _)
      (scaledJetNormSq_nonneg _ _ _)) (sq_nonneg _)
  have h3 := (hC' y).2
  push_cast at h3
  have hip : 0 ≤ s.innerForm 8 y y := (s.inner_zero_self_nonneg y).trans (s.inner_zero_le 8 y)
  have hnrm : s.levelNorm 8 y ^ 2 = s.innerForm 8 y y := Real.sq_sqrt hip
  have hM : 0 ≤ max C 0 * C' := mul_nonneg (le_max_right _ _) hC'0.le
  have hsq : ‖y.1 z‖ ^ 2 ≤ max C 0 * C' * s.levelNorm 8 y ^ 2 := by
    rw [hnrm, ← hjl0]
    calc scaledJetNormSq 0 y.1 z ≤ C * weightedNormSq 0 4 y.1 := h1
      _ ≤ max C 0 * weightedNormSq 0 4 y.1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
      _ ≤ max C 0 * weightedNormSq 8 8 y.1 := mul_le_mul_of_nonneg_left hmono (le_max_right _ _)
      _ ≤ max C 0 * (C' * s.innerForm 8 y y) := mul_le_mul_of_nonneg_left h3 (le_max_right _ _)
      _ = max C 0 * C' * s.innerForm 8 y y := by ring
  have := Real.sqrt_le_sqrt hsq
  have hn0 : 0 ≤ s.levelNorm 8 y := Real.sqrt_nonneg _
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hM, Real.sqrt_sq hn0] at this

def innerEvalAt (z : ℂ) (w : EquationSpace) : rapidEquivariantSubmodule equationNegationSymmetry →ₗ[ℝ] ℝ where
  toFun y := ⟪w, y.1 z⟫
  map_add' a b := by
    show ⟪w, a.1 z + b.1 z⟫ = _
    exact inner_add_right _ _ _
  map_smul' c y := by
    show ⟪w, c • y.1 z⟫ = c • ⟪w, y.1 z⟫
    rw [real_inner_smul_right]; rfl

section
variable [Fact FrameChangeActionProperties] [Fact FieldComponentProperties] [Fact WeightProperties] [Fact ScaleFunctionsProperties] [Fact RealizationFieldEquationFormulas] [Fact ScaledDerivBoundedCalculus] [Fact StandardScaleOperatorBounds]
  [Fact ScaledJetPointwiseBound]

theorem apply_gaugeAct_eq_of_representsPerturbation (D : CouplingPath) (hD : D.IsAdmissible) (𝒮 : D.GaugeSliceSystem) (h𝒮 : D.IsConcreteRealization 𝒮) {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap}
    (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (N : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule equationNegationSymmetry) (DN : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry)
    (hN : D.RepresentsPerturbation e N DN) : ∀ t, ∀ g ∈ 𝒮.gaugeGroup, ∀ u, N t (𝒮.gaugeAct t g u) = 𝒮.equationAction g (N t u) := by
  intro t g hg u
  apply ((Fact.out : StandardScaleOperatorBounds) EquationSpace equationNegationSymmetry 𝒮.equationScale h𝒮.equationScale_isStandard EquationSpace equationNegationSymmetry 𝒮.equationScale h𝒮.equationScale_isStandard).1
  intro z hz
  obtain ⟨hunit, htup⟩ := ((h𝒮.mem_gaugeGroup_iff g).1 hg).2 z hz
  have hact := (((Fact.out : RealizationFieldEquationFormulas) D hD 𝒮 h𝒮 t u).2.2.2 z hz).2.2.2.1 g hg
  rw [hN.perturbation_apply t _ z hz, h𝒮.equationAction_apply g (N t u) z hz, hN.perturbation_apply t u z hz, hact.1, gaugeAction_snd, eval_groupAction_of_isEquivariant (he.isEquivariant z) hunit,
    equationNormalization_equationSymmetryAction D t z hunit, htup, actOnEquation_gaugeToFibreAlgebra hunit]

theorem exists_separating_hasDerivAt_of_representsPerturbation (D : CouplingPath) (𝒮 : D.GaugeSliceSystem) (h𝒮 : D.IsConcreteRealization 𝒮) (e : ℂ → BoundedPolynomialMap)
    (N : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule equationNegationSymmetry) (DN : ℝ → rapidEquivariantSubmodule fieldNegationSymmetry → rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry) (hN : D.RepresentsPerturbation e N DN) :
    ∃ Λ : Set (rapidEquivariantSubmodule equationNegationSymmetry →ₗ[ℝ] ℝ), (∀ lam ∈ Λ, ∃ C, ∀ y, |lam y| ≤ C * 𝒮.equationScale.levelNorm 8 y) ∧
      (∀ y, (∀ lam ∈ Λ, lam y = 0) → y = 0) ∧
      ∀ lam ∈ Λ, ∀ t u v, HasDerivAt (fun h : ℝ => lam (N t (u + h • v))) (lam (DN t u v)) 0 := by
  refine ⟨{lam | ∃ z ∈ originComplement, ∃ w : EquationSpace, lam = innerEvalAt z w}, ?_, ?_, ?_⟩
  · rintro lam ⟨z, hz, w, rfl⟩
    obtain ⟨K, hK⟩ := exists_norm_apply_le_levelNorm equationNegationSymmetry 𝒮.equationScale h𝒮.equationScale_isStandard
    refine ⟨‖w‖ * K, fun y => ?_⟩
    calc |innerEvalAt z w y| = |⟪w, y.1 z⟫| := rfl
      _ ≤ ‖w‖ * ‖y.1 z‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w‖ * (K * 𝒮.equationScale.levelNorm 8 y) := mul_le_mul_of_nonneg_left (hK y z hz) (norm_nonneg _)
      _ = ‖w‖ * K * 𝒮.equationScale.levelNorm 8 y := by ring
  · intro y hy
    apply ((Fact.out : StandardScaleOperatorBounds) EquationSpace equationNegationSymmetry 𝒮.equationScale h𝒮.equationScale_isStandard EquationSpace equationNegationSymmetry 𝒮.equationScale h𝒮.equationScale_isStandard).1
    intro z hz
    have h0 := hy (innerEvalAt z (y.1 z)) ⟨z, hz, y.1 z, rfl⟩
    change ⟪y.1 z, y.1 z⟫ = 0 at h0
    rw [inner_self_eq_zero] at h0
    rw [h0]; rfl
  · rintro lam ⟨z, hz, w, rfl⟩ t u v
    have hsnd : ∀ h : ℝ, (D.configuration t (u + h • v).1 z).snd = (D.configuration t u.1 z).snd + h • (D.variation t v.1 z).snd := by
      intro h
      show (D.configuration t (u.1 + h • v.1) z).snd = _
      rw [configuration_snd, configuration_snd, variation_snd]
      change (1 - diskCutoff z) • basePointSpinor + D.spinorWeight t z • ((u.1 z).snd + h • (v.1 z).snd) = _
      rw [smul_add, smul_comm (D.spinorWeight t z) h]
      abel
    set a := (D.configuration t u.1 z).snd
    set b := (D.variation t v.1 z).snd
    have hP : HasFDerivAt (e z).eval (fderiv ℝ (e z).eval a) (a + (0 : ℝ) • b) := by
      rw [zero_smul, add_zero]; exact ((differentiable_eval (e z)) a).hasFDerivAt
    have hγ : HasDerivAt (fun h : ℝ => a + h • b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
    have h1 := ((innerSL ℝ w).comp (D.equationNormalization t z)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hP.comp_hasDerivAt (0 : ℝ) hγ)
    have hfun : (fun h : ℝ => innerEvalAt z w (N t (u + h • v))) =
        fun h => ((innerSL ℝ w).comp (D.equationNormalization t z)) ((e z).eval (a + h • b)) := by
      funext h
      change ⟪w, (N t (u + h • v)).1 z⟫ = _
      rw [hN.perturbation_apply t _ z hz, hsnd h]
      rfl
    rw [hfun]
    change HasDerivAt _ ⟪w, (DN t u v).1 z⟫ 0
    rw [hN.perturbationDeriv_apply t u v z hz]
    exact h1
end
end PolynomialPerturbation
end MonopoleEquations
