import MonopoleEquations.WeightedAnalysis.GaugeActionPotentialVariation
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace PlanarGaugeVariationDecay

def gaugeIntertwiningDefect (D : CouplingPath) (g : ℂ → GaugeAmbientAlgebra 2 2) (u u' : ℂ → FieldSpace) (z : ℂ) : GaugeAmbientAlgebra 2 2 × GaugeAmbientAlgebra 2 2 :=
  (g z * scaledFieldComponentFirst D u z - scaledFieldComponentFirst D u' z * g z, g z * scaledFieldComponentThird D u z - scaledFieldComponentThird D u' z * g z)

theorem isScaledDerivBounded_sub [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {p : ℝ} {f h : ℂ → A}
    (hf : IsScaledDerivBounded p f) (hh : IsScaledDerivBounded p h) : IsScaledDerivBounded p fun z => f z - h z := by
  have := hf.add (hh.smul (-1))
  exact ((Fact.out : ScaledDerivBoundedCalculus) A A A).2.2.1 p _ _ this fun z _ => by simp [sub_eq_add_neg]

theorem isScaledDerivBounded_mul [Fact ScaledDerivBoundedCalculus] {p q : ℝ} {f h : ℂ → GaugeAmbientAlgebra 2 2} (hf : IsScaledDerivBounded p f) (hh : IsScaledDerivBounded q h) :
    IsScaledDerivBounded (p + q) fun z => f z * h z :=
  ((Fact.out : ScaledDerivBoundedCalculus) (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)).2.2.2.2.2.1 (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)) p q f h hf hh

theorem isScaledDerivBounded_scaledFieldComponent [Fact ScaledDerivBoundedCalculus] (D : CouplingPath) {p : ℝ} {u : ℂ → FieldSpace} (hu : IsScaledDerivBounded p u) : IsScaledDerivBounded p (scaledFieldComponentFirst D u) ∧ IsScaledDerivBounded p (scaledFieldComponentThird D u) :=
  ⟨((Fact.out : ScaledDerivBoundedCalculus) FieldSpace (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)).2.2.2.2.1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ∘L connectionComponent 0) p u hu,
   ((Fact.out : ScaledDerivBoundedCalculus) FieldSpace (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)).2.2.2.2.1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ∘L connectionComponent 2) p u hu⟩

theorem isRapidlyDecaying_gaugeIntertwiningDefect [Fact ScaledDerivBoundedCalculus] (D : CouplingPath) (g : ℂ → GaugeAmbientAlgebra 2 2) (u u' : ℂ → FieldSpace) (hg : IsScaledDerivBounded 0 g) (hu : IsRapidlyDecaying u)
    (hu' : IsRapidlyDecaying u') : IsRapidlyDecaying (gaugeIntertwiningDefect D g u u') := by
  intro p
  have hT := (Fact.out : ScaledDerivBoundedCalculus) (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2)
  obtain ⟨t1, t2⟩ := isScaledDerivBounded_scaledFieldComponent D (hu p)
  obtain ⟨t1', t2'⟩ := isScaledDerivBounded_scaledFieldComponent D (hu' p)
  have a1 : IsScaledDerivBounded p fun z => g z * scaledFieldComponentFirst D u z := by simpa using isScaledDerivBounded_mul hg t1
  have a2 : IsScaledDerivBounded p fun z => scaledFieldComponentFirst D u' z * g z := by simpa using isScaledDerivBounded_mul t1' hg
  have a3 : IsScaledDerivBounded p fun z => g z * scaledFieldComponentThird D u z := by simpa using isScaledDerivBounded_mul hg t2
  have a4 : IsScaledDerivBounded p fun z => scaledFieldComponentThird D u' z * g z := by simpa using isScaledDerivBounded_mul t2' hg
  exact hT.2.2.2.2.2.2.1 p _ _ (isScaledDerivBounded_sub a1 a2) (isScaledDerivBounded_sub a3 a4)

theorem isWeight_sqrt_coshWeight [Fact WeightClassProperties] [Fact WeightProperties] : IsWeight fun z => √(coshWeight z) := by
  have h := (Fact.out : WeightClassProperties).2.2.1 coshWeight (1 / 2) (Fact.out : WeightProperties).2.1
  have e : (fun z => coshWeight z ^ (1 / 2 : ℝ)) = fun z => √(coshWeight z) := by
    funext z; rw [Real.sqrt_eq_rpow]
  rwa [e] at h

theorem isScaledDerivBounded_zero_of_isWeight_of_le_one [Fact WeightClassProperties] [Fact ScaleFunctionsProperties] (m : ℂ → ℝ) (hm : IsWeight m) (hle : ∀ z ∈ originComplement, m z ≤ 1) : IsScaledDerivBounded 0 m :=
  (Fact.out : WeightClassProperties).2.2.2.2.1 m 0 1 hm fun z hz => by
    rw [Real.rpow_zero, mul_one]; exact hle z hz

theorem isScaledDerivBounded_inv_slowWeight_mul_sqrt_coshWeight [Fact WeightClassProperties] [Fact ScaleFunctionsProperties] [Fact WeightProperties] : IsScaledDerivBounded 0 fun z => (slowWeight z * √(coshWeight z))⁻¹ := by
  have hW := (Fact.out : WeightClassProperties)
  have h1 := hW.2.2.2.1 _ (hW.2.1 _ _ (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.1 isWeight_sqrt_coshWeight)
  refine isScaledDerivBounded_zero_of_isWeight_of_le_one _ h1 fun z _ => ?_
  have hr := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
  have hs : 1 ≤ √(coshWeight z) := Real.one_le_sqrt.2 (one_le_coshWeight z)
  have : 1 ≤ slowWeight z * √(coshWeight z) := by nlinarith
  exact inv_le_one_of_one_le₀ this

theorem isScaledDerivBounded_inv_slowWeight [Fact WeightClassProperties] [Fact ScaleFunctionsProperties] : IsScaledDerivBounded 0 fun z => (slowWeight z)⁻¹ := by
  have hW := (Fact.out : WeightClassProperties)
  refine isScaledDerivBounded_zero_of_isWeight_of_le_one _ (hW.2.2.2.1 _ (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.1) fun z _ => ?_
  exact inv_le_one_of_one_le₀ ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1

theorem isRapidlyDecaying_smul_of_isScaledDerivBounded [Fact ScaledDerivBoundedCalculus] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (m : ℂ → ℝ) (f : ℂ → A)
    (hm : IsScaledDerivBounded 0 m) (hf : IsRapidlyDecaying f) : IsRapidlyDecaying fun z => m z • f z := by
  intro p
  have := ((Fact.out : ScaledDerivBoundedCalculus) ℝ A A).2.2.2.2.2.1 (ContinuousLinearMap.lsmul ℝ ℝ) 0 p m f hm (hf p)
  simpa using this

theorem isRapidlyDecaying_continuousLinearMap_apply [Fact ScaledDerivBoundedCalculus] {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
    [NormedSpace ℝ A'] (L : A →L[ℝ] A') (f : ℂ → A) (hf : IsRapidlyDecaying f) : IsRapidlyDecaying fun z => L (f z) :=
  fun p => ((Fact.out : ScaledDerivBoundedCalculus) A A' A').2.2.2.2.1 L p f (hf p)

def partialDerivsToFDeriv : GaugeAmbientAlgebra 2 2 × GaugeAmbientAlgebra 2 2 →L[ℝ] (ℂ →L[ℝ] GaugeAmbientAlgebra 2 2) :=
  (ContinuousLinearMap.smulRightL ℝ ℂ (GaugeAmbientAlgebra 2 2) Complex.reCLM).comp (ContinuousLinearMap.fst ℝ _ _) +
    (ContinuousLinearMap.smulRightL ℝ ℂ (GaugeAmbientAlgebra 2 2) Complex.imCLM).comp (ContinuousLinearMap.snd ℝ _ _)

theorem fderiv_eq_partialDerivsToFDeriv (g : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ) : fderiv ℝ g z = partialDerivsToFDeriv (derivAlongReal g z, derivAlongImag g z) := by
  ext1 v
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  simp [partialDerivsToFDeriv, derivAlongReal, derivAlongImag]

theorem contDiffOn_norm_puncturedPlane : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖) originComplement :=
  fun z hz => (contDiffAt_norm ℝ (show z ≠ 0 from hz)).contDiffWithinAt

theorem contDiffOn_fderiv_puncturedPlane {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : ℂ → A}
    (hg : ContDiffOn ℝ ∞ g originComplement) : ContDiffOn ℝ ∞ (fun z => fderiv ℝ g z) originComplement :=
  hg.fderiv_of_isOpen isOpen_puncturedPlane (by simp)
end PlanarGaugeVariationDecay
end MonopoleEquations
