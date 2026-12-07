import MonopoleEquations.WeightedAnalysis.GaugeFixingIndexComposition
import MonopoleEquations.WeightedAnalysis.GaugeFixingInjectivity
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace GaugeFixingIndex
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem finrank_ker_le_gaugeAlgebraLimitSubspace [Fact WeightProperties] [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact RealizationFieldEquationFormulas] [Fact FluxFreeHarmonicVanishes]
    [Fact StandardScaleOperatorBounds] : ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
      ∀ s (Qs : rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry), (∀ ζ, Qs ζ = 0 → ∀ z ∈ originComplement, gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s)
      (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) fun x => (connectionWeight x / D.weightedPairingRatio s x) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (ζ.1 x)) z = 0) →
    Module.finrank ℝ (LinearMap.ker Qs) ≤ Module.finrank ℝ D.gaugeAlgebraLimitSubspace := by
  intro D hD 𝒮 h𝒮 s Qs hQs
  let Φ : LinearMap.ker Qs →ₗ[ℝ] Module.Dual ℝ D.gaugeAlgebraLimitSubspace :=
    ((𝒮.sliceScale.innerForm 0).compl₁₂ (𝒮.gaugeFixing s 0 ∘ₗ 𝒮.infinitesimalAction s 0 ∘ₗ LinearMap.inl ℝ D.gaugeAlgebraLimitSubspace (rapidEquivariantSubmodule gaugeNegationSymmetry))
      (LinearMap.ker Qs).subtype).flip
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ζ hζ
    have := eq_zero_of_gaugeFixingCondition_eq_zero D hD 𝒮 h𝒮 s Qs hQs ζ.1 ζ.2 fun p hp => by
      have := LinearMap.congr_fun hζ ⟨p, hp⟩
      simpa [Φ] using this
    exact Subtype.ext this
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Subspace.dual_finrank_eq] at this
end GaugeFixingIndex

open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
open GaugeFixingIndex in
theorem secondOrderGaugeIndexZero_holds [Fact SecondOrderGaugeBlockDecomposition] [Fact InfinitesimalActionIrreducible] [Fact RealizationFieldEquationFormulas] [Fact FluxFreeHarmonicVanishes] [Fact StandardScaleOperatorBounds] [Fact StandardScaleCompactInjective]
    [Fact StandardScaleComplete] [Fact RegularityIndexFiniteDimExtension] [Fact WeightProperties] [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact ContinuousExtensionProperties] :
    SecondOrderGaugeIndexZero := by
  intro D hD 𝒮 h𝒮 t
  obtain ⟨Q, Qs, Sc, hSc, hQ, hHQ, -, hind, hharm⟩ := (Fact.out : SecondOrderGaugeBlockDecomposition) D hD 𝒮 h𝒮 t
  have hstd := h𝒮.sliceScale_isStandard
  have hG : 𝒮.sliceScale.IsAdmissible := ⟨((Fact.out : StandardScaleCompactInjective) GaugeAlgebra gaugeNegationSymmetry 𝒮.sliceScale hstd).1, ((Fact.out : StandardScaleCompactInjective) GaugeAlgebra gaugeNegationSymmetry 𝒮.sliceScale hstd).2,
    (Fact.out : StandardScaleComplete) GaugeAlgebra gaugeNegationSymmetry 𝒮.sliceScale hstd⟩
  obtain ⟨hext, -, hK0, -, hbd0, -⟩ := (Fact.out : StandardScaleOperatorBounds) GaugeAlgebra gaugeNegationSymmetry 𝒮.sliceScale hstd GaugeAlgebra gaugeNegationSymmetry 𝒮.sliceScale hstd
  have T := (Fact.out : ScaledDerivBoundedCalculus) (GaugeAlgebra →L[ℝ] GaugeAlgebra) GaugeAlgebra GaugeAlgebra
  have hcomm : ∀ a : GaugeFactor 2 2 → ℝ, ∀ z ∈ originComplement,
      (fun _ : ℂ => -InfinitesimalGaugeAlgebra.couplingScale a) z ∘L gaugeNegationSymmetry = gaugeNegationSymmetry ∘L (fun _ : ℂ => -InfinitesimalGaugeAlgebra.couplingScale a) (-z) := by
    intro a z _; ext1 v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, map_neg]
    exact congrArg Neg.neg (couplingScale_adjointAction_comm a v)
  obtain ⟨E, hE⟩ := hK0 0 (fun _ => -InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling) (T.1 _) (hcomm D.invSqrtTwiceCoupling)
  obtain ⟨E', hE'⟩ := hK0 0 (fun _ => -InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling) (T.1 _) (hcomm D.sqrtTwiceCoupling)
  have hbE : ∀ k, 𝒮.sliceScale.IsBoundedLinear 𝒮.sliceScale k k E := hbd0 E _ 0 hE (by simpa using T.1 (-InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling))
  have hbE' : ∀ k, 𝒮.sliceScale.IsBoundedLinear 𝒮.sliceScale k k E' := hbd0 E' _ 0 hE' (by simpa using T.1 (-InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling))
  obtain ⟨-, -, -, -, -, -, hDp⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, hSS, -⟩ := hDp D hD
  have hSi : ∀ ξ, InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ξ) = ξ := by
    intro ξ; rw [couplingScale_couplingScale]; ext α; simp only [couplingScale_apply, Pi.mul_apply]
    rw [mul_comm (D.invSqrtTwiceCoupling _), (hSS α.factor).2.1, one_mul]
  have hSi' : ∀ ξ, InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (InfinitesimalGaugeAlgebra.couplingScale D.invSqrtTwiceCoupling ξ) = ξ := by
    intro ξ; rw [couplingScale_couplingScale]; ext α; simp only [couplingScale_apply, Pi.mul_apply]
    rw [(hSS α.factor).2.1, one_mul]
  have h1 : ∀ u, E (E' u) = u := fun u => hext _ _ fun z hz => by
    rw [hE _ z hz, hE' _ z hz]; simp [hSi]
  have h2 : ∀ u, E' (E u) = u := fun u => hext _ _ fun z hz => by
    rw [hE' _ z hz, hE _ z hz]; simp [hSi']
  have hScE : ∀ γ, Sc (E γ) = -γ := fun γ => hext _ _ fun z hz => by
    rw [hSc _ z hz, hE _ z hz]; simp [hSi']
  have hESc : ∀ γ, E (Sc γ) = -γ := fun γ => hext _ _ fun z hz => by
    rw [hE _ z hz, hSc _ z hz]; simp [hSi]
  set L := 𝒮.gaugeFixing t 0 ∘ₗ 𝒮.infinitesimalAction t 0 with hL
  have hP : L ∘ₗ LinearMap.inr ℝ D.gaugeAlgebraLimitSubspace (rapidEquivariantSubmodule gaugeNegationSymmetry) = Q ∘ₗ E := by
    ext1 γ
    simp only [LinearMap.comp_apply, LinearMap.inr_apply, hQ, hScE]
    rw [show ((0 : D.gaugeAlgebraLimitSubspace), -γ) = -((0 : D.gaugeAlgebraLimitSubspace), γ) by simp, map_neg, map_neg, neg_neg, hL]
    rfl
  have hH := comp_boundedEquiv_and_index_eq 𝒮.sliceScale 𝒮.sliceScale 2 Q E E' h1 h2 hbE hbE' hHQ
  have hinjL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hd := ((Fact.out : InfinitesimalActionIrreducible) D hD 𝒮 h𝒮).1 t 0 x hx
    exact (((Fact.out : InfinitesimalActionIrreducible) D hD 𝒮 h𝒮).2 t 0).1 (hd.trans (map_zero _).symm)
  have hkerQ : Module.finrank ℝ (LinearMap.ker Q) = 0 := by
    have : LinearMap.ker Q = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro γ hγ
      rw [hQ, neg_eq_zero] at hγ
      have h0 : ((0 : D.gaugeAlgebraLimitSubspace), Sc γ) = 0 := hinjL (hγ.trans (map_zero L).symm)
      have hs : Sc γ = 0 := congrArg Prod.snd h0
      have := hESc γ
      rw [hs, map_zero] at this
      exact neg_eq_zero.1 this.symm
    rw [this]; exact finrank_bot ℝ _
  have hQs := finrank_ker_le_gaugeAlgebraLimitSubspace D hD 𝒮 h𝒮 t Qs hharm
  have FE := (Fact.out : RegularityIndexFiniteDimExtension) (rapidEquivariantSubmodule gaugeNegationSymmetry) 𝒮.sliceScale (rapidEquivariantSubmodule gaugeNegationSymmetry) 𝒮.sliceScale D.gaugeAlgebraLimitSubspace 2 L hG hG (hP ▸ hH.1)
  rw [h𝒮.gaugeScale_eq_prod]
  refine ⟨FE.1, FE.2.2 hinjL ?_⟩
  rw [hP, hH.2, hind, hkerQ]
  push_cast
  omega

instance instFactRealizationSecondOrderOperator
    [Fact SecondOrderGaugeBlockDecomposition] [Fact InfinitesimalActionIrreducible] [Fact RealizationFieldEquationFormulas] [Fact FluxFreeHarmonicVanishes] [Fact StandardScaleOperatorBounds] [Fact StandardScaleCompactInjective]
    [Fact StandardScaleComplete] [Fact RegularityIndexFiniteDimExtension] [Fact WeightProperties] [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact ContinuousExtensionProperties] :
    Fact SecondOrderGaugeIndexZero := ⟨secondOrderGaugeIndexZero_holds⟩
end MonopoleEquations
