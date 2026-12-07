import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations

namespace FieldComponents
theorem one_mem_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩

def fieldOfComponents : (GaugeAlgebra × GaugeAlgebra) × (GaugeAlgebra × GaugeAlgebra) × MatterSpace →L[ℝ] FieldSpace :=
  let F := ContinuousLinearMap.fst ℝ (GaugeAlgebra × GaugeAlgebra) ((GaugeAlgebra × GaugeAlgebra) × MatterSpace)
  let S := ContinuousLinearMap.snd ℝ (GaugeAlgebra × GaugeAlgebra) ((GaugeAlgebra × GaugeAlgebra) × MatterSpace)
  let G := ContinuousLinearMap.fst ℝ (GaugeAlgebra × GaugeAlgebra) MatterSpace ∘L S
  orthogonalSumProd (piLpCLM ![ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra ∘L F, ContinuousLinearMap.fst ℝ GaugeAlgebra GaugeAlgebra ∘L G,
    ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra ∘L F, ContinuousLinearMap.snd ℝ GaugeAlgebra GaugeAlgebra ∘L G])
    (ContinuousLinearMap.snd ℝ (GaugeAlgebra × GaugeAlgebra) MatterSpace ∘L S)

theorem fieldOfComponents_components (v : FieldSpace) : fieldOfComponents ((v.fst 0, v.fst 2), (v.fst 1, v.fst 3), v.snd) = v := by
  have h1 : (fieldOfComponents ((v.fst 0, v.fst 2), (v.fst 1, v.fst 3), v.snd)).fst = v.fst := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> rfl
  have h2 : (fieldOfComponents ((v.fst 0, v.fst 2), (v.fst 1, v.fst 3), v.snd)).snd = v.snd := rfl
  exact (WithLp.equiv 2 _).injective (Prod.ext h1 h2)

theorem perturbedLinearization_zero (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c v : ℂ → FieldSpace) (z : ℂ) : perturbedLinearization t m 0 c v z = linearizedEquations t m c v z := by
  have : (0 : BoundedPolynomialMap).eval = fun _ => 0 := by
    funext w; simp [BoundedPolynomialMap.eval]
  simp [perturbedLinearization, this]
end FieldComponents
open FieldComponents

theorem seedHasTrivialWeightedKernel [Fact SeedKernelTrivial] [Fact LinearizationDbarForm] [Fact ScaledBigOSubConstOfDbarBound] [Fact WeightedVariationCharacterization] [Fact ScaledDerivBigOCalculus] [Fact SeedReferenceProperties]
    [Fact InterpolatedMetricFamilyProperties] : SeedHasTrivialWeightedKernel := by
  intro t₀ t' ht₀ ht' v hv hker
  have hm : warpedMetric 1 = hyperbolicPlaneProductMetric := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.1
  have hk : coneExponent 1 = 1 := by norm_num [coneExponent]
  obtain ⟨sv, -, ⟨ρ, hρ, hAt, hAh, h1, h3, hφ⟩, hfar⟩ := (((Fact.out : WeightedVariationCharacterization) 1 one_mem_Icc).1 v).1 hv
  rw [hm] at hAt hAh hker
  have eAt : potentialRe hyperbolicPlaneProductMetric v = fun z => (v z).fst 0 := by funext z; simp [potentialRe, hyperbolicPlaneProductMetric]
  have eAh : potentialIm hyperbolicPlaneProductMetric v = fun z => (v z).fst 2 := by funext z; simp [potentialIm, hyperbolicPlaneProductMetric]
  rw [eAt] at hAt
  rw [eAh] at hAh
  have h1' : ScaledDerivBigONearOrigin (-(9 / 10)) ρ (firstFiberPotential v) := ((Fact.out : ScaledDerivBigOCalculus) GaugeAlgebra GaugeAlgebra GaugeAlgebra ρ hρ).1 _ _ _ h1 |>.1 (by norm_num)
  have h3' : ScaledDerivBigONearOrigin (-(9 / 10)) ρ (secondFiberPotential v) := ((Fact.out : ScaledDerivBigOCalculus) GaugeAlgebra GaugeAlgebra GaugeAlgebra ρ hρ).1 _ _ _ h3 |>.1 (by norm_num)
  have hφ' : ScaledDerivBigONearOrigin (-(9 / 10)) ρ (spinorField v) := ((Fact.out : ScaledDerivBigOCalculus) MatterSpace MatterSpace MatterSpace ρ hρ).1 _ _ _ hφ |>.1 (by rw [hk]; norm_num)
  have p1 := (((Fact.out : ScaledDerivBigOCalculus) GaugeAlgebra GaugeAlgebra GaugeAlgebra ρ hρ).1 _ 0 _ hAt).2.2.2.2.2.2.2.2.1 _ hAh
  have p2 := (((Fact.out : ScaledDerivBigOCalculus) GaugeAlgebra GaugeAlgebra GaugeAlgebra ρ hρ).1 _ 0 _ h1').2.2.2.2.2.2.2.2.1 _ h3'
  have p3 := (((Fact.out : ScaledDerivBigOCalculus) (GaugeAlgebra × GaugeAlgebra) MatterSpace MatterSpace ρ hρ).1 _ 0 _ p2).2.2.2.2.2.2.2.2.1 _ hφ'
  have p4 := (((Fact.out : ScaledDerivBigOCalculus) (GaugeAlgebra × GaugeAlgebra) ((GaugeAlgebra × GaugeAlgebra) × MatterSpace) MatterSpace ρ hρ).1 _ 0 _ p1).2.2.2.2.2.2.2.2.1 _ p3
  have p5 := (((Fact.out : ScaledDerivBigOCalculus) ((GaugeAlgebra × GaugeAlgebra) × (GaugeAlgebra × GaugeAlgebra) × MatterSpace) FieldSpace FieldSpace ρ hρ).1 _ 0 _ p4).2.2.2.2.2.2.1 fieldOfComponents
  have hvO : ScaledDerivBigONearOrigin (-(9 / 10)) ρ v := by
    have : (fun z => fieldOfComponents (((v z).fst 0, (v z).fst 2), (firstFiberPotential v z, secondFiberPotential v z), spinorField v z)) = v := funext fun z => fieldOfComponents_components (v z)
    rwa [this] at p5
  obtain ⟨J, hJ, Z, hZ, hdb⟩ := (Fact.out : LinearizationDbarForm) (doubletCouplings t₀ t')
  have sseed : ContDiff ℝ ∞ hyperbolicProductSeed := (Fact.out : SeedReferenceProperties).1
  let Zf : ℂ → FieldSpace →L[ℝ] FieldSpace := fun z => Z ((Real.tanh z.re, Real.tanh z.im), hyperbolicProductSeed z, 0)
  have th : ContDiff ℝ ∞ Real.tanh := by
    have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [this]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'
  have sZ : ContDiff ℝ ∞ Zf := hZ.comp (((th.comp Complex.reCLM.contDiff).prodMk
    (th.comp Complex.imCLM.contDiff)).prodMk (sseed.prodMk contDiff_const))
  have hZO : ScaledDerivBigONearOrigin 0 ρ Zf := (((Fact.out : ScaledDerivBigOCalculus) (FieldSpace →L[ℝ] FieldSpace) FieldSpace FieldSpace ρ hρ).2.2.2.1 Zf sZ.contDiffOn).1
  have q1 := (((Fact.out : ScaledDerivBigOCalculus) (FieldSpace →L[ℝ] FieldSpace) FieldSpace FieldSpace ρ hρ).1 0 (-(9 / 10)) Zf hZO).2.2.2.2.2.2.2.1
    (ContinuousLinearMap.id ℝ (FieldSpace →L[ℝ] FieldSpace)) v hvO
  have oOm : IsOpen puncturedPlane := isOpen_compl_singleton
  have hdbv : ScaledDerivBigONearOrigin (1 / 10 - 1) ρ (dbar J v) := by
    have e : (0 : ℝ) + -(9 / 10) = 1 / 10 - 1 := by norm_num
    rw [e] at q1
    refine (((Fact.out : ScaledDerivBigOCalculus) FieldSpace FieldSpace FieldSpace ρ hρ).1 _ 0 _ q1).2.2.2.2.1 _ fun z hz => ?_
    have hz' : z ∈ puncturedPlane := hz.2
    have := hdb 0 hyperbolicProductSeed v z (sseed.differentiable (by simp) z)
      ((sv.contDiffAt (oOm.mem_nhds hz')).differentiableAt (by simp)) (hker z hz').1 (hker z hz').2
    have e0 : fderiv ℝ ((0 : ℂ → BoundedPolynomialMap) z).eval (hyperbolicProductSeed z).snd = 0 := by
      have : ((0 : ℂ → BoundedPolynomialMap) z).eval = fun _ => 0 := by funext w; simp [BoundedPolynomialMap.eval]
      rw [this]; simp
    rw [this, e0]; rfl
  obtain ⟨c₀, hc₀⟩ := (Fact.out : ScaledBigOSubConstOfDbarBound) FieldSpace J hJ v (9 / 10) (1 / 10) ρ (by norm_num) (by norm_num) (by norm_num) hρ
    hvO hdbv
  have s2 : ContDiffOn ℝ ∞ (fun z => v z - c₀) puncturedPlane := sv.sub contDiffOn_const
  obtain ⟨C, hC⟩ := (((Fact.out : ScaledDerivBigOCalculus) FieldSpace FieldSpace FieldSpace ρ hρ).1 _ 0 _ hc₀).2.2.2.2.2.2.2.2.2.2 s2 0
  refine (Fact.out : SeedKernelTrivial) t₀ t' ht₀ ht' v sv (fun z hz => ⟨?_, (hker z hz).2⟩) ⟨|C| + ‖c₀‖, fun z hz hz1 => ?_⟩ (hfar 0)
  · rw [← perturbedLinearization_zero]; exact (hker z hz).1
  · have h := hC z hz hz1
    simp only [pow_zero, one_mul, iteratedFDerivNorm, norm_iteratedFDeriv_zero] at h
    have hp : ‖z‖ ^ (1 / 10 : ℝ) ≤ 1 := Real.rpow_le_one (norm_nonneg z) hz1 (by norm_num)
    have hp0 : 0 ≤ ‖z‖ ^ (1 / 10 : ℝ) := Real.rpow_nonneg (norm_nonneg z) _
    have : C * ‖z‖ ^ (1 / 10 : ℝ) ≤ |C| := by
      calc C * ‖z‖ ^ (1 / 10 : ℝ) ≤ |C| * ‖z‖ ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self C) hp0
        _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hp (abs_nonneg C)
        _ = |C| := mul_one _
    calc ‖v z‖ = ‖(v z - c₀) + c₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖v z - c₀‖ + ‖c₀‖ := norm_add_le _ _
      _ ≤ |C| + ‖c₀‖ := by linarith

instance instFactSeedHasTrivialWeightedKernel
    [Fact SeedKernelTrivial] [Fact LinearizationDbarForm] [Fact ScaledBigOSubConstOfDbarBound] [Fact WeightedVariationCharacterization] [Fact ScaledDerivBigOCalculus] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] :
    Fact SeedHasTrivialWeightedKernel := ⟨seedHasTrivialWeightedKernel⟩
end MonopoleEquations
