import MonopoleEquations.ExponentialDecay.ExteriorIteratedDerivNormBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ExteriorGaugeRegularity
open PlanarFieldEquations

def connectionCoordZeroProj : FieldSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra 0 ∘L orthogonalSumFst _ _
def connectionCoordTwoProj : FieldSpace →L[ℝ] GaugeAlgebra := piLpProj GaugeAlgebra 2 ∘L orthogonalSumFst _ _

theorem potentialRe_eq_connectionCoordZeroProj_comp (c : ℂ → FieldSpace) : potentialRe hyperbolicPlaneProductMetric c = connectionCoordZeroProj ∘ (c - hyperbolicProductSeed) := by
  funext z; simp [potentialRe, hyperbolicPlaneProductMetric, connectionCoordZeroProj, hyperbolicProductSeed, orthogonalSumFst]

theorem potentialIm_eq_connectionCoordTwoProj_comp (c : ℂ → FieldSpace) : potentialIm hyperbolicPlaneProductMetric c = connectionCoordTwoProj ∘ (c - hyperbolicProductSeed) := by
  funext z; simp [potentialIm, hyperbolicPlaneProductMetric, connectionCoordTwoProj, hyperbolicProductSeed, orthogonalSumFst]

theorem hyperbolicPlaneProductMetric_isSmoothPositiveOn [Fact InterpolatedMetricFamilyProperties] (R : ℝ) : hyperbolicPlaneProductMetric.IsSmoothPositiveOn (openExterior R) := by
  have h : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ := (Fact.out : InterpolatedMetricFamilyProperties).2.2.1
  exact ⟨isOpen_openExterior R, h.contDiffOn_logConformalFactor.mono (Set.subset_univ _), h.contDiffOn_firstFiberWarp.mono (Set.subset_univ _),
    h.contDiffOn_secondFiberWarp.mono (Set.subset_univ _), fun z _ => h.fiberWarps_pos z trivial⟩

theorem contDiffOn_sub_hyperbolicProductSeed [Fact SeedReferenceProperties] {R : ℝ} {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c (openExterior R)) :
    ContDiffOn ℝ ∞ (c - hyperbolicProductSeed) (openExterior R) := hc.sub (Fact.out : SeedReferenceProperties).1.contDiffOn

theorem contDiffOn_gaugeAction_sub_hyperbolicProductSeed [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact GaugeActionCoordFormulas] {R : ℝ} {c : ℂ → FieldSpace} {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hc : ContDiffOn ℝ ∞ c (openExterior R)) (hg : IsSmoothUnitaryGauge (openExterior R) g) : ContDiffOn ℝ ∞ (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) (openExterior R) :=
  ((Fact.out : GaugeActionCoordFormulas) hyperbolicPlaneProductMetric (openExterior R) (hyperbolicPlaneProductMetric_isSmoothPositiveOn R) g hg c hc).1.sub (Fact.out : SeedReferenceProperties).1.contDiffOn

theorem exists_iteratedFDerivNorm_le_of_expWeighted_pair [Fact DiscSupInterpolationBounds] {R R' : ℝ} {u u' : ℂ → FieldSpace} (hRR : R < R') (hu : ContDiffOn ℝ ∞ u (openExterior R))
    (hu' : ContDiffOn ℝ ∞ u' (openExterior R)) (hF : ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall R' 0 j C u) (hF' : ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall R' 0 j C u')
    (j : ℕ) : ∃ K, ∀ i ≤ j, ∀ z : ℂ, R' + 1 / 4 ≤ ‖z‖ → iteratedFDerivNorm i u z ≤ K ∧ iteratedFDerivNorm i u' z ≤ K := by
  refine exists_forall_le_of_monotone_of_exists (P := fun i K => ∀ z : ℂ, R' + 1 / 4 ≤ ‖z‖ → iteratedFDerivNorm i u z ≤ K ∧ iteratedFDerivNorm i u' z ≤ K)
    (fun i K K' hK h z hz => ⟨(h z hz).1.trans hK, (h z hz).2.trans hK⟩) (fun i => ?_) j
  obtain ⟨K1, h1⟩ := exists_iteratedFDerivNorm_le_outside_ball hRR hu hF i
  obtain ⟨K2, h2⟩ := exists_iteratedFDerivNorm_le_outside_ball hRR hu' hF' i
  exact ⟨max K1 K2, fun z hz => ⟨(h1 z hz).trans (le_max_left _ _), (h2 z hz).trans (le_max_right _ _)⟩⟩

theorem exists_gauge_iteratedFDerivBoundedOn_succ [Fact DiscSupInterpolationBounds] [Fact TransitionFunctionBounds] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact GaugeActionCoordFormulas]
    {R R' : ℝ} {c : ℂ → FieldSpace} {g : ℂ → GaugeAmbientAlgebra 2 2} (hRR : R < R') (hc : ContDiffOn ℝ ∞ c (openExterior R))
    (hg : IsSmoothUnitaryGauge (openExterior R) g) (hF : ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall R' 0 j C (c - hyperbolicProductSeed))
    (hF' : ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall R' 0 j C (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed)) (j : ℕ) :
    ∃ C, ∀ z : ℂ, R' + 1 / 4 ≤ ‖z‖ → IteratedFDerivBoundedOn (j + 1) C g {z} := by
  have hu := contDiffOn_sub_hyperbolicProductSeed (R := R) hc
  have hu' := contDiffOn_gaugeAction_sub_hyperbolicProductSeed hc hg
  obtain ⟨K, hK⟩ := exists_iteratedFDerivNorm_le_of_expWeighted_pair hRR hu hu' hF hF' j
  obtain ⟨C, hC⟩ := (Fact.out : TransitionFunctionBounds) j ((‖connectionCoordZeroProj‖ + ‖connectionCoordTwoProj‖) * |K|)
  have GF := (Fact.out : GaugeActionCoordFormulas) hyperbolicPlaneProductMetric (openExterior R) (hyperbolicPlaneProductMetric_isSmoothPositiveOn R) g hg c hc
  refine ⟨C, fun z hz => ?_⟩
  have hzU : z ∈ openExterior R := by show R < ‖z‖; linarith
  have ck : ∀ (L : FieldSpace →L[ℝ] GaugeAlgebra) (w : ℂ → FieldSpace), ContDiffOn ℝ ∞ w (openExterior R) → ‖L‖ ≤ ‖connectionCoordZeroProj‖ + ‖connectionCoordTwoProj‖ →
      (∀ i ≤ j, iteratedFDerivNorm i w z ≤ K) → IteratedFDerivBoundedOn j ((‖connectionCoordZeroProj‖ + ‖connectionCoordTwoProj‖) * |K|) (L ∘ w) {z} := by
    intro L w hw hL hwK i hi x hx
    rw [Set.mem_singleton_iff.1 hx]
    calc iteratedFDerivNorm i (L ∘ w) z ≤ ‖L‖ * iteratedFDerivNorm i w z := iteratedFDerivNorm_comp_continuousLinearMap_le L (isOpen_openExterior R) hw hzU i
      _ ≤ (‖connectionCoordZeroProj‖ + ‖connectionCoordTwoProj‖) * |K| :=
        mul_le_mul hL ((hwK i hi).trans (le_abs_self K)) (norm_nonneg _) (by positivity)
  have hA : ContDiffOn ℝ ∞ (potentialRe hyperbolicPlaneProductMetric c) (openExterior R) := by rw [potentialRe_eq_connectionCoordZeroProj_comp]; exact connectionCoordZeroProj.contDiff.comp_contDiffOn hu
  have hB : ContDiffOn ℝ ∞ (potentialIm hyperbolicPlaneProductMetric c) (openExterior R) := by rw [potentialIm_eq_connectionCoordTwoProj_comp]; exact connectionCoordTwoProj.contDiff.comp_contDiffOn hu
  have eA : gaugeTransformComponent g (potentialRe hyperbolicPlaneProductMetric c) 1 =ᶠ[𝓝 z] potentialRe hyperbolicPlaneProductMetric (planarGaugeAction hyperbolicPlaneProductMetric g c) := by
    filter_upwards [(isOpen_openExterior R).mem_nhds hzU] with y hy
    exact ((GF.2.2.2 y hy).1).symm
  have eB : gaugeTransformComponent g (potentialIm hyperbolicPlaneProductMetric c) Complex.I =ᶠ[𝓝 z] potentialIm hyperbolicPlaneProductMetric (planarGaugeAction hyperbolicPlaneProductMetric g c) := by
    filter_upwards [(isOpen_openExterior R).mem_nhds hzU] with y hy
    exact ((GF.2.2.2 y hy).2.1).symm
  have tr : ∀ {f f' : ℂ → GaugeAlgebra}, f =ᶠ[𝓝 z] f' → IteratedFDerivBoundedOn j ((‖connectionCoordZeroProj‖ + ‖connectionCoordTwoProj‖) * |K|) f' {z} →
      IteratedFDerivBoundedOn j ((‖connectionCoordZeroProj‖ + ‖connectionCoordTwoProj‖) * |K|) f {z} := by
    intro f f' he h i hi x hx
    rw [Set.mem_singleton_iff.1 hx, (he.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
    exact h i hi z rfl
  have uK : ∀ i ≤ j, iteratedFDerivNorm i (c - hyperbolicProductSeed) z ≤ K := fun i hi => (hK i hi z hz).1
  have uK' : ∀ i ≤ j, iteratedFDerivNorm i (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z ≤ K := fun i hi => (hK i hi z hz).2
  have n1 : ‖connectionCoordZeroProj‖ ≤ ‖connectionCoordZeroProj‖ + ‖connectionCoordTwoProj‖ := le_add_of_nonneg_right (norm_nonneg _)
  have n2 : ‖connectionCoordTwoProj‖ ≤ ‖connectionCoordZeroProj‖ + ‖connectionCoordTwoProj‖ := le_add_of_nonneg_left (norm_nonneg _)
  refine hC (openExterior R) g (potentialRe hyperbolicPlaneProductMetric c) (potentialIm hyperbolicPlaneProductMetric c) z (isOpen_openExterior R) hzU hg hA hB ?_ ?_ ?_ ?_
  · rw [potentialRe_eq_connectionCoordZeroProj_comp]; exact ck connectionCoordZeroProj _ hu n1 uK
  · rw [potentialIm_eq_connectionCoordTwoProj_comp]; exact ck connectionCoordTwoProj _ hu n2 uK
  · refine tr eA ?_; rw [potentialRe_eq_connectionCoordZeroProj_comp]; exact ck connectionCoordZeroProj _ hu' n1 uK'
  · refine tr eB ?_; rw [potentialIm_eq_connectionCoordTwoProj_comp]; exact ck connectionCoordTwoProj _ hu' n2 uK'

theorem derivAlong_gauge_eq_mul_potential_sub [Fact InterpolatedMetricFamilyProperties] [Fact GaugeActionCoordFormulas] {R : ℝ} {c : ℂ → FieldSpace} {g : ℂ → GaugeAmbientAlgebra 2 2}
    (hc : ContDiffOn ℝ ∞ c (openExterior R)) (hg : IsSmoothUnitaryGauge (openExterior R) g) {y : ℂ} (hy : y ∈ openExterior R) :
    derivAlongReal g y = g y * InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe hyperbolicPlaneProductMetric c y) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialRe hyperbolicPlaneProductMetric (planarGaugeAction hyperbolicPlaneProductMetric g c) y) * g y ∧
    derivAlongImag g y = g y * InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm hyperbolicPlaneProductMetric c y) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (potentialIm hyperbolicPlaneProductMetric (planarGaugeAction hyperbolicPlaneProductMetric g c) y) * g y := by
  obtain ⟨hAt, hAh, -, -, -, -, hT1, hT2, -⟩ :=
    ((Fact.out : GaugeActionCoordFormulas) hyperbolicPlaneProductMetric (openExterior R) (hyperbolicPlaneProductMetric_isSmoothPositiveOn R) g hg c hc).2.2.2 y hy
  have hu : star (g y) * g y = 1 := Unitary.star_mul_self_of_mem (hg.mem_unitary y hy)
  constructor
  · calc derivAlongReal g y = derivAlongReal g y * (star (g y) * g y) := by rw [hu, mul_one]
      _ = InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongReal g y * star (g y))) * g y := by rw [hT1, mul_assoc]
      _ = InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.adjointAction (g y) (potentialRe hyperbolicPlaneProductMetric c y) - potentialRe hyperbolicPlaneProductMetric (planarGaugeAction hyperbolicPlaneProductMetric g c) y) * g y := by
        rw [hAt, sub_sub_cancel]
      _ = _ := by
        rw [map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, sub_mul]
        congr 1
        rw [mul_assoc, hu, mul_one]
  · calc derivAlongImag g y = derivAlongImag g y * (star (g y) * g y) := by rw [hu, mul_one]
      _ = InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag g y * star (g y))) * g y := by rw [hT2, mul_assoc]
      _ = InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.adjointAction (g y) (potentialIm hyperbolicPlaneProductMetric c y) - potentialIm hyperbolicPlaneProductMetric (planarGaugeAction hyperbolicPlaneProductMetric g c) y) * g y := by
        rw [hAh, sub_sub_cancel]
      _ = _ := by
        rw [map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, sub_mul]
        congr 1
        rw [mul_assoc, hu, mul_one]

def reSmulRight : GaugeAmbientAlgebra 2 2 →L[ℝ] (ℂ →L[ℝ] GaugeAmbientAlgebra 2 2) := ContinuousLinearMap.smulRightL ℝ ℂ (GaugeAmbientAlgebra 2 2) Complex.reCLM
def imSmulRight : GaugeAmbientAlgebra 2 2 →L[ℝ] (ℂ →L[ℝ] GaugeAmbientAlgebra 2 2) := ContinuousLinearMap.smulRightL ℝ ℂ (GaugeAmbientAlgebra 2 2) Complex.imCLM

theorem fderiv_eq_reSmulRight_add_imSmulRight (f : ℂ → GaugeAmbientAlgebra 2 2) : fderiv ℝ f = (reSmulRight ∘ derivAlongReal f) + (imSmulRight ∘ derivAlongImag f) := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  simp [reSmulRight, imSmulRight, derivAlongReal, derivAlongImag]

theorem exists_iteratedFDerivNorm_succ_gauge_le_sum [Fact DiscSupInterpolationBounds] [Fact TransitionFunctionBounds] [Fact SeedReferenceProperties] [Fact InterpolatedMetricFamilyProperties] [Fact GaugeActionCoordFormulas]
    {R R' : ℝ} {c : ℂ → FieldSpace} {g : ℂ → GaugeAmbientAlgebra 2 2} (hRR : R < R') (hc : ContDiffOn ℝ ∞ c (openExterior R))
    (hg : IsSmoothUnitaryGauge (openExterior R) g) (hF : ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall R' 0 j C (c - hyperbolicProductSeed))
    (hF' : ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall R' 0 j C (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed)) (n : ℕ) :
    ∃ M, ∀ z : ℂ, R' + 1 / 4 ≤ ‖z‖ → iteratedFDerivNorm (n + 1) g z ≤
      M * ∑ k ∈ Finset.range (n + 1), (iteratedFDerivNorm k (c - hyperbolicProductSeed) z + iteratedFDerivNorm k (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z) := by
  have hu := contDiffOn_sub_hyperbolicProductSeed (R := R) hc
  have hu' := contDiffOn_gaugeAction_sub_hyperbolicProductSeed hc hg
  obtain ⟨Cg, hCg⟩ := exists_gauge_iteratedFDerivBoundedOn_succ hRR hc hg hF hF' n
  have hM0 : 0 ≤ ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L connectionCoordZeroProj‖ + ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L connectionCoordTwoProj‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨(‖reSmulRight‖ + ‖imSmulRight‖) * (2 * ((n + 1) * (2 ^ n * |Cg| * (‖InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L connectionCoordZeroProj‖ + ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L connectionCoordTwoProj‖)))),
    fun z hz => ?_⟩
  have hzU : z ∈ openExterior R := by show R < ‖z‖; linarith
  have hU := isOpen_openExterior R
  set M0 := ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L connectionCoordZeroProj‖ + ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L connectionCoordTwoProj‖ with hM0def
  set S := ∑ k ∈ Finset.range (n + 1), (iteratedFDerivNorm k (c - hyperbolicProductSeed) z + iteratedFDerivNorm k (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z) with hSdef
  have hS : ∀ k ≤ n, iteratedFDerivNorm k (c - hyperbolicProductSeed) z ≤ S ∧ iteratedFDerivNorm k (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z ≤ S := by
    intro k hk
    have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
    have h1 := Finset.single_le_sum (f := fun k => iteratedFDerivNorm k (c - hyperbolicProductSeed) z + iteratedFDerivNorm k (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) z)
      (fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) hmem
    exact ⟨le_trans (le_add_of_nonneg_right (norm_nonneg _)) h1,
      le_trans (le_add_of_nonneg_left (norm_nonneg _)) h1⟩
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have gB : ∀ i ≤ n, iteratedFDerivNorm i g z ≤ |Cg| := fun i hi => (hCg z hz i (by omega) z rfl).trans (le_abs_self _)
  have cB : ∀ (L : FieldSpace →L[ℝ] GaugeAlgebra) (w : ℂ → FieldSpace), ContDiffOn ℝ ∞ w (openExterior R) → ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L L‖ ≤ M0 →
      (∀ k ≤ n, iteratedFDerivNorm k w z ≤ S) → ContDiffOn ℝ ∞ (fun y => InfinitesimalGaugeAlgebra.toGaugeAlgebra (L (w y))) (openExterior R) ∧
        ∀ i ≤ n, iteratedFDerivNorm i (fun y => InfinitesimalGaugeAlgebra.toGaugeAlgebra (L (w y))) z ≤ M0 * S := by
    intro L w hw hL hwS
    refine ⟨(InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L L).contDiff.comp_contDiffOn hw, fun i hi => ?_⟩
    calc iteratedFDerivNorm i (fun y => InfinitesimalGaugeAlgebra.toGaugeAlgebra (L (w y))) z = iteratedFDerivNorm i ((InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L L) ∘ w) z := rfl
      _ ≤ ‖InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L L‖ * iteratedFDerivNorm i w z := iteratedFDerivNorm_comp_continuousLinearMap_le _ hU hw hzU i
      _ ≤ M0 * S := mul_le_mul hL (hwS i hi) (norm_nonneg _) hM0
  have part : ∀ (a a' d : ℂ → GaugeAmbientAlgebra 2 2), ContDiffOn ℝ ∞ a (openExterior R) → ContDiffOn ℝ ∞ a' (openExterior R) →
      (∀ i ≤ n, iteratedFDerivNorm i a z ≤ M0 * S) → (∀ i ≤ n, iteratedFDerivNorm i a' z ≤ M0 * S) →
      (∀ y ∈ openExterior R, d y = g y * a y - a' y * g y) →
      iteratedFDerivNorm n d z ≤ 2 * ((n + 1) * (2 ^ n * |Cg| * (M0 * S))) := by
    intro a a' d ha ha' haB ha'B hd
    have e : d =ᶠ[𝓝 z] (fun y => g y * a y) - (fun y => a' y * g y) := by
      filter_upwards [hU.mem_nhds hzU] with y hy
      exact hd y hy
    have h1 := ((hg.contDiffOn.mul ha).contDiffAt (hU.mem_nhds hzU)).of_le (natCast_le_top n)
    have h2 := ((ha'.mul hg.contDiffOn).contDiffAt (hU.mem_nhds hzU)).of_le (natCast_le_top n)
    show ‖iteratedFDeriv ℝ n d z‖ ≤ _
    rw [(e.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, iteratedFDeriv_sub_apply h1 h2]
    have b1 := iteratedFDerivNorm_mul_le hU hg.contDiffOn ha hzU n gB haB
    have b2 := iteratedFDerivNorm_mul_le hU ha' hg.contDiffOn hzU n ha'B gB
    have b3 := norm_sub_le (iteratedFDeriv ℝ n (fun y => g y * a y) z)
      (iteratedFDeriv ℝ n (fun y => a' y * g y) z)
    have : (n + 1 : ℝ) * (2 ^ n * (M0 * S) * |Cg|) = (n + 1) * (2 ^ n * |Cg| * (M0 * S)) := by ring
    linarith
  obtain ⟨tA, tB⟩ := cB connectionCoordZeroProj (c - hyperbolicProductSeed) hu (le_add_of_nonneg_right (norm_nonneg _)) (fun k hk => (hS k hk).1)
  obtain ⟨tA', tB'⟩ := cB connectionCoordZeroProj (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) hu' (le_add_of_nonneg_right (norm_nonneg _))
    (fun k hk => (hS k hk).2)
  obtain ⟨sA, sB⟩ := cB connectionCoordTwoProj (c - hyperbolicProductSeed) hu (le_add_of_nonneg_left (norm_nonneg _)) (fun k hk => (hS k hk).1)
  obtain ⟨sA', sB'⟩ := cB connectionCoordTwoProj (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed) hu' (le_add_of_nonneg_left (norm_nonneg _))
    (fun k hk => (hS k hk).2)
  have Dt := part _ _ (derivAlongReal g) tA tA' tB tB' (fun y hy => by
    have h := (derivAlong_gauge_eq_mul_potential_sub hc hg hy).1
    rw [potentialRe_eq_connectionCoordZeroProj_comp, potentialRe_eq_connectionCoordZeroProj_comp] at h
    exact h)
  have Dh := part _ _ (derivAlongImag g) sA sA' sB sB' (fun y hy => by
    have h := (derivAlong_gauge_eq_mul_potential_sub hc hg hy).2
    rw [potentialIm_eq_connectionCoordTwoProj_comp, potentialIm_eq_connectionCoordTwoProj_comp] at h
    exact h)
  have hdt : ContDiffOn ℝ ∞ (derivAlongReal g) (openExterior R) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hg.contDiffOn).2.clm_apply contDiffOn_const
  have hdh : ContDiffOn ℝ ∞ (derivAlongImag g) (openExterior R) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hg.contDiffOn).2.clm_apply contDiffOn_const
  have c1 := ((reSmulRight.contDiff.comp_contDiffOn hdt).contDiffAt (hU.mem_nhds hzU)).of_le (natCast_le_top n)
  have c2 := ((imSmulRight.contDiff.comp_contDiffOn hdh).contDiffAt (hU.mem_nhds hzU)).of_le (natCast_le_top n)
  show ‖iteratedFDeriv ℝ (n + 1) g z‖ ≤ _
  rw [← norm_iteratedFDeriv_fderiv, fderiv_eq_reSmulRight_add_imSmulRight, iteratedFDeriv_add_apply c1 c2]
  have e1 := iteratedFDerivNorm_comp_continuousLinearMap_le reSmulRight hU hdt hzU n
  have e2 := iteratedFDerivNorm_comp_continuousLinearMap_le imSmulRight hU hdh hzU n
  have e3 := norm_add_le (iteratedFDeriv ℝ n (reSmulRight ∘ derivAlongReal g) z) (iteratedFDeriv ℝ n (imSmulRight ∘ derivAlongImag g) z)
  have f1 := mul_le_mul_of_nonneg_left Dt (norm_nonneg reSmulRight)
  have f2 := mul_le_mul_of_nonneg_left Dh (norm_nonneg imSmulRight)
  have : (‖reSmulRight‖ + ‖imSmulRight‖) * (2 * ((n + 1) * (2 ^ n * |Cg| * M0))) * S =
    ‖reSmulRight‖ * (2 * ((n + 1) * (2 ^ n * |Cg| * (M0 * S)))) + ‖imSmulRight‖ * (2 * ((n + 1) * (2 ^ n * |Cg| * (M0 * S)))) := by ring
  linarith

end ExteriorGaugeRegularity
end MonopoleEquations
