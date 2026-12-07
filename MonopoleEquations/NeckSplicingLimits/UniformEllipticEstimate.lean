import MonopoleEquations.NeckSplicingLimits.UniformEstimateHomogeneity
import MonopoleEquations.NeckSplicingLimits.SolutionFamilySubsequence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UniformL2Estimate
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem l2NormSq_and_projections_sq_le_uniformEstimateBound {B : LiftedPrincipalBundle P 𝒜} (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (hm : M.frameGeometry.IntegralProperties) (cf : Configuration 𝒜 r s V)
    (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) : M.l2NormSq (M.localDeformationOperator cf.potential u) ≤ uniformEstimateBound p M cf u ∧
    ∀ i, p.spinorWordProjection M cf u i ^ 2 ≤ uniformEstimateBound p M cf u ∧ p.formWordProjection M cf u i ^ 2 ≤ uniformEstimateBound p M cf u := by
  have hS : 0 ≤ ∑ i, (p.spinorWordProjection M cf u i ^ 2 + p.formWordProjection M cf u i ^ 2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hD := l2NormSq_nonneg M hm (M.localDeformationOperator cf.potential u)
  refine ⟨by unfold uniformEstimateBound; linarith, fun i => ?_⟩
  have hi := Finset.single_le_sum (f := fun i => p.spinorWordProjection M cf u i ^ 2 + p.formWordProjection M cf u i ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i)
  have h1 := sq_nonneg (p.spinorWordProjection M cf u i)
  have h2 := sq_nonneg (p.formWordProjection M cf u i)
  unfold uniformEstimateBound
  constructor <;> linarith

theorem exists_eventually_l2NormSq_le_mul_uniformEstimateBound [Fact UniformSurjectivity] [Fact IntegralPropertiesHold] {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B}
    (hS : StandingHypotheses 𝒟) {p : ThickeningChoice 𝒜 r s V} {ι : Type} {l : Ultrafilter ι} {k : ℕ} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords}
    {T : BubbleTree B p.numWords k} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ}
    {zv : Fin T.numVertices → ι → RealFourSpace} {lam : Fin T.numVertices → ι → ℝ} {gv : Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s} {κ₀ : ℝ}
    (H : LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ₀) :
    ∃ C : ℝ, ∀ᶠ n in (l : Filter ι), ∀ u ∈ B.positiveFieldCocycle.smoothSections,
      (𝒟.metric (z n).time).l2NormSq u ≤ C * uniformEstimateBound p (𝒟.metric (z n).time) (z n).configuration u := by
  have hm : ∀ t, (𝒟.metric t).frameGeometry.IntegralProperties := fun t => (@Fact.out IntegralPropertiesHold _) _
  by_contra hne
  have hbad : ∀ j : ℕ, ∀ᶠ n in (l : Filter ι), ∃ u ∈ B.positiveFieldCocycle.smoothSections,
      (j : ℝ) * uniformEstimateBound p (𝒟.metric (z n).time) (z n).configuration u < (𝒟.metric (z n).time).l2NormSq u := by
    intro j
    have h1 : ¬ ∀ᶠ n in (l : Filter ι), ∀ u ∈ B.positiveFieldCocycle.smoothSections,
        (𝒟.metric (z n).time).l2NormSq u ≤ (j : ℝ) * uniformEstimateBound p (𝒟.metric (z n).time) (z n).configuration u := fun h => hne ⟨j, h⟩
    rw [← Ultrafilter.eventually_not] at h1
    exact h1.mono fun n hn => by push Not at hn; exact hn
  classical
  let Bad : ι × ℕ → Prop := fun q => ∃ u ∈ B.positiveFieldCocycle.smoothSections,
    (q.2 : ℝ) * uniformEstimateBound p (𝒟.metric (z q.1).time) (z q.1).configuration u < (𝒟.metric (z q.1).time).l2NormSq u
  let U : ι × ℕ → 𝒜.LocalFamily (DeformationDomainFiber r s V) := fun q =>
    if h : Bad q then (√((𝒟.metric (z q.1).time).l2NormSq h.choose))⁻¹ • h.choose else 0
  have hgood : ∀ᶠ q in (prodHyperfilter l : Filter (ι × ℕ)), U q ∈ B.positiveFieldCocycle.smoothSections ∧ (𝒟.metric (z q.1).time).l2NormSq (U q) = 1 ∧
      uniformEstimateBound p (𝒟.metric (z q.1).time) (z q.1).configuration (U q) ≤ 1 / (q.2 : ℝ) := by
    have h1 : ∀ᶠ q in (prodHyperfilter l : Filter (ι × ℕ)), Bad q := eventually_prodHyperfilter_of_forall_eventually l fun j => hbad j
    have h2 : ∀ᶠ q in (prodHyperfilter l : Filter (ι × ℕ)), 1 ≤ q.2 := (tendsto_snd_prodHyperfilter_atTop l).eventually (eventually_ge_atTop 1)
    filter_upwards [h1, h2] with q hq hq2
    have hU : U q = (√((𝒟.metric (z q.1).time).l2NormSq hq.choose))⁻¹ • hq.choose := dif_pos hq
    obtain ⟨hmem, hlt⟩ := hq.choose_spec
    rw [hU]
    exact ⟨Submodule.smul_mem _ _ hmem, l2NormSq_eq_one_and_uniformEstimateBound_le_of_lt p _ (hm _) _ _ q.2 hq2 hlt⟩
  have hinv : Tendsto (fun q : ι × ℕ => 1 / (q.2 : ℝ)) (prodHyperfilter l) (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_snd_prodHyperfilter_atTop l)
  have hsq : Tendsto (fun q : ι × ℕ => √(1 / (q.2 : ℝ))) (prodHyperfilter l) (𝓝 0) := by
    simpa using hinv.sqrt
  have hz := (Fact.out : UniformSurjectivity) r s V X P 𝒜 B hB 𝒟 hS p κ₀ H.thickening_isAdmissible (ι × ℕ) (prodHyperfilter l)
    (fun _ => ⟨B, hB⟩) (fun q => z q.1) T.bundle T.configuration S (fun q => g q.1) m
    (boundedSolutionFamily_comp_tendsto H.isJetBoundedFamily (tendsto_fst_prodHyperfilter l)) (isSolutionFamilyLimit_comp_tendsto H.isSolutionFamilyLimit (tendsto_fst_prodHyperfilter l)) H.isBlockwiseSurjective U
    (hgood.mono fun q hq => ⟨hq.1, hq.2.1.le⟩) ?_ ?_
  · have h1 : Tendsto (fun q => (𝒟.metric (z q.1).time).l2NormSq (U q)) (prodHyperfilter l) (𝓝 1) :=
      tendsto_const_nhds.congr' (hgood.mono fun q hq => hq.2.1.symm)
    exact one_ne_zero (tendsto_nhds_unique h1 hz)
  · refine squeeze_zero' (Eventually.of_forall fun q => l2NormSq_nonneg _ (hm _) _)
      (hgood.mono fun q hq => ?_) hinv
    exact le_trans (l2NormSq_and_projections_sq_le_uniformEstimateBound p _ (hm _) _ _).1 hq.2.2
  · intro i
    constructor
    · refine squeeze_zero_norm' (hgood.mono fun q hq => ?_) hsq
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (le_trans ((l2NormSq_and_projections_sq_le_uniformEstimateBound p _ (hm _) _ (U q)).2 i).1 hq.2.2)
    · refine squeeze_zero_norm' (hgood.mono fun q hq => ?_) hsq
      rw [Real.norm_eq_abs]
      exact Real.abs_le_sqrt (le_trans ((l2NormSq_and_projections_sq_le_uniformEstimateBound p _ (hm _) _ (U q)).2 i).2 hq.2.2)

end UniformL2Estimate

theorem uniformEllipticEstimate_holds [Fact UniformSurjectivity] [Fact CovariantDerivL2Estimate] [Fact IntegralPropertiesHold] : UniformEllipticEstimate := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv κ₀ H
  obtain ⟨C1, hC1⟩ := UniformL2Estimate.exists_eventually_l2NormSq_le_mul_uniformEstimateBound hS H
  obtain ⟨C0, hC0⟩ := (Fact.out : CovariantDerivL2Estimate) r s V X P 𝒜 B 𝒟.metric hS.isAdmissible 𝒟.isSmoothFamily_metric κ₀
  refine ⟨(1 + |C0|) * max C1 0 + 1, ?_⟩
  filter_upwards [hC1, H.isJetBoundedFamily] with n hn hf
  intro u hu
  obtain ⟨hsol, ht, -, -, -, -, hfP, -⟩ := hf
  have hm : (𝒟.metric (z n).time).frameGeometry.IntegralProperties := (@Fact.out IntegralPropertiesHold _) _
  have hcov := hC0 (z n).time ht ⟨B, hB⟩ (z n).configuration.potential hsol.isSmoothConfiguration.isConnection hfP u hu.1
  have h1 := hn u hu
  have hN := UniformL2Estimate.l2NormSq_nonneg _ hm u
  have hR := UniformL2Estimate.uniformEstimateBound_nonneg p _ hm (z n).configuration u
  have hD := (UniformL2Estimate.l2NormSq_and_projections_sq_le_uniformEstimateBound p _ hm (z n).configuration u).1
  show (𝒟.metric (z n).time).l2NormSq u + (𝒟.metric (z n).time).l2NormSq ((𝒟.metric (z n).time).localCovariantDeriv (z n).configuration.potential u) ≤
    ((1 + |C0|) * max C1 0 + 1) * UniformL2Estimate.uniformEstimateBound p (𝒟.metric (z n).time) (z n).configuration u
  have h2 : (𝒟.metric (z n).time).l2NormSq u ≤ max C1 0 * UniformL2Estimate.uniformEstimateBound p (𝒟.metric (z n).time) (z n).configuration u :=
    h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)
  have h3 : C0 * (𝒟.metric (z n).time).l2NormSq u ≤ |C0| * (𝒟.metric (z n).time).l2NormSq u :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hN
  have h4 : (1 + |C0|) * (𝒟.metric (z n).time).l2NormSq u ≤
      (1 + |C0|) * (max C1 0 * UniformL2Estimate.uniformEstimateBound p (𝒟.metric (z n).time) (z n).configuration u) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

instance instFactUniformEstimate [Fact UniformSurjectivity] [Fact CovariantDerivL2Estimate] [Fact IntegralPropertiesHold] :
    Fact UniformEllipticEstimate := ⟨uniformEllipticEstimate_holds⟩

end MonopoleEquations
