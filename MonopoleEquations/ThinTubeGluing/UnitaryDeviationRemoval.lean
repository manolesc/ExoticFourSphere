import MonopoleEquations.ThinTubeGluing.SeedOrbitSliceDecomposition
import MonopoleEquations.ThinTubeGluing.NormalizedModelSolutions
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.BubblingCompactness.GaugeCovariance
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace UnitaryDeviationRemoval
open PlanarFieldEquations DeckPeriodicTubeSolutions

def tensorAdjointAction (g : GaugeAmbientAlgebra 2 2) (β : CotangentTensor RankTwoGaugeAlgebra) : CotangentTensor RankTwoGaugeAlgebra := WithLp.toLp 2 fun i => InfinitesimalGaugeAlgebra.adjointAction g (β i)

theorem adjointAction_adjointAction_star {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ : InfinitesimalGaugeAlgebra 2 2) : InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.adjointAction (star g) ξ) = ξ := by
  rw [← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul, Unitary.mul_star_self_of_mem hg, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl

theorem norm_positivePart_eq_one_of_mem_unitary {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) : ‖k.1‖ = 1 := by
  have h := congrArg Prod.fst (Unitary.star_mul_self_of_mem hk)
  simp only [Prod.fst_mul, Prod.fst_star, Prod.fst_one] at h
  rw [Quaternion.star_mul_self] at h
  have h2 : Quaternion.normSq k.1 = 1 := by have := congrArg QuaternionAlgebra.re h; simpa using this
  rw [Quaternion.normSq_eq_norm_mul_self] at h2
  nlinarith [norm_nonneg k.1]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem isOpen_chartTargetOver {O : Set X} (hO : IsOpen O) (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTargetOver O a) :=
  (𝒜.chart a).isOpen_inter_preimage_symm hO

def withoutUnitaryDeviation (δ₀ : ℝ) (c : Configuration 𝒜 2 2 RepresentationSpace) (α : Fin 𝒜.numCharts → GaugePotential 2 2) : Configuration 𝒜 2 2 RepresentationSpace :=
  ⟨fun a x => c.potential a x - tensorAdjointAction (sliceUnitary δ₀ (c.matterField a x)) (α a x), fun a x => orbitProjection δ₀ (c.matterField a x)⟩

theorem exists_local_gauge_of_isUnitaryGauge {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B) (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X)
    (α : Fin 𝒜.numCharts → GaugePotential 2 2) (φ : 𝒜.LocalFamily RepresentationSpace) (hU : S.IsUnitaryGaugeOver c O δ₀ α φ) (a : Fin 𝒜.numCharts) (y : RealFourSpace)
    (hy : y ∈ 𝒜.chartTargetOver O a) :
    ∃ r > 0, ∃ g : RealFourSpace → GaugeAmbientAlgebra 2 2, ball y r ⊆ 𝒜.chartTargetOver O a ∧ IsSmoothUnitaryOn g (ball y r) ∧ ∀ z ∈ ball y r,
      (withoutUnitaryDeviation δ₀ c α).matterField a z = bifundamentalDoubletFirstRep.groupAction (star (g z)) firstRepBasePointAtOne ∧
      (withoutUnitaryDeviation δ₀ c α).potential a z = c.potential a z - tensorAdjointAction (star (g z)) (α a z) ∧
      gaugeTransform (S.metric.frame a) g (c.potential a) z = seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) z + α a z ∧
      bifundamentalDoubletFirstRep.groupAction (g z) (c.matterField a z) = firstRepBasePointAtOne + φ a z := by
  obtain ⟨r, hr, g, hb, hgU, hg⟩ := hU.isLocallyGaugeEquivalent a y hy
  refine ⟨r, hr, g, hb, hgU, fun z hz => ?_⟩
  have h1 := (hg z hz).1
  have h2 := (hg z hz).2
  simp only [LocalConfiguration.applyGaugeTransform, LocalConfiguration.restrict, CompatibleMetric.localConfiguration] at h1 h2
  have hu := hgU.mem_unitary z hz
  have hcz : c.matterField a z = bifundamentalDoubletFirstRep.groupAction (star (g z)) (firstRepBasePointAtOne + φ a z) := by rw [← h2, groupAction_star_groupAction hu]
  have hsl : φ a z ∈ normalSlice := (hU.isUnitaryGauge a).mem_normalSlice z (hb hz)
  have hlt : ‖φ a z‖ < δ₀ := (hU.norm_lt_and_norm_eq_distSeedOrbit a z (hb hz)).1
  obtain ⟨e1, e2, -⟩ := orbitProjection_groupAction_add_slice hT (Unitary.star_mem hu) hsl hlt
  refine ⟨?_, ?_, h1, h2⟩
  · show orbitProjection δ₀ (c.matterField a z) = _
    rw [hcz, e1]
  · show c.potential a z - tensorAdjointAction (sliceUnitary δ₀ (c.matterField a z)) (α a z) = _
    rw [hcz]
    simp only [tensorAdjointAction, e2]
end

theorem starModule_quaternion : StarModule ℝ ℍ := ⟨fun r a => by ext <;> simp⟩
attribute [local instance] starModule_quaternion

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem contDiffOn_star {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {U : Set RealFourSpace} (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (fun z => star (g z)) U :=
  (starL' ℝ : GaugeAmbientAlgebra 2 2 ≃L[ℝ] GaugeAmbientAlgebra 2 2).contDiff.comp_contDiffOn hg

theorem contDiffOn_tensorAdjointAction {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {β : GaugePotential 2 2} {U : Set RealFourSpace} (hg : ContDiffOn ℝ ∞ g U) (hβ : ContDiffOn ℝ ∞ β U) :
    ContDiffOn ℝ ∞ (fun z => tensorAdjointAction (g z) (β z)) U := by
  refine contDiffOn_piLp' 2 fun i => ?_
  exact (InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp_contDiffOn hg).clm_apply ((contDiffOn_piLp 2).1 hβ i)

theorem gaugeTransform_withoutUnitaryDeviation_eq_seed {δ₀ : ℝ} {S : ConformalStructureData B} {c : Configuration 𝒜 2 2 RepresentationSpace} {α : Fin 𝒜.numCharts → GaugePotential 2 2} {a : Fin 𝒜.numCharts}
    {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {z : RealFourSpace} (hu : g z ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hA : (withoutUnitaryDeviation δ₀ c α).potential a z = c.potential a z - tensorAdjointAction (star (g z)) (α a z))
    (hg : gaugeTransform (S.metric.frame a) g (c.potential a) z = seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) z + α a z) :
    gaugeTransform (S.metric.frame a) g ((withoutUnitaryDeviation δ₀ c α).potential a) z = seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) z := by
  refine PiLp.ext fun i => ?_
  have key := congrArg (fun w : CotangentTensor RankTwoGaugeAlgebra => w i) hg
  simp only [gaugeTransform, PiLp.add_apply] at key ⊢
  rw [hA]
  simp only [PiLp.sub_apply, tensorAdjointAction, map_sub, adjointAction_adjointAction_star hu]
  rw [sub_right_comm, key]
  abel

theorem withoutUnitaryDeviation_isLocallyGaugeEquivalent {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B) (c : Configuration 𝒜 2 2 RepresentationSpace) (hc : S.metric.IsSmoothConfiguration c)
    (O : Set X) (hO : IsOpen O) (α : Fin 𝒜.numCharts → GaugePotential 2 2) (φ : 𝒜.LocalFamily RepresentationSpace) (hU : S.IsUnitaryGaugeOver c O δ₀ α φ) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ ((withoutUnitaryDeviation δ₀ c α).potential a) (𝒜.chartTargetOver O a) ∧ ContDiffOn ℝ ∞ ((withoutUnitaryDeviation δ₀ c α).matterField a) (𝒜.chartTargetOver O a) ∧
    ((S.metric.localConfiguration (withoutUnitaryDeviation δ₀ c α) a).restrict (𝒜.chartTargetOver O a)).IsLocallyGaugeEquivalent (seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a)) fun _ => firstRepBasePointAtOne := by
  refine ⟨contDiffOn_of_locally_contDiffOn fun y hy => ?_, contDiffOn_of_locally_contDiffOn fun y hy => ?_,
    fun y hy => ?_⟩
  · obtain ⟨r, hr, g, hb, hgU, h⟩ := exists_local_gauge_of_isUnitaryGauge hT S c O α φ hU a y hy
    refine ⟨ball y r, isOpen_ball, mem_ball_self hr, ?_⟩
    have hs : ContDiffOn ℝ ∞ (fun z => c.potential a z - tensorAdjointAction (star (g z)) (α a z)) (ball y r) :=
      ((hc.isConnection.smooth a).mono (hb.trans inter_subset_left)).sub
        (contDiffOn_tensorAdjointAction (contDiffOn_star hgU.contDiffOn) ((hU.isUnitaryGauge a).contDiffOn_potential.mono hb))
    exact (hs.mono inter_subset_right).congr fun z hz => (h z hz.2).2.1
  · obtain ⟨r, hr, g, hb, hgU, h⟩ := exists_local_gauge_of_isUnitaryGauge hT S c O α φ hU a y hy
    refine ⟨ball y r, isOpen_ball, mem_ball_self hr, ?_⟩
    have hs : ContDiffOn ℝ ∞ (fun z => bifundamentalDoubletFirstRep.groupAction (star (g z)) firstRepBasePointAtOne) (ball y r) :=
      (bifundamentalDoubletFirstRep_isQuaternionicUnitary.contDiff_groupAction.comp_contDiffOn (contDiffOn_star hgU.contDiffOn)).clm_apply contDiffOn_const
    exact (hs.mono inter_subset_right).congr fun z hz => (h z hz.2).1
  · obtain ⟨r, hr, g, hb, hgU, h⟩ := exists_local_gauge_of_isUnitaryGauge hT S c O α φ hU a y hy
    refine ⟨r, hr, g, hb, hgU, fun z hz => ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := h z hz
    have hu := hgU.mem_unitary z hz
    simp only [LocalConfiguration.applyGaugeTransform, LocalConfiguration.restrict, CompatibleMetric.localConfiguration]
    refine ⟨gaugeTransform_withoutUnitaryDeviation_eq_seed hu h2 h3, ?_⟩
    rw [h1, groupAction_groupAction_star hu]
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem chartTargetOver_mono {O O' : Set X} (h : O' ⊆ O) (a : Fin 𝒜.numCharts) : 𝒜.chartTargetOver O' a ⊆ 𝒜.chartTargetOver O a :=
  fun _ hx => ⟨hx.1, h hx.2⟩

theorem cotangentTensorMap_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (β : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O κ β i = ∑ j, O (EuclideanSpace.single i 1) j • κ (β j) := by
  simp [pullbackTensorMap, piLpCLM_apply, piLpProj_apply]

theorem transitionPotential_sub (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid 2 2) (A₁ A₂ : GaugePotential 2 2) (x : RealFourSpace) :
    transitionPotential e ψ k (fun z => A₁ z - A₂ z) x = transitionPotential e ψ k A₁ x -
      WithLp.toLp 2 fun i => InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x) (pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (ContinuousLinearMap.id ℝ _) (A₂ (ψ x)) i) := by
  refine PiLp.ext fun i => ?_
  simp only [transitionPotential, gaugeTransform, pullbackPotential, map_sub, PiLp.sub_apply]
  abel

theorem transition_mem_chartTargetOver {O : Set X} {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hov : x ∈ 𝒜.overlap a b) (hx : x ∈ 𝒜.chartTargetOver O a) :
    𝒜.transition a b x ∈ 𝒜.chartTargetOver O b := by
  refine ⟨(𝒜.chart b).map_source hov.2, ?_⟩
  show (𝒜.chart b).symm (𝒜.chart b ((𝒜.chart a).symm x)) ∈ O
  rw [(𝒜.chart b).left_inv hov.2]
  exact hx.2

theorem withoutUnitaryDeviation_transition_compat {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B) (Ω : Set X) (hok : S.Admissible Ω)
    (c : Configuration 𝒜 2 2 RepresentationSpace) (hc : S.metric.IsSmoothConfiguration c) (O : Set X) (hOΩ : O ⊆ Ω) (α : Fin 𝒜.numCharts → GaugePotential 2 2) (φ : 𝒜.LocalFamily RepresentationSpace)
    (hU : S.IsUnitaryGaugeOver c O δ₀ α φ) (hN : ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, distSeedOrbit (c.matterField a x) < δ₀) (a b : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a) :
    (withoutUnitaryDeviation δ₀ c α).potential a x = transitionPotential (S.metric.frame a) (𝒜.transition a b) (B.liftedTransition a b) ((withoutUnitaryDeviation δ₀ c α).potential b) x ∧
    (withoutUnitaryDeviation δ₀ c α).matterField a x = bifundamentalDoubletFirstRep.positiveAction (B.liftedTransition a b x) ((withoutUnitaryDeviation δ₀ c α).matterField b (𝒜.transition a b x)) := by
  obtain ⟨hov, hxO⟩ := hx
  have hyO := transition_mem_chartTargetOver hov hxO
  set y := 𝒜.transition a b x with hy
  set k := B.liftedTransition a b x with hk
  have hku : k ∈ unitary (SpinGaugeMonoid 2 2) := B.liftedTransition_mem_unitary a b x hov
  have hp : ‖k.1‖ = 1 := norm_positivePart_eq_one_of_mem_unitary hku
  have hNI : NormalizesImagI k.1 := hok.normalizesImagIOn a b x ⟨hov, chartTargetOver_mono hOΩ a hxO⟩
  have hd : k.2.2 = diagonalGaugePart k.1 := by
    have := hok.hasDiagonalTransitions a b x hov
    rw [← hk] at this
    rw [this]; rfl
  have hact : ∀ v, bifundamentalDoubletFirstRep.positiveAction k v = bifundamentalDoubletFirstRep.quaternionMul k.1 (bifundamentalDoubletFirstRep.groupAction (diagonalGaugePart k.1) v) := by
    intro v; simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, hd]
  have hΦ : c.matterField a x = bifundamentalDoubletFirstRep.positiveAction k (c.matterField b y) := hc.isSmoothSection.2 a b x hov
  obtain ⟨hgu, φb, hφb, hnb, -, hb⟩ := sliceUnitary_spec hT (hN b y hyO)
  set gb := sliceUnitary δ₀ (c.matterField b y)
  obtain ⟨m1, m2, m3⟩ := quaternionMul_groupAction_diagonalGaugePart hT hp hNI gb hφb
  have hmu : diagonalGaugePart k.1 * gb * star (diagonalGaugePart k.1) ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (diagonalGaugePart_mem_unitary hp) hgu) (Unitary.star_mem (diagonalGaugePart_mem_unitary hp))
  have hca : c.matterField a x = bifundamentalDoubletFirstRep.groupAction (diagonalGaugePart k.1 * gb * star (diagonalGaugePart k.1)) (firstRepBasePointAtOne + bifundamentalDoubletFirstRep.quaternionMul k.1 (bifundamentalDoubletFirstRep.groupAction (diagonalGaugePart k.1) φb)) := by
    rw [hΦ, hact, hb, ← groupAction_mul_apply, m1]
  obtain ⟨e1, e2, -⟩ := orbitProjection_groupAction_add_slice hT hmu m2 (m3 ▸ hnb)
  obtain ⟨n1, -, -⟩ := quaternionMul_groupAction_diagonalGaugePart hT hp hNI gb (φ := 0) (by intro ξ; simp)
  refine ⟨?_, ?_⟩
  · show c.potential a x - tensorAdjointAction (sliceUnitary δ₀ (c.matterField a x)) (α a x) = transitionPotential (S.metric.frame a) (𝒜.transition a b) (B.liftedTransition a b)
      (fun z => c.potential b z - tensorAdjointAction (sliceUnitary δ₀ (c.matterField b z)) (α b z)) x
    rw [transitionPotential_sub, ← hc.isConnection.eq_transitionPotential a b x hov, (hU.apply_eq_cocycle_apply_transition a b x ⟨hov, hxO⟩).2]
    congr 1
    refine PiLp.ext fun i => ?_
    simp only [tensorAdjointAction, cotangentTensorMap_apply, map_sum, map_smul, LiftedPrincipalBundle.adjointCocycle, SpinGaugeMonoid.gaugePart, ContinuousLinearMap.id_apply]
    rw [hca, e2]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← hk, hd, ← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul, ← ContinuousLinearMap.mul_apply, ← InfinitesimalGaugeAlgebra.adjointAction_mul,
      mul_assoc, mul_assoc, Unitary.star_mul_self_of_mem (diagonalGaugePart_mem_unitary hp), mul_one]
  · show orbitProjection δ₀ (c.matterField a x) = bifundamentalDoubletFirstRep.positiveAction k (orbitProjection δ₀ (c.matterField b y))
    rw [hca, e1, hact, hb, (orbitProjection_groupAction_add_slice hT hgu hφb hnb).1]
    have := n1
    simp only [add_zero, map_zero] at this
    rw [← groupAction_mul_apply, this]

theorem isUnitaryGaugeOver_withoutUnitaryDeviation {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) (S : ConformalStructureData B) (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X)
    (α : Fin 𝒜.numCharts → GaugePotential 2 2) {δc : ℝ} (hδ : δc ≤ δ₀) (hN : S.IsNearSeedOrbit c O δc) : IsUnitaryGaugeOver (withoutUnitaryDeviation δ₀ c α) c O δc := by
  intro a x hx
  obtain ⟨hgu, φ, hφ, -, hφd, e⟩ := sliceUnitary_spec hT ((hN a x hx).trans_le hδ)
  have hn : ‖φ‖ < δ₀ := hφd ▸ ((hN a x hx).trans_le hδ)
  have hpr : (withoutUnitaryDeviation δ₀ c α).matterField a x = bifundamentalDoubletFirstRep.groupAction (sliceUnitary δ₀ (c.matterField a x)) firstRepBasePointAtOne := by
    show orbitProjection δ₀ (c.matterField a x) = _
    conv_lhs => rw [e]
    rw [(orbitProjection_groupAction_add_slice hT hgu hφ hn).1]
  have hdiff : c.matterField a x - (withoutUnitaryDeviation δ₀ c α).matterField a x = bifundamentalDoubletFirstRep.groupAction (sliceUnitary δ₀ (c.matterField a x)) φ := by
    rw [hpr, sub_eq_iff_eq_add']
    have e' := e
    rw [map_add] at e'
    exact e'
  refine ⟨fun ξ => ?_, ?_⟩
  · rw [hdiff, hpr]
    have h1 := congrArg (fun L => L firstRepBasePointAtOne) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul_infinitesimalAction hgu (InfinitesimalGaugeAlgebra.adjointAction (star (sliceUnitary δ₀ (c.matterField a x))) ξ))
    simp only [ContinuousLinearMap.mul_apply, adjointAction_adjointAction_star hgu] at h1
    rw [← h1, bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_groupAction_groupAction hgu]
    exact hφ _
  · rw [hdiff, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hgu, hφd]
    exact (hN a x hx).le

theorem exists_isLocallySeedEquivalent_isUnitaryGaugeOver [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
    [Fact GlobalUnitaryGaugePatching] {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n)
    (S : ConformalStructureData B) (Ω : Set X) (hok : S.Admissible Ω) (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X) (hc : S.metric.IsSmoothConfiguration c)
    (hO : IsOpen O) (hOΩ : O ⊆ Ω) {δc : ℝ} (hδ : δc ≤ δ₀) (hN : S.IsNearSeedOrbit c O δc) :
    ∃ c₀ : Configuration 𝒜 2 2 RepresentationSpace, S.IsLocallySeedEquivalent O c₀ ∧ IsUnitaryGaugeOver c₀ c O δc ∧
      ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, c₀.matterField a x = orbitProjection δ₀ (c.matterField a x) := by
  have hN0 : S.IsNearSeedOrbit c O δ₀ := fun a x hx => (hN a x hx).trans_le hδ
  obtain ⟨α, φ, hU, -, -⟩ := (Fact.out : GlobalUnitaryGaugePatching) δ₀ n hT X 𝒜 B S Ω hok c O hc hO hOΩ hN0
  refine ⟨withoutUnitaryDeviation δ₀ c α, ⟨⟨fun a => (withoutUnitaryDeviation_isLocallyGaugeEquivalent hT S c hc O hO α φ hU a).1, fun a => (withoutUnitaryDeviation_isLocallyGaugeEquivalent hT S c hc O hO α φ hU a).2.1,
    fun a b x hx => withoutUnitaryDeviation_transition_compat hT S Ω hok c hc O hOΩ α φ hU hN0 a b x hx⟩,
    fun a => (withoutUnitaryDeviation_isLocallyGaugeEquivalent hT S c hc O hO α φ hU a).2.2⟩, isUnitaryGaugeOver_withoutUnitaryDeviation hT S c O α hδ hN, fun a x _ => rfl⟩

theorem isLocallySeedEquivalent_mono {S : ConformalStructureData B} {O O' : Set X} {c₀ : Configuration 𝒜 2 2 RepresentationSpace} (h : S.IsLocallySeedEquivalent O c₀) (hO' : IsOpen O')
    (hs : O' ⊆ O) : S.IsLocallySeedEquivalent O' c₀ := by
  refine ⟨⟨fun a => (h.isConfigurationOver.contDiffOn_potential a).mono (chartTargetOver_mono hs a), fun a => (h.isConfigurationOver.contDiffOn_matterField a).mono (chartTargetOver_mono hs a),
    fun a b x hx => h.isConfigurationOver.eq_transition_on_overlap a b x ⟨hx.1, chartTargetOver_mono hs a hx.2⟩⟩, fun a y hy => ?_⟩
  obtain ⟨r, hr, g, hb, hgU, hg⟩ := h.locallyGaugeEquivalent_seed a y (chartTargetOver_mono hs a hy)
  obtain ⟨r', hr', hb'⟩ := Metric.isOpen_iff.1 (isOpen_chartTargetOver hO' a) y hy
  refine ⟨min r r', lt_min hr hr', g, (ball_subset_ball (min_le_right _ _)).trans hb',
    ⟨hgU.contDiffOn.mono (ball_subset_ball (min_le_left _ _)), fun z hz => hgU.mem_unitary z (ball_subset_ball (min_le_left _ _) hz)⟩,
    fun z hz => ?_⟩
  have := hg z (ball_subset_ball (min_le_left _ _) hz)
  simpa [LocalConfiguration.applyGaugeTransform, LocalConfiguration.restrict, CompatibleMetric.localConfiguration] using this

theorem isUnitaryGaugeOver_mono {c₀ c : Configuration 𝒜 2 2 RepresentationSpace} {O O' : Set X} {δ : ℝ} (h : IsUnitaryGaugeOver c₀ c O δ) (hs : O' ⊆ O) :
    IsUnitaryGaugeOver c₀ c O' δ := fun a x hx => h a x (chartTargetOver_mono hs a hx)
end

end UnitaryDeviationRemoval
end MonopoleEquations
