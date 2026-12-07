import MonopoleEquations.APrioriEstimates.SmulByFunction
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ConformalDegreeInvariance

theorem isConformallyRescaledSolutionOn_iff {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} {A : GaugePotential 2 2} {Ψ : RealFourSpace → RepresentationSpace}
    (hA : ContDiffOn ℝ ∞ A U) (hΨ : ContDiffOn ℝ ∞ Ψ U) :
    bifundamentalDoubletFirstRep.IsConformallyRescaledSolutionOn firstRepCouplings f e U A Ψ ↔ ∀ x ∈ U, bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings e A Ψ x = 0 ∧
      bifundamentalDoubletFirstRep.chiralOperator e A Ψ x = (1 / 4 : ℝ) • ∑ k, e.directionalDeriv k f x • bifundamentalDoubletFirstRep.symbol k (Ψ x) := by
  constructor
  · intro h x hx
    exact ⟨by rw [QuaternionicRepresentation.curvatureResidual, h.fieldStrength_eq x hx, sub_self], h.chiralOperator_eq x hx⟩
  · intro h
    exact ⟨hA, hΨ, fun x hx => sub_eq_zero.1 (h x hx).1, fun x hx => (h x hx).2⟩

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem isPerturbedSolution_pinnedPerturbation_iff (S : ConformalStructureData B) (n : RepresentationSpace → RankTwoGaugeAlgebra) (c : Configuration 𝒜 2 2 RepresentationSpace) :
    S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 0 fun _ => 1) c ↔ S.metric.IsSmoothConfiguration c ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings (S.metric.frame a) (c.potential a) (c.matterField a) x = 0 ∧ bifundamentalDoubletFirstRep.chiralOperator (S.metric.frame a) (c.potential a) (c.matterField a) x =
        (1 / 4 : ℝ) • ∑ k, (S.metric.frame a).directionalDeriv k (𝒜.localize S.conformalFactor a) x • bifundamentalDoubletFirstRep.symbol k (c.matterField a x) := by
  unfold CompatibleMetric.IsPerturbedSolution
  refine and_congr Iff.rfl (forall_congr' fun a => forall₂_congr fun x _ => ?_)
  simp only [ConformalStructureData.pinnedPerturbation, equationRhs, curvatureEquationRhs, chiralEquationRhs, FiniteAtlas.localize, Function.comp_apply, Pi.zero_apply, sub_zero,
    zero_mul, zero_smul, add_zero, one_pow, sub_self]
  rw [(WithLp.toLp_injective 2).eq_iff, Prod.mk.injEq]
  exact and_congr (by rw [show (WithLp.toLp 2 fun _ : Fin 3 => (0 : RankTwoGaugeAlgebra)) = 0 from rfl]) Iff.rfl

theorem isPerturbedSolution_smulByFunction [Fact VariableCouplingIdentities] [Fact ExistsConformalCompatibleMetric] [Fact AtlasPropertiesHold] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {S₁ S₂ : ConformalStructureData B}
    (n : RepresentationSpace → RankTwoGaugeAlgebra) {u : X → ℝ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ p, 0 < u p)
    (he : ∀ a, S₂.metric.frame a = (S₁.metric.frame a).conformalRescale (𝒜.localize u a)) (hf₁ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S₁.conformalFactor)
    (hf₂ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S₂.conformalFactor)
    (hfu : ∀ p, Real.exp (S₁.conformalFactor p / 2) = Real.exp (S₂.conformalFactor p / 2) * u p) {c : Configuration 𝒜 2 2 RepresentationSpace}
    (hc : S₁.metric.IsPerturbedSolution firstRepCouplings 0 (S₁.pinnedPerturbation n 0 fun _ => 1) c) :
    S₂.metric.IsPerturbedSolution firstRepCouplings 0 (S₂.pinnedPerturbation n 0 fun _ => 1) (smulByFunction u c) := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (@Fact.out BifundamentalDoubletFirstRepIsQuaternionicUnitary _)
  rw [isPerturbedSolution_pinnedPerturbation_iff] at hc ⊢
  have hcfg := isSmoothConfiguration_smulByFunction hV hu hpos he hc.1
  refine ⟨hcfg, fun a => ?_⟩
  have hadm := (@Fact.out AtlasPropertiesHold _) 𝒜
  have VC := (@Fact.out VariableCouplingIdentities _)
  have h1 := (isConformallyRescaledSolutionOn_iff (hc.1.isConnection.smooth a) (hc.1.isSmoothSection.1 a)).2 (hc.2 a)
  rw [VC.isConformallyRescaledSolutionOn_iff hV (S₁.metric.frame_isSmoothOn a) (hadm.isSmooth_localize hf₁ a)] at h1
  refine (isConformallyRescaledSolutionOn_iff (hcfg.isConnection.smooth a) (hcfg.isSmoothSection.1 a)).1 ?_
  rw [VC.isConformallyRescaledSolutionOn_iff hV (S₂.metric.frame_isSmoothOn a) (hadm.isSmooth_localize hf₂ a), he a]
  have key : ∀ y, Real.exp (𝒜.localize S₂.conformalFactor a y / 2) * 𝒜.localize u a y = Real.exp (𝒜.localize S₁.conformalFactor a y / 2) :=
    fun y => (hfu _).symm
  have hE : ((S₁.metric.frame a).conformalRescale (𝒜.localize u a)).conformalRescale (fun y => Real.exp (𝒜.localize S₂.conformalFactor a y / 2)) =
      (S₁.metric.frame a).conformalRescale fun y => Real.exp (𝒜.localize S₁.conformalFactor a y / 2) := by
    funext y
    simp only [Frame.conformalRescale, smul_smul, key]
  have hA : (fun y => Real.exp (𝒜.localize S₂.conformalFactor a y / 2) • (smulByFunction u c).potential a y) =
      fun y => Real.exp (𝒜.localize S₁.conformalFactor a y / 2) • c.potential a y := by
    funext y
    simp only [smulByFunction, smul_smul, key]
  have hΦ : (fun y => Real.exp (𝒜.localize S₂.conformalFactor a y / 2) • (smulByFunction u c).matterField a y) =
      fun y => Real.exp (𝒜.localize S₁.conformalFactor a y / 2) • c.matterField a y := by
    funext y
    simp only [smulByFunction, smul_smul, key]
  rw [hE, hA, hΦ]
  exact h1

end
end ConformalDegreeInvariance
end MonopoleEquations
