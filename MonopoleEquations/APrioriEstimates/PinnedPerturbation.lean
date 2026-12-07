import MonopoleEquations.APrioriEstimates.PinnedPerturbationSmoothness
import MonopoleEquations.APrioriEstimates.PinnedSolutionOfPerturbedSolution
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations
open MonopoleEquations.PinnedPerturbation

theorem pinnedPerturbation_spec [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact AtlasPropertiesHold] [Fact TransitionGroupoidLaws] [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance]
    [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] [Fact NaturalUnderLocalIsometry] [Fact ParallelMapProperties] [Fact SelfDualCurrentIdentities]
    [Fact FibreAlgebraOperationsContinuousLinear] [Fact RepsHaveConjFactorLift] [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] : PinnedPerturbationAdmissible := by
  intro δ₀ n hT X _ _ _ _ _ _ _ 𝒜 B S Ω σ lam hSP hok hσ hlam _
  have hsm : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace × RepresentationSpace => (S z.1).pinnedPerturbation n (σ z.1) (lam z.1) a z.2.1 z.2.2)
      (univ ×ˢ 𝒜.chartTarget a ×ˢ univ) := by
    intro a
    have hρ : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => σ z.1 * 𝒜.localize (S z.1).cutoff a z.2) (univ ×ˢ 𝒜.chartTarget a) :=
      (hσ.comp contDiff_fst).contDiffOn.mul (contDiffOn_localize_of_contMDiff (F := fun s => (S s).cutoff) hSP.2.2.1 a)
    have := contDiffOn_equationRhs (e := fun s => (S s).metric.frame a) (f := fun s => 𝒜.localize (S s).conformalFactor a)
      (ρ := fun s y => σ s * 𝒜.localize (S s).cutoff a y) (lam := fun s => 𝒜.localize (lam s) a) ((finiteAtlas_properties 𝒜).isOpen_chartTarget a) hT.contDiff (hSP.1 a)
      (fun s x hx => ((S s).metric.frame_isSmoothOn a).isInvertible x hx) (contDiffOn_localize_of_contMDiff (F := fun s => (S s).conformalFactor) hSP.2.1 a) hρ
      (contDiffOn_localize_of_contMDiff (F := lam) hlam a)
    exact this
  have h1 : IsEquivariantPointwisePerturbation B (fun s => (S s).pinnedPerturbation n (σ s) (lam s)) :=
    ⟨⟨hsm, fun t a b x hx v => pinnedPerturbation_comp_transition hT (hok t) (σ t) (lam t) a b x hx v⟩,
      fun t a x _ g hg v => pinnedPerturbation_groupAction hT (S t) (σ t) (lam t) a x hg v⟩
  have h2 : ∀ s a x v, (S s).pinnedPerturbation n (σ s) (lam s) a x (bifundamentalSumConj v) =
      EquationFibre.chargeConj 0 bifundamentalSumConj ((S s).pinnedPerturbation n (σ s) (lam s) a x v) :=
    fun s a x v => pinnedPerturbation_chargeConj hT (S s) (σ s) (lam s) a x v
  have h3 : ∀ δ, IsGaugeInvariantC1Open (fun s => (S s).metric) {z | z.2 ∈ (S z.1).nearSeedDomain δ} := fun δ => isGaugeInvariantC1Open_nearSeedDomain hT hSP hok δ
  have h4 : IsGaugeInvariantC1Open (fun s => (S s).metric) {z | (S z.1).metric.IsSmoothConfiguration z.2} := isGaugeInvariantC1Open_setOf_isSmoothConfiguration _
  exact ⟨h1, h2, h3, h4, fun s Xp c O hO hX hs =>
    isPinnedSolutionOn_of_isPerturbedSolution (S s) (hok s) (σ s) (contMDiff_slice hlam s) Xp c O hO hX hs⟩

instance instFactPinnedPerturbationAdmissible
    [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact AtlasPropertiesHold] [Fact TransitionGroupoidLaws] [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance]
    [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] [Fact NaturalUnderLocalIsometry] [Fact ParallelMapProperties] [Fact SelfDualCurrentIdentities]
    [Fact FibreAlgebraOperationsContinuousLinear] [Fact RepsHaveConjFactorLift] [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] : Fact PinnedPerturbationAdmissible := ⟨pinnedPerturbation_spec⟩

end MonopoleEquations
