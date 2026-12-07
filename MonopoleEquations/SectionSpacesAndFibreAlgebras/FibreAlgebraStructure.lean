import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations

section
variable (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
abbrev EndColumnSpace := PiLp 2 (fun _ : Fin (Module.finrank ℝ W) => W)
def EndColumnSpace.columns : (W →L[ℝ] W) →L[ℝ] EndColumnSpace W := piLpCLM fun i => ContinuousLinearMap.apply ℝ W (stdOrthonormalBasis ℝ W i)
def EndColumnSpace.toContinuousLinearMap : EndColumnSpace W →L[ℝ] (W →L[ℝ] W) :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ W W (innerSL ℝ (stdOrthonormalBasis ℝ W i)) ∘L piLpProj W i
variable {W}
def EndColumnSpace.adjoint (c : EndColumnSpace W) : EndColumnSpace W := EndColumnSpace.columns W (LinearMap.toContinuousLinearMap (LinearMap.adjoint (EndColumnSpace.toContinuousLinearMap W c).toLinearMap))
def EndColumnSpace.conjugateBy (κ κ' : W →L[ℝ] W) : EndColumnSpace W →L[ℝ] EndColumnSpace W :=
  EndColumnSpace.columns W ∘L ContinuousLinearMap.mulLeftRight ℝ (W →L[ℝ] W) κ κ' ∘L EndColumnSpace.toContinuousLinearMap W
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
abbrev GaugeAmbientAlgebraL2 (r s : ℕ) := OrthogonalSum (QuaternionInnerProductSpace (Fin r)) (PiLp 2 fun _ : Fin s => ℂ)
def GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra (r s : ℕ) : GaugeAmbientAlgebraL2 r s ≃L[ℝ] GaugeAmbientAlgebra r s :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).trans
    ((PiLp.continuousLinearEquiv 2 ℝ _).prodCongr (PiLp.continuousLinearEquiv 2 ℝ _))
abbrev ConfigurationFibre (r s : ℕ) (V : Type) := OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V
abbrev EquationFibre (r s : ℕ) (V : Type) := OrthogonalSum (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) V
abbrev FibreAlgebraSum (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :=
  OrthogonalSum (OrthogonalSum (GaugeAmbientAlgebraL2 r s) (EndColumnSpace (InfinitesimalGaugeAlgebra r s))) (OrthogonalSum (EndColumnSpace V) (EndColumnSpace V))
def FibreAlgebra (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Type := FibreAlgebraSum r s V
instance instNormedAddCommGroupFibreAlgebra : NormedAddCommGroup (FibreAlgebra r s V) :=
  inferInstanceAs (NormedAddCommGroup (FibreAlgebraSum r s V))
instance instInnerProductSpaceRealFibreAlgebra : InnerProductSpace ℝ (FibreAlgebra r s V) :=
  inferInstanceAs (InnerProductSpace ℝ (FibreAlgebraSum r s V))
instance instFiniteDimensionalRealFibreAlgebra : FiniteDimensional ℝ (FibreAlgebra r s V) :=
  inferInstanceAs (FiniteDimensional ℝ (FibreAlgebraSum r s V))
namespace FibreAlgebra
def toFibreAlgebraSum (w : FibreAlgebra r s V) : FibreAlgebraSum r s V := w
def ofOrthogonalSum (w : FibreAlgebraSum r s V) : FibreAlgebra r s V := w
def mk (g : GaugeAmbientAlgebra r s) (a : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (p m : V →L[ℝ] V) : FibreAlgebra r s V :=
  ofOrthogonalSum (WithLp.toLp 2 (WithLp.toLp 2 ((GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm g, EndColumnSpace.columns _ a), WithLp.toLp 2 (EndColumnSpace.columns _ p, EndColumnSpace.columns _ m)))
def gaugePart (w : FibreAlgebra r s V) : GaugeAmbientAlgebra r s := GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s w.toFibreAlgebraSum.fst.fst
def adjointPart (w : FibreAlgebra r s V) : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s := EndColumnSpace.toContinuousLinearMap _ w.toFibreAlgebraSum.fst.snd
def positivePart (w : FibreAlgebra r s V) : V →L[ℝ] V := EndColumnSpace.toContinuousLinearMap _ w.toFibreAlgebraSum.snd.fst
def negativePart (w : FibreAlgebra r s V) : V →L[ℝ] V := EndColumnSpace.toContinuousLinearMap _ w.toFibreAlgebraSum.snd.snd
def mul (w w' : FibreAlgebra r s V) : FibreAlgebra r s V := mk (w.gaugePart * w'.gaugePart) (w.adjointPart * w'.adjointPart) (w.positivePart * w'.positivePart) (w.negativePart * w'.negativePart)
def star (w : FibreAlgebra r s V) : FibreAlgebra r s V :=
  ofOrthogonalSum (WithLp.toLp 2 (WithLp.toLp 2 ((GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm (Star.star w.gaugePart), EndColumnSpace.adjoint w.toFibreAlgebraSum.fst.snd),
    WithLp.toLp 2 (EndColumnSpace.adjoint w.toFibreAlgebraSum.snd.fst, EndColumnSpace.adjoint w.toFibreAlgebraSum.snd.snd)))
def actOnConfig (w : FibreAlgebra r s V) (u : ConfigurationFibre r s V) : ConfigurationFibre r s V := WithLp.toLp 2 (pullbackTensorMap 1 w.adjointPart u.fst, w.positivePart u.snd)
def actOnEquation (w : FibreAlgebra r s V) (y : EquationFibre r s V) : EquationFibre r s V := WithLp.toLp 2 (selfDualTensorMap 1 w.adjointPart y.fst, w.negativePart y.snd)
def negDerivMulStar (τ : CotangentTensor (FibreAlgebra r s V)) (w : FibreAlgebra r s V) : ConfigurationFibre r s V :=
  WithLp.toLp 2 (WithLp.toLp 2 fun i => -InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((τ i).gaugePart * Star.star w.gaugePart), 0)
end FibreAlgebra
namespace QuaternionicRepresentation
variable (P : QuaternionicRepresentation r s V)
def gaugeToFibreAlgebra (g : GaugeAmbientAlgebra r s) : FibreAlgebra r s V := FibreAlgebra.mk g (InfinitesimalGaugeAlgebra.adjointAction g) (P.groupAction g) (P.groupAction g)
def infinitesimalToFibreAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : FibreAlgebra r s V := FibreAlgebra.mk (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) (InfinitesimalGaugeAlgebra.bracket ξ) (P.infinitesimalAction ξ) (P.infinitesimalAction ξ)
def fibreAlgebraCovariantDeriv (e : Frame) (A : GaugePotential r s) (w : RealFourSpace → FibreAlgebra r s V) (x : RealFourSpace) : CotangentTensor (FibreAlgebra r s V) :=
  WithLp.toLp 2 fun i =>
    let J : FibreAlgebra r s V := FibreAlgebra.mk (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i)) (adjointConnection A x i) (P.positiveSpinorConnection e A x i) (P.negativeSpinorConnection e A x i)
    e.directionalDeriv i w x + (J.mul (w x) - (w x).mul J)
def equationQuadraticPart (c : GaugeFactor r s → ℝ) (u v : ConfigurationFibre r s V) : EquationFibre r s V :=
  WithLp.toLp 2 ((1 / 2 : ℝ) • selfDualComponents _ (antisymmetrize _ (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => InfinitesimalGaugeAlgebra.bracket (u.fst i) (v.fst j))) -
    P.scaledMomentMap c u.snd v.snd, ∑ i, P.symbol i (P.infinitesimalAction (u.fst i) v.snd))
def gaugeFixingQuadraticPart (u v : ConfigurationFibre r s V) : InfinitesimalGaugeAlgebra r s := -∑ i, InfinitesimalGaugeAlgebra.bracket (u.fst i) (v.fst i) - P.infinitesimalActionDual u.snd v.snd
end QuaternionicRepresentation

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V}
def TransitionCocycle.endomorphisms {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (κ : TransitionCocycle 𝒜 W) : TransitionCocycle 𝒜 (EndColumnSpace W) := fun a b x => EndColumnSpace.conjugateBy (κ a b x) (κ b a (𝒜.transition a b x))
namespace LiftedPrincipalBundle
variable (B : LiftedPrincipalBundle P 𝒜)
def cotangentTensorCocycle {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (κ : TransitionCocycle 𝒜 W) : TransitionCocycle 𝒜 (CotangentTensor W) :=
  fun a b x => pullbackTensorMap (SpinGaugeMonoid.frameChange (B.liftedTransition a b) x) (κ a b x)
def ambientAlgebraCocycle : TransitionCocycle 𝒜 (GaugeAmbientAlgebraL2 r s) := fun a b x => ((GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s).symm : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebraL2 r s) ∘L
  ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s) (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x) (star (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)) ∘L
    (GaugeAmbientAlgebraL2.equivGaugeAmbientAlgebra r s : GaugeAmbientAlgebraL2 r s →L[ℝ] GaugeAmbientAlgebra r s)
def configCocycle : TransitionCocycle 𝒜 (ConfigurationFibre r s V) := (B.cotangentTensorCocycle B.adjointCocycle).orthogonalSum B.positiveActionCocycle
def equationCocycle : TransitionCocycle 𝒜 (EquationFibre r s V) := (B.selfDualCocycle B.adjointCocycle).orthogonalSum B.negativeActionCocycle
def fibreAlgebraSumCocycle : TransitionCocycle 𝒜 (FibreAlgebraSum r s V) := (B.ambientAlgebraCocycle.orthogonalSum B.adjointCocycle.endomorphisms).orthogonalSum (B.positiveActionCocycle.endomorphisms.orthogonalSum B.negativeActionCocycle.endomorphisms)
def fibreAlgebraCocycle : TransitionCocycle 𝒜 (FibreAlgebra r s V) := B.fibreAlgebraSumCocycle
abbrev ScaledSystem := ScaledGaugeSystem B.configCocycle.smoothSections B.equationCocycle.smoothSections B.adjointCocycle.smoothSections B.fibreAlgebraCocycle.smoothSections (B.cotangentTensorCocycle B.fibreAlgebraCocycle).smoothSections
end LiftedPrincipalBundle

structure DeformationPath {P : QuaternionicRepresentation r s V} (B : LiftedPrincipalBundle P 𝒜) where
  metric : ℝ → CompatibleMetric B
  coupling : ℝ → GaugeFactor r s → ℝ
  perturbation : ℝ → 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))
  referencePotential : ℝ → Fin 𝒜.numCharts → GaugePotential r s
  isSmoothFamily_metric : CompatibleMetric.IsSmoothFamily metric
  contDiff_coupling : ContDiff ℝ ∞ coupling
  contDiffOn_perturbation : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => perturbation z.1 a z.2) (Set.univ ×ˢ 𝒜.chartTarget a)
  isSmoothSection_perturbation : ∀ t, (B.selfDualCocycle B.adjointCocycle).IsSmoothSection (perturbation t)
  adjointAction_perturbation_eq : ∀ t a x, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) (perturbation t a x) = perturbation t a x
  contDiffOn_referencePotential : ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => referencePotential z.1 a z.2) (Set.univ ×ˢ 𝒜.chartTarget a)
  isConnection_referencePotential : ∀ t, (metric t).IsConnection (referencePotential t)

namespace DeformationPath
variable {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B)
def configuration (t : ℝ) (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) : Configuration 𝒜 r s V :=
  ⟨fun a x => 𝒟.referencePotential t a x + (u a x).fst, fun a x => (u a x).snd⟩
def deformationOperator (t : ℝ) (u : 𝒜.LocalFamily (ConfigurationFibre r s V)) (a : Fin 𝒜.numCharts) (x : RealFourSpace) :=
  P.deformationOperator (𝒟.coupling t) ((𝒟.metric t).frame a) (𝒟.referencePotential t a) 0 (u a) x
structure IsGeometric (𝒮 : B.ScaledSystem) : Prop where
  configScale_isEquivalentToCoordinateNorm : IsEquivalentToCoordinateNorm 𝒮.configScale
  equationScale_isEquivalentToCoordinateNorm : IsEquivalentToCoordinateNorm 𝒮.equationScale
  infinitesimalScale_isEquivalent : IsEquivalentToCoordinateNorm 𝒮.infinitesimalScale
  algebraScale_isEquivalent : IsEquivalentToCoordinateNorm 𝒮.algebraScale
  formScale_isEquivalent : IsEquivalentToCoordinateNorm 𝒮.formScale
  one_apply : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 𝒮.one.1 a x = FibreAlgebra.mk 1 1 1 1
  mul_apply : ∀ g h a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.mul g h).1 a x = (g.1 a x).mul (h.1 a x)
  star_apply : ∀ g a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.star g).1 a x = (g.1 a x).star
  mem_gaugeGroup_iff : ∀ w, w ∈ 𝒮.gaugeGroup ↔ ∃ g, B.IsGaugeTransformation g ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = P.gaugeToFibreAlgebra (g a x)
  infinitesimalInclusion_apply : ∀ ξ a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.infinitesimalEmbedding ξ).1 a x = P.infinitesimalToFibreAlgebra (ξ.1 a x)
  infinitesimalGaugeProjection_apply : ∀ g a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.infinitesimalGaugeProjection g).1 a x = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g.1 a x).gaugePart
  configRep_apply : ∀ g u a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.configRep g u).1 a x = (g.1 a x).actOnConfig (u.1 a x)
  equationRep_apply : ∀ g u a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.equationRep g u).1 a x = (g.1 a x).actOnEquation (u.1 a x)
  adjointRep_apply : ∀ g u a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.infinitesimalGaugeRep g u).1 a x = (g.1 a x).adjointPart (u.1 a x)
  covDeriv_apply : ∀ t g a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.covDeriv t g).1 a x = P.fibreAlgebraCovariantDeriv ((𝒟.metric t).frame a) (𝒟.referencePotential t a) (g.1 a) x
  derivCoupling_apply : ∀ τ g a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.derivCoupling τ g).1 a x = FibreAlgebra.negDerivMulStar (τ.1 a x) (g.1 a x)
  gaugeMulConfig_apply : ∀ g u a, ∀ x ∈ 𝒜.chartTarget a, ∀ i, (𝒮.gaugeMulConfig g u).1 a x i = (g.1 a x).mul (P.infinitesimalToFibreAlgebra ((u.1 a x).fst i))
  configMulGauge_apply : ∀ u g a, ∀ x ∈ 𝒜.chartTarget a, ∀ i, (𝒮.configMulGauge u g).1 a x i = (P.infinitesimalToFibreAlgebra ((u.1 a x).fst i)).mul (g.1 a x)
  constantTerm_apply : ∀ t a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.constantTerm t).1 a x =
    WithLp.toLp 2 (selfDualFieldStrength ((𝒟.metric t).frame a) (𝒟.referencePotential t a) x - 𝒟.perturbation t a x, 0)
  linearTerm_apply : ∀ t u a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.linearTerm t u).1 a x =
    WithLp.toLp 2 ((𝒟.deformationOperator t u.1 a x).fst.snd, (𝒟.deformationOperator t u.1 a x).snd)
  quadraticTerm_apply : ∀ t u v a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.quadraticTerm t u v).1 a x = P.equationQuadraticPart (𝒟.coupling t) (u.1 a x) (v.1 a x)
  sliceBaseOperator_apply : ∀ t u a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.sliceBaseOperator t u).1 a x = (𝒟.deformationOperator t u.1 a x).fst.fst
  sliceCorrection_apply : ∀ u v a, ∀ x ∈ 𝒜.chartTarget a, (𝒮.sliceCorrection u v).1 a x = P.gaugeFixingQuadraticPart (u.1 a x) (v.1 a x)
end DeformationPath
end MonopoleEquations
