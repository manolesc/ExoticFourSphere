import MonopoleEquations.SectionSpacesAndFibreAlgebras.GaugeGroupAndDeformationHypotheses
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraGaugeDerivative
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraCompletedLevel
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace FibreAlgebraGaugeEmbedding

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem negDerivMulStar_fst (τ : CotangentTensor (FibreAlgebra r s V)) (w : FibreAlgebra r s V) (i : Fin 4) :
    (FibreAlgebra.negDerivMulStar τ w).fst i = -InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((τ i).gaugePart * star w.gaugePart) := rfl

theorem actOnConfig_fst (w : FibreAlgebra r s V) (u : ConfigurationFibre r s V) (i : Fin 4) : (w.actOnConfig u).fst i = w.adjointPart (u.fst i) := by
  simp [FibreAlgebra.actOnConfig, pullbackTensorMap, PiLp.single_apply]

end FibreAlgebraGaugeEmbedding

open FibreAlgebraGaugeEmbedding in
theorem covDerivGaugeEstimate [Fact LocalOperatorsExist] [Fact OperatorsSmoothAlongPath] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] [Fact BundleCocyclesOrthogonal] [Fact CoordinateScaleDifferentialBounds]
    [Fact ExistsAdaptedMollifier] [Fact ExistsCoordinateScale] [Fact CoordinateScaleCompactInjective] [Fact StrongRegularityOfMollifiers] [Fact ContinuousExtensionProperties] : CovDerivGaugeEstimate := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 hG
  obtain ⟨-, -, -, hA, hT, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have hL : FibreAlgebraOperationsContinuousLinear := Fact.out
  have hW : FibreAlgebraGaugeGroupProperties := Fact.out
  have hD : CoordinateScaleDifferentialBounds := Fact.out
  have hpath := (Fact.out : OperatorsSmoothAlongPath) X 𝒜 r s V P hP B 𝒟 𝒮 hG
  have hdir : ∀ t, IsAnticommutingSymbolOp (𝒟.metric t).frameGeometry (𝒮.covDeriv t) := fun t => (hpath.2.2.2.2 t).1
  refine ⟨?_, ?_, ?_⟩
  · intro t w hw u
    obtain ⟨g, hgG, hwg⟩ := (hG.mem_gaugeGroup_iff w).1 hw
    apply ((Fact.out : LocalOperatorsExist) X 𝒜 (CotangentTensor (FibreAlgebra r s V)) (B.cotangentTensorCocycle B.fibreAlgebraCocycle) hT (CotangentTensor (FibreAlgebra r s V)) (B.cotangentTensorCocycle B.fibreAlgebraCocycle) hT).1
    intro a x hx
    have hU : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
    apply PiLp.ext
    intro i
    obtain ⟨η, hη⟩ := exists_covDeriv_gaugeToFibreAlgebra_eq_mul hL hP hW hU (hgG.smooth a) (hgG.mem_unitary a) (hwg a) ((𝒟.metric t).frame a)
      (𝒟.referencePotential t a) hx i
    have e1 : (𝒮.covDeriv t w).1 a x i = (P.infinitesimalToFibreAlgebra η).mul (P.gaugeToFibreAlgebra (g a x)) := by
      rw [hG.covDeriv_apply t w a x hx]; exact hη
    have e2 : ((𝒮.gaugeMulConfig w u - 𝒮.configMulGauge (𝒮.gaugeAction t w u) w).1 a x) i =
        (𝒮.gaugeMulConfig w u).1 a x i - (𝒮.configMulGauge (𝒮.gaugeAction t w u) w).1 a x i := rfl
    have e3 : (𝒮.gaugeMulConfig w u).1 a x i = (P.gaugeToFibreAlgebra (g a x)).mul (P.infinitesimalToFibreAlgebra ((u.1 a x).fst i)) := by
      rw [hG.gaugeMulConfig_apply w u a x hx i, hwg a x hx]
    have e4 : ((𝒮.gaugeAction t w u).1 a x).fst i = (P.gaugeToFibreAlgebra (g a x)).adjointPart ((u.1 a x).fst i) +
        -InfinitesimalGaugeAlgebra.ofGaugeAlgebra (((P.infinitesimalToFibreAlgebra η).mul (P.gaugeToFibreAlgebra (g a x))).gaugePart * star (P.gaugeToFibreAlgebra (g a x)).gaugePart) := by
      have h1 : ((𝒮.gaugeAction t w u).1 a x).fst i =
          ((𝒮.configRep w u).1 a x).fst i + ((𝒮.derivCoupling (𝒮.covDeriv t w) w).1 a x).fst i := rfl
      rw [h1, hG.configRep_apply w u a x hx, hG.derivCoupling_apply _ w a x hx, hwg a x hx, actOnConfig_fst, negDerivMulStar_fst, e1]
    have e5 : (𝒮.configMulGauge (𝒮.gaugeAction t w u) w).1 a x i =
        (P.infinitesimalToFibreAlgebra (((𝒮.gaugeAction t w u).1 a x).fst i)).mul (P.gaugeToFibreAlgebra (g a x)) := by
      rw [hG.configMulGauge_apply _ w a x hx i, hwg a x hx]
    show (𝒮.covDeriv t w).1 a x i = ((𝒮.gaugeMulConfig w u - 𝒮.configMulGauge (𝒮.gaugeAction t w u) w).1 a x) i
    rw [e1, e2, e3, e5, e4]
    exact infinitesimal_mul_gauge_eq_gauge_mul_sub hL hP hW (hgG.mem_unitary a x hx) η _
  · intro t k
    exact ((hD X 𝒜 (FibreAlgebra r s V) B.fibreAlgebraCocycle hA (CotangentTensor (FibreAlgebra r s V)) (B.cotangentTensorCocycle B.fibreAlgebraCocycle) hT 𝒮.algebraScale 𝒮.formScale hG.algebraScale_isEquivalent hG.formScale_isEquivalent (𝒮.covDeriv t) k).2.2 _ (hdir t)).2
  · intro t
    have hE : ExistsCoordinateScale := Fact.out
    obtain ⟨τA, cA, lA⟩ := (hE X 𝒜 (FibreAlgebra r s V) B.fibreAlgebraCocycle hA).1 (𝒟.metric t).frameGeometry
    obtain ⟨τT, cT, lT⟩ := (hE X 𝒜 (CotangentTensor (FibreAlgebra r s V)) (B.cotangentTensorCocycle B.fibreAlgebraCocycle) hT).1 (𝒟.metric t).frameGeometry
    have eA := (hE X 𝒜 (FibreAlgebra r s V) B.fibreAlgebraCocycle hA).2 _ _ hG.algebraScale_isEquivalent cA
    have eT := (hE X 𝒜 (CotangentTensor (FibreAlgebra r s V)) (B.cotangentTensorCocycle B.fibreAlgebraCocycle) hT).2 _ _ hG.formScale_isEquivalent cT
    have hdi : IsFirstOrderDiffOp (𝒮.covDeriv t) :=
      ((hD X 𝒜 (FibreAlgebra r s V) B.fibreAlgebraCocycle hA (CotangentTensor (FibreAlgebra r s V)) (B.cotangentTensorCocycle B.fibreAlgebraCocycle) hT 𝒮.algebraScale 𝒮.formScale hG.algebraScale_isEquivalent hG.formScale_isEquivalent (𝒮.covDeriv t) 0).2.2 _ (hdir t)).1
    have bσ : ∀ k, 𝒮.algebraScale.IsBoundedLinear 𝒮.formScale (k + 1) k (𝒮.covDeriv t) := fun k =>
      (hD X 𝒜 (FibreAlgebra r s V) B.fibreAlgebraCocycle hA (CotangentTensor (FibreAlgebra r s V)) (B.cotangentTensorCocycle B.fibreAlgebraCocycle) hT 𝒮.algebraScale 𝒮.formScale hG.algebraScale_isEquivalent hG.formScale_isEquivalent (𝒮.covDeriv t) k).1 hdi
    have bτ : ∀ k, τA.IsBoundedLinear τT (k + 1) k (𝒮.covDeriv t) := fun k =>
      (hD X 𝒜 (FibreAlgebra r s V) B.fibreAlgebraCocycle hA (CotangentTensor (FibreAlgebra r s V)) (B.cotangentTensorCocycle B.fibreAlgebraCocycle) hT τA τT cA cT (𝒮.covDeriv t) k).1 hdi
    have est : ∀ k, ∃ C, ∀ u, τA.levelNorm (k + 1) u ≤ C * (τT.levelNorm k (𝒮.covDeriv t u) + τA.levelNorm k u) := fun k =>
      ((hD X 𝒜 (FibreAlgebra r s V) B.fibreAlgebraCocycle hA (CotangentTensor (FibreAlgebra r s V)) (B.cotangentTensorCocycle B.fibreAlgebraCocycle) hT τA τT cA cT (𝒮.covDeriv t) k).2.2 _ (hdir t)).2
    have hCM : ExistsAdaptedMollifier := Fact.out
    have hMo := hCM X 𝒜 (FibreAlgebra r s V) B.fibreAlgebraCocycle hA (CotangentTensor (FibreAlgebra r s V)) (B.cotangentTensorCocycle B.fibreAlgebraCocycle) hT (𝒟.metric t).frameGeometry τA τT cA cT
    have hMo2 := hMo lA lT (𝒮.covDeriv t) hdi
    obtain ⟨J, Js, J', Js', hM⟩ := hMo2
    have iA := ((Fact.out : CoordinateScaleCompactInjective) X 𝒜 (FibreAlgebra r s V) B.fibreAlgebraCocycle hA τA cA).2
    have iT := ((Fact.out : CoordinateScaleCompactInjective) X 𝒜 (CotangentTensor (FibreAlgebra r s V)) (B.cotangentTensorCocycle B.fibreAlgebraCocycle) hT τT cT).2
    have hreg := (Fact.out : StrongRegularityOfMollifiers) _ _ τA τT (𝒮.covDeriv t) J Js J' Js' iA iT bτ est hM
    exact exists_preimage_inclusion_of_equiv (Fact.out : ContinuousExtensionProperties) (𝒮.covDeriv t) eA eT bσ bτ hreg

instance instFactCovDerivGaugeEstimate
    [Fact LocalOperatorsExist] [Fact OperatorsSmoothAlongPath] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] [Fact BundleCocyclesOrthogonal] [Fact CoordinateScaleDifferentialBounds]
    [Fact ExistsAdaptedMollifier] [Fact ExistsCoordinateScale] [Fact CoordinateScaleCompactInjective] [Fact StrongRegularityOfMollifiers] [Fact ContinuousExtensionProperties] : Fact CovDerivGaugeEstimate :=
  ⟨covDerivGaugeEstimate⟩

end MonopoleEquations
