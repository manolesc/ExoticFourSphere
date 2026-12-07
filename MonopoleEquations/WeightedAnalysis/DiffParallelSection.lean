import MonopoleEquations.WeightedAnalysis.ScaledCovariantDerivativeBounds
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace GaugeRayLimit

def diffParallelSection (D : CouplingPath) (g : ℂ → GaugeAmbientAlgebra 2 2) (g₀ : GaugeAmbientAlgebra 2 2) (z : ℂ) : ModelFibreAlgebra := bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g z) - D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀) z

section
variable [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact WeightClassProperties] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties]
  [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FieldComponentProperties] [Fact TipParallelSectionProperties] [Fact HolonomyCentraliserProperties]
variable {y : Fin 4 → ℝ} {g : ℂ → GaugeAmbientAlgebra 2 2} {D : CouplingPath} {s : ℝ} {g₀ : GaugeAmbientAlgebra 2 2}

theorem exists_scaledJetNormSq_fderivGaugeToFibre_comp_le (hg : IsSmoothUnitaryGauge originComplement g) (hH : IsRapidlyDecaying (fun z => (diskCutoff z * (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹) • scaledCovariantDeriv y g z)) (k : ℕ) :
    ∃ M, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 / 4 → scaledJetNormSq k (fun w => fderivGaugeToFibre (g w)) z ≤ M := by
  have ht : IsScaledDerivBounded 0 (fderivGaugeToFibre ∘ fun z => diskCutoff z • g z) :=
    ((Fact.out : ScaledDerivBoundedCalculus) (GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2 →L[ℝ] ModelFibreAlgebra) (GaugeAmbientAlgebra 2 2)).2.2.2.2.2.2.2.2.1 _ fderivGaugeToFibre inferInstance contDiff_fderivGaugeToFibre
      (isScaledDerivBounded_cutoff_smul hg hH)
  obtain ⟨M, -, hM⟩ := exists_bound_scaledJetNormSq_of_isScaledDerivBounded_zero ht k
  refine ⟨M, fun z hz hz4 => ?_⟩
  have hev : (fun w => fderivGaugeToFibre (g w)) =ᶠ[𝓝 z] (fderivGaugeToFibre ∘ fun z => diskCutoff z • g z) := by
    filter_upwards [puncturedBall_mem_nhds hz (show ‖z‖ < 1 / 2 by linarith)] with w hw
    simp only [Function.comp, cutoff_eq_one_of_norm_le hw.2.le, one_smul]
  rw [scaledJetNormSq_congr k hev]; exact hM z hz

theorem isScaledDerivBounded_fibreAlgebraAngularTransport (hD : D.IsAdmissible) (hZ : bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀ ∈ D.fibreAlgebraLimitSubspace) : IsScaledDerivBounded 0 (D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀)) :=
  (((Fact.out : TipParallelSectionProperties) D hD).2.1 _ hZ).2.2.2.2.1

theorem contDiffOn_diffParallelSection (hD : D.IsAdmissible) (hZ : bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀ ∈ D.fibreAlgebraLimitSubspace) (hg : IsSmoothUnitaryGauge originComplement g) : ContDiffOn ℝ ∞ (diffParallelSection D g g₀) originComplement :=
  (contDiff_gaugeToFibreAlgebra.comp_contDiffOn hg.contDiffOn).sub (isScaledDerivBounded_fibreAlgebraAngularTransport hD hZ).contDiffOn

theorem fderiv_diffParallelSection (hD : D.IsAdmissible) (hZ : bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀ ∈ D.fibreAlgebraLimitSubspace) (hg : IsSmoothUnitaryGauge originComplement g) {w : ℂ} (hw : w ≠ 0) (v : ℂ) :
    fderiv ℝ (diffParallelSection D g g₀) w v = fderivGaugeToFibre (g w) (fderiv ℝ g w v) - fderiv ℝ (D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀)) w v := by
  have h1 : HasFDerivAt (fun z => bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g z)) ((fderivGaugeToFibre (g w)).comp (fderiv ℝ g w)) w :=
    (contDiff_gaugeToFibreAlgebra.differentiable (by simp) (g w)).hasFDerivAt.comp w (differentiableAt_of_isSmoothUnitaryGauge hg hw).hasFDerivAt
  have h2 : HasFDerivAt (D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀)) (fderiv ℝ (D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀)) w) w :=
    (((isScaledDerivBounded_fibreAlgebraAngularTransport hD hZ).contDiffOn.differentiableOn (by simp)).differentiableAt (isOpen_puncturedPlane.mem_nhds hw)).hasFDerivAt
  rw [show diffParallelSection D g g₀ = fun z => bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (g z) - D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀) z from rfl, (h1.fun_sub h2).fderiv]
  rfl

theorem lengthScale_smul_fderiv_diffParallelSection_zero (hD : D.IsAdmissible) (hZ : bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀ ∈ D.fibreAlgebraLimitSubspace) (hg : IsSmoothUnitaryGauge originComplement g) {w : ℂ} (hw : w ≠ 0) (hw2 : ‖w‖ < 1 / 2) :
    lengthScale w • fderiv ℝ (diffParallelSection D g g₀) w (coordDirection 0) = fderivGaugeToFibre (g w) ((scaledCovariantDeriv (D.path.exponentsAt s) g w).1) +
      (-(w.im / ‖w‖)) • fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector (D.path.exponentsAt s))) (diffParallelSection D g g₀ w) := by
  have hPz := (((Fact.out : TipParallelSectionProperties) D hD).2.1 _ hZ).2.2.2.2.2 w hw
  have hp1 := norm_smul_clm_apply_one (fderiv ℝ (D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀)) w) hw
  rw [hPz.2.1, hPz.2.2.2 s, smul_zero, zero_sub] at hp1
  have hg1 : ‖w‖ • fderiv ℝ g w 1 =
      (scaledCovariantDeriv (D.path.exponentsAt s) g w).1 - (w.im / ‖w‖) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (D.path.exponentsAt s))) (g w) := by
    rw [scaledCovariantDeriv_eq]; exact (add_sub_cancel_right _ _).symm
  rw [lengthScale_eq_norm_of_norm_le hw hw2.le, coordDirection_zero, fderiv_diffParallelSection hD hZ hg hw, smul_sub, ← map_smul (fderivGaugeToFibre (g w)) ‖w‖ (fderiv ℝ g w 1),
    hg1, hp1, map_sub, map_smul (fderivGaugeToFibre (g w)), fderivGaugeToFibre_commutatorCLM (hg.mem_unitary w hw)]
  unfold diffParallelSection
  rw [map_sub]
  simp only [smul_sub, neg_smul, sub_neg_eq_add]
  abel

theorem lengthScale_smul_fderiv_diffParallelSection_one (hD : D.IsAdmissible) (hZ : bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀ ∈ D.fibreAlgebraLimitSubspace) (hg : IsSmoothUnitaryGauge originComplement g) {w : ℂ} (hw : w ≠ 0) (hw2 : ‖w‖ < 1 / 2) :
    lengthScale w • fderiv ℝ (diffParallelSection D g g₀) w (coordDirection 1) = fderivGaugeToFibre (g w) ((scaledCovariantDeriv (D.path.exponentsAt s) g w).2) +
      (w.re / ‖w‖) • fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector (D.path.exponentsAt s))) (diffParallelSection D g g₀ w) := by
  have hPz := (((Fact.out : TipParallelSectionProperties) D hD).2.1 _ hZ).2.2.2.2.2 w hw
  have hp2 := norm_smul_clm_apply_I (fderiv ℝ (D.fibreAlgebraAngularTransport (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g₀)) w) hw
  rw [hPz.2.1, hPz.2.2.2 s, smul_zero, zero_add] at hp2
  have hg2 : ‖w‖ • fderiv ℝ g w Complex.I =
      (scaledCovariantDeriv (D.path.exponentsAt s) g w).2 + (w.re / ‖w‖) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector (D.path.exponentsAt s))) (g w) := by
    rw [scaledCovariantDeriv_eq]; exact (sub_add_cancel _ _).symm
  rw [lengthScale_eq_norm_of_norm_le hw hw2.le, coordDirection_one, fderiv_diffParallelSection hD hZ hg hw, smul_sub,
    ← map_smul (fderivGaugeToFibre (g w)) ‖w‖ (fderiv ℝ g w Complex.I), hg2, hp2, map_add, map_smul (fderivGaugeToFibre (g w)),
    fderivGaugeToFibre_commutatorCLM (hg.mem_unitary w hw)]
  unfold diffParallelSection
  rw [map_sub]
  simp only [smul_sub]
  abel
end
end GaugeRayLimit
end MonopoleEquations
