import MonopoleEquations.RoundFourSphere.AntiSelfDualCurvaturePolarization
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AntiSelfDualCurvatureExpansion
open ConnectionSectionTopology

section
variable {X' : Type} [TopologicalSpace X'] [ChartedSpace RealFourSpace X'] {𝒜 : FiniteAtlas X'} {W : Type}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} {f g : 𝒜.LocalFamily W}

theorem isSmoothSection_sub (hf : κ.IsSmoothSection f) (hg : κ.IsSmoothSection g) : κ.IsSmoothSection fun a x => f a x - g a x :=
  ⟨fun a => (hf.1 a).sub (hg.1 a), fun a b x hx => by
    beta_reduce
    rw [hf.2 a b x hx, hg.2 a b x hx, map_sub]⟩

theorem isSmoothSection_smul (c : ℝ) (hf : κ.IsSmoothSection f) : κ.IsSmoothSection fun a x => c • f a x :=
  ⟨fun a => (hf.1 a).const_smul c, fun a b x hx => by
    beta_reduce
    rw [hf.2 a b x hx, map_smul]⟩

end

theorem orthogonalSumFst_apply {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : ConfigurationFibre r s V) :
    orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V p = p.fst := rfl

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {T : InversionChartPair X} {r s : ℕ} {v : TwoChartConnection r s}

def antiSelfDualCurvatureFamily (Γ : AntiSelfDualGaugeSystem v T) (w : T.toFiniteAtlas.LocalFamily (ConfigurationFibre r s ZeroDimensionalInnerProductSpace)) : T.toFiniteAtlas.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) :=
  fun a x => antiSelfDualFieldStrength (Γ.bundleData.metric.frame a) (fun y => v.roundPotentials a y + orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace (w a y)) x

def curvatureLinearPart (Γ : AntiSelfDualGaugeSystem v T) (w : T.toFiniteAtlas.LocalFamily (ConfigurationFibre r s ZeroDimensionalInnerProductSpace)) : T.toFiniteAtlas.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) :=
  fun a x => (1 / 2 : ℝ) • (antiSelfDualCurvatureFamily Γ w a x - antiSelfDualCurvatureFamily Γ (-w) a x)

def curvatureQuadraticPart (Γ : AntiSelfDualGaugeSystem v T) (w : T.toFiniteAtlas.LocalFamily (ConfigurationFibre r s ZeroDimensionalInnerProductSpace)) : T.toFiniteAtlas.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) :=
  fun a x => antiSelfDualCurvatureFamily Γ w a x - antiSelfDualCurvatureFamily Γ 0 a x - curvatureLinearPart Γ w a x

def curvatureQuadraticPolarization (Γ : AntiSelfDualGaugeSystem v T) (w w' : T.toFiniteAtlas.LocalFamily (ConfigurationFibre r s ZeroDimensionalInnerProductSpace)) : T.toFiniteAtlas.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)) :=
  fun a x => (1 / 4 : ℝ) • (curvatureQuadraticPart Γ (w + w') a x - curvatureQuadraticPart Γ (w - w') a x)

theorem contDiff_roundPotentials (hv : v.IsSmoothAntiSelfDual) (a : Fin 2) : ContDiff ℝ ∞ (v.roundPotentials a) := by
  fin_cases a
  · exact contDiff_roundConformalFactor.smul hv.contDiff_potential
  · exact contDiff_roundConformalFactor.smul hv.contDiff_potentialAtInfinity

theorem differentiableAt_roundPotentials (hv : v.IsSmoothAntiSelfDual) (a : Fin 2) (x : RealFourSpace) : DifferentiableAt ℝ (v.roundPotentials a) x :=
  (contDiff_roundPotentials hv a).contDiffAt.differentiableAt (by simp)

theorem differentiableAt_orthogonalSumFst_section (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) (a : Fin T.toFiniteAtlas.numCharts) (x : RealFourSpace) :
    DifferentiableAt ℝ (fun y => orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace (u.1 a y)) x :=
  (contDiff_const.clm_apply (contDiff_smoothConfigSections_apply Γ u a)).contDiffAt.differentiableAt (by simp)

theorem isPotential_roundPotentials [Fact ClutchedBundleFlatCorrespondence] (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) : Γ.bundleData.metric.IsConnection v.roundPotentials :=
  (((Fact.out : ClutchedBundleFlatCorrespondence) r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) (fun _ => 0) (zeroRepresentation_valid r s) X T v hv).2.2.2 Γ.bundleData).1 v hv rfl

theorem isSmoothSection_orthogonalSumFst_section (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) :
    (Γ.bundleData.bundle.adjointCocycle.cotangentTensor Γ.bundleData.metric.frameGeometry).IsSmoothSection fun a y => orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace (u.1 a y) := by
  refine ⟨fun a => contDiffOn_const.clm_apply (u.2.1.1 a), fun a b x hx => ?_⟩
  beta_reduce
  rw [u.2.1.2 a b x hx]
  rfl

theorem isSmoothSection_antiSelfDualCurvature [Fact ClutchedBundleFlatCorrespondence] [Fact HasSmoothOperations] (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) :
    (Γ.bundleData.bundle.antiSelfDualCocycle Γ.bundleData.bundle.adjointCocycle).IsSmoothSection (antiSelfDualCurvatureFamily Γ u.1) := by
  have hM := (@Fact.out HasSmoothOperations _) Γ.bundleData.metric (fun _ => 0) (zeroRepresentation_valid r s)
  exact hM.isSmoothSection_antiSelfDualFieldStrength (hM.isConnection_add_of_isSmoothSection (isPotential_roundPotentials hv Γ) (isSmoothSection_orthogonalSumFst_section Γ u))

theorem isSmoothSection_curvatureLinearPart [Fact ClutchedBundleFlatCorrespondence] [Fact HasSmoothOperations] (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) :
    (Γ.bundleData.bundle.antiSelfDualCocycle Γ.bundleData.bundle.adjointCocycle).IsSmoothSection (curvatureLinearPart Γ u.1) := by
  have h := isSmoothSection_smul (1 / 2 : ℝ) (isSmoothSection_sub (isSmoothSection_antiSelfDualCurvature hv Γ u) (isSmoothSection_antiSelfDualCurvature hv Γ (-u)))
  rw [Submodule.coe_neg] at h
  exact h

theorem isSmoothSection_curvatureQuadraticPart [Fact ClutchedBundleFlatCorrespondence] [Fact HasSmoothOperations] (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) :
    (Γ.bundleData.bundle.antiSelfDualCocycle Γ.bundleData.bundle.adjointCocycle).IsSmoothSection (curvatureQuadraticPart Γ u.1) := by
  have h := isSmoothSection_sub (isSmoothSection_sub (isSmoothSection_antiSelfDualCurvature hv Γ u) (isSmoothSection_antiSelfDualCurvature hv Γ 0)) (isSmoothSection_curvatureLinearPart hv Γ u)
  rw [Submodule.coe_zero] at h
  exact h

theorem isSmoothSection_curvatureQuadraticPolarization [Fact ClutchedBundleFlatCorrespondence] [Fact HasSmoothOperations] (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) (u w : Γ.smoothConfigSections) :
    (Γ.bundleData.bundle.antiSelfDualCocycle Γ.bundleData.bundle.adjointCocycle).IsSmoothSection (curvatureQuadraticPolarization Γ u.1 w.1) := by
  have h := isSmoothSection_smul (1 / 4 : ℝ) (isSmoothSection_sub (isSmoothSection_curvatureQuadraticPart hv Γ (u + w)) (isSmoothSection_curvatureQuadraticPart hv Γ (u - w)))
  rw [Submodule.coe_add, Submodule.coe_sub] at h
  exact h

theorem curvatureLinearPart_eq [Fact FieldStrengthIdentities] (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) (a : Fin T.toFiniteAtlas.numCharts) (x : RealFourSpace) :
    curvatureLinearPart Γ u.1 a x = antiSelfDualCovariantDeriv (Γ.bundleData.metric.frame a) (v.roundPotentials a) (fun y => orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace (u.1 a y)) x := by
  have e1 : (fun y => v.roundPotentials a y + orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace ((-u.1) a y)) =
      fun y => v.roundPotentials a y + -orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace (u.1 a y) := by
    funext y; simp
  show (1 / 2 : ℝ) • (antiSelfDualFieldStrength (Γ.bundleData.metric.frame a) (fun y => v.roundPotentials a y + orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace (u.1 a y)) x -
    antiSelfDualFieldStrength (Γ.bundleData.metric.frame a) (fun y => v.roundPotentials a y + orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace ((-u.1) a y)) x) = _
  rw [e1]
  exact antiSelfDualFieldStrength_polarization_linear (differentiableAt_roundPotentials hv a x) (differentiableAt_orthogonalSumFst_section Γ u a x)

theorem curvatureQuadraticPart_eq [Fact FieldStrengthIdentities] (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) (a : Fin T.toFiniteAtlas.numCharts) (x : RealFourSpace) :
    curvatureQuadraticPart Γ u.1 a x = antiSelfDualComponents _ (bracketMatrix r s (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace (u.1 a x)) (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace (u.1 a x))) := by
  have e0 : (fun y => v.roundPotentials a y + orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace ((0 : T.toFiniteAtlas.LocalFamily (ConfigurationFibre r s ZeroDimensionalInnerProductSpace)) a y)) = v.roundPotentials a := by
    funext y; simp
  have e1 : (fun y => v.roundPotentials a y + orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace ((-u.1) a y)) =
      fun y => v.roundPotentials a y + -orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace (u.1 a y) := by
    funext y; simp
  show antiSelfDualFieldStrength (Γ.bundleData.metric.frame a) (fun y => v.roundPotentials a y + orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace (u.1 a y)) x -
    antiSelfDualFieldStrength (Γ.bundleData.metric.frame a) (fun y => v.roundPotentials a y + orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace ((0 : T.toFiniteAtlas.LocalFamily (ConfigurationFibre r s ZeroDimensionalInnerProductSpace)) a y)) x -
    (1 / 2 : ℝ) • (antiSelfDualFieldStrength (Γ.bundleData.metric.frame a) (fun y => v.roundPotentials a y + orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace (u.1 a y)) x -
    antiSelfDualFieldStrength (Γ.bundleData.metric.frame a) (fun y => v.roundPotentials a y + orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ZeroDimensionalInnerProductSpace ((-u.1) a y)) x) = _
  rw [e0, e1]
  exact antiSelfDualFieldStrength_polarization_quadratic (differentiableAt_roundPotentials hv a x) (differentiableAt_orthogonalSumFst_section Γ u a x)

theorem curvatureQuadraticPolarization_eq [Fact FieldStrengthIdentities] (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) (u w : Γ.smoothConfigSections) (a : Fin T.toFiniteAtlas.numCharts) (x : RealFourSpace) :
    curvatureQuadraticPolarization Γ u.1 w.1 a x = symmetrizedBracketCLM r s ZeroDimensionalInnerProductSpace (u.1 a x) (w.1 a x) := by
  have h1 := curvatureQuadraticPart_eq hv Γ (u + w) a x
  have h2 := curvatureQuadraticPart_eq hv Γ (u - w) a x
  rw [Submodule.coe_add] at h1
  rw [Submodule.coe_sub] at h2
  show (1 / 4 : ℝ) • (curvatureQuadraticPart Γ (u.1 + w.1) a x - curvatureQuadraticPart Γ (u.1 - w.1) a x) = _
  rw [h1, h2, ← quarter_smul_sub_eq_symmetrizedBracketCLM]
  rfl

end
end AntiSelfDualCurvatureExpansion
end MonopoleEquations
