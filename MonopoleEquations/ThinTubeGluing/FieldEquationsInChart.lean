import MonopoleEquations.ThinTubeGluing.RotationSpinLift
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric Complex
open scoped Real
noncomputable section
namespace MonopoleEquations
namespace BranchedChartPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

def potentialInChart (x₀ : RealFourSpace) (c : RealFourSpace → FieldSpace) : GaugePotential 2 2 := transitionPotential (complexCoordFrame x₀) (pulledChart x₀) (spinFrameChange x₀) (potentialPart c)
def spinorInChart (x₀ : RealFourSpace) (c : RealFourSpace → FieldSpace) (y : RealFourSpace) : RepresentationSpace := bifundamentalDoubletFirstRep.positiveAction (spinFrameChange x₀ y) ((c (pulledChart x₀ y)).snd)
def localDataInChart (x₀ : RealFourSpace) (c : RealFourSpace → FieldSpace) : LocalConfiguration 2 2 RepresentationSpace := ⟨ball 0 1, complexCoordFrame x₀, potentialInChart x₀ c, spinorInChart x₀ c⟩

def gaugeComponentProj (a : Fin 3) : EquationSpace →L[ℝ] RankTwoGaugeAlgebra := piLpProj (InfinitesimalGaugeAlgebra 2 2) a ∘L orthogonalSumFst (SelfDualTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace
def gaugeRhsInChart (x₀ : RealFourSpace) (Nz : ℂ → MatterSpace → EquationSpace) (a : Fin 3) (p : RealFourSpace × RepresentationSpace) : RankTwoGaugeAlgebra := gaugeComponentProj a (Nz (translatedCylinderPoint x₀ p.1) p.2)
def spinorRhsInChart (x₀ : RealFourSpace) (Nz : ℂ → MatterSpace → EquationSpace) (p : RealFourSpace × RepresentationSpace) : RepresentationSpace := orthogonalSumSnd (SelfDualTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace (Nz (translatedCylinderPoint x₀ p.1) p.2)

lemma norm_gaugeComponentProj_le_one (a : Fin 3) : ‖gaugeComponentProj a‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]; exact (PiLp.norm_apply_le w.fst a).trans (WithLp.norm_fst_le (x := w))

lemma norm_orthogonalSumSnd_le_one : ‖orthogonalSumSnd (SelfDualTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]; exact WithLp.norm_snd_le (x := w)

def linearChartMap (_x₀ : RealFourSpace) : RealFourSpace × RepresentationSpace →L[ℝ] ℂ × RepresentationSpace :=
  (complexProjection.comp (ContinuousLinearMap.fst ℝ RealFourSpace RepresentationSpace)).prod (ContinuousLinearMap.snd ℝ RealFourSpace RepresentationSpace)

lemma norm_linearChartMap_le_one (x₀ : RealFourSpace) : ‖linearChartMap x₀‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul, norm_prod_le_iff]
    exact ⟨(norm_complexProjection_le _).trans (norm_fst_le p), norm_snd_le p⟩

lemma norm_iteratedFDeriv_comp_translatedCylinderPoint_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : ℝ} {R₁ R₂ : ℝ} {Nz : ℂ → MatterSpace → EquationSpace}
    (hN : AnnularEquivariantPerturbation R₁ R₂ Nz) (hB : JetBoundedBy 12 (fun _ => K) Nz) (L : EquationSpace →L[ℝ] W) (hL : ‖L‖ ≤ 1) (x₀ : RealFourSpace) {j : ℕ}
    (hj : j ≤ 12) (p : RealFourSpace × RepresentationSpace) :
    ‖iteratedFDeriv ℝ j (fun p : RealFourSpace × RepresentationSpace => L (Nz (translatedCylinderPoint x₀ p.1) p.2)) p‖ ≤ K := by
  set F : ℂ × MatterSpace → EquationSpace := fun q => Nz q.1 q.2 with hF
  have hFs : ContDiff ℝ ∞ F := hN.contDiff
  set c0 : ℂ × RepresentationSpace := (baseCylinderPoint x₀, 0)
  have hG : ContDiff ℝ ∞ (fun q : ℂ × RepresentationSpace => F (c0 + q)) := hFs.comp (contDiff_const.add contDiff_id)
  have e : (fun p : RealFourSpace × RepresentationSpace => L (Nz (translatedCylinderPoint x₀ p.1) p.2)) = L ∘ ((fun q => F (c0 + q)) ∘ linearChartMap x₀) := by
    funext p; simp [F, c0, linearChartMap, translatedCylinderPoint]
  rw [e]
  refine (L.norm_iteratedFDeriv_comp_left (hG.comp (linearChartMap x₀).contDiff).contDiffAt
    (by exact_mod_cast le_top)).trans ?_
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hG _ (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j F (c0 + linearChartMap x₀ p)) (fun _ : Fin j => linearChartMap x₀)
  have hp : ∏ _i : Fin j, ‖linearChartMap x₀‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => norm_linearChartMap_le_one x₀)
  have h2 : ‖iteratedFDeriv ℝ j F (c0 + linearChartMap x₀ p)‖ ≤ K := hB _ _ j hj
  have hK : 0 ≤ K := (norm_nonneg _).trans h2
  calc ‖L‖ * ‖(iteratedFDeriv ℝ j F (c0 + linearChartMap x₀ p)).compContinuousLinearMap fun _ => linearChartMap x₀‖
      ≤ 1 * (K * 1) := mul_le_mul hL (h1.trans (mul_le_mul h2 hp (Finset.prod_nonneg fun _ _ =>
          norm_nonneg _) hK)) (norm_nonneg _) zero_le_one
    _ = K := by ring

lemma contDiffOn_positiveSpinorConnection {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {A : GaugePotential 2 2} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) U := by
  have hsp := he.contDiffOn_selfDualConnectionForm
  refine contDiffOn_pi.2 fun i => ?_
  have h1 : ContDiffOn ℝ ∞ (fun x => e.selfDualConnectionForm x i) U := contDiffOn_pi.1 hsp i
  have h2 : ContDiffOn ℝ ∞ (fun x => A x i) U :=
    (piLpProj (InfinitesimalGaugeAlgebra 2 2) i).contDiff.comp_contDiffOn hA
  exact (bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp_contDiffOn h1).add (bifundamentalDoubletFirstRep.infinitesimalAction.contDiff.comp_contDiffOn h2)

lemma selfDualTensorMap_one_apply {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) : selfDualTensorMap 1 κ w a = κ (w a) := by
  simp [selfDualTensorMap, conjImMatrix_one, ite_smul, Finset.sum_ite_eq]

section
variable [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] {ρ R₁ R₂ K : ℝ} {Nz : ℂ → MatterSpace → EquationSpace} {c : RealFourSpace → FieldSpace} {x₀ : RealFourSpace}

lemma contDiffOn_potentialPart (hc : ContDiffOn ℝ ∞ c (tube ρ)) : ContDiffOn ℝ ∞ (potentialPart c) (tube ρ) :=
  (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).contDiff.comp_contDiffOn hc
lemma contDiffOn_spinorPart (hc : ContDiffOn ℝ ∞ c (tube ρ)) : ContDiffOn ℝ ∞ (spinorPart c) (tube ρ) :=
  (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace).contDiff.comp_contDiffOn hc

lemma curvatureResidual_and_chiralOperator_eq_rhs_in_chart (hN : AnnularEquivariantPerturbation R₁ R₂ Nz) (hsol : SolvesOn branchedCoverMetric.orthonormalFrame (rhsFromZetaFrame Nz) (tube ρ) c) (hx : 3 ≤ threeHalvesRadius x₀)
    (hρ : threeHalvesRadius x₀ + 1 < ρ) {y : RealFourSpace} (hy : y ∈ ball (0 : RealFourSpace) 1) :
    bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings (complexCoordFrame x₀) (potentialInChart x₀ c) (spinorInChart x₀ c) y = (Nz (translatedCylinderPoint x₀ y) (spinorInChart x₀ c y)).fst ∧
    bifundamentalDoubletFirstRep.chiralOperator (complexCoordFrame x₀) (potentialInChart x₀ c) (spinorInChart x₀ c) y = (Nz (translatedCylinderPoint x₀ y) (spinorInChart x₀ c y)).snd := by
  have htr := isTransition_pulledChart hx hρ
  have h := ((Fact.out : FieldEquationTransitionCovariance).chiralOperator_transition (A := potentialInChart x₀ c) (Φ := spinorInChart x₀ c) bifundamentalDoubletFirstRep_isQuaternionicUnitary htr (contDiffOn_potentialPart hsol.1) (contDiffOn_spinorPart hsol.1)
    (fun x _ => rfl)).1 (fun x _ => rfl) y hy
  have hE := hsol.2 _ (mapsTo_pulledChart_ball_tube hx hρ hy)
  have hw : (c (pulledChart x₀ y)).snd = bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange x₀ y)) (spinorInChart x₀ c y) := by
    rw [spinorInChart, ← positiveAction_mul, Unitary.star_mul_self_of_mem (spinFrameChange_mem_unitary x₀ y), positiveAction_one]
  have hk := equationSymmetryAction_rhsFromZetaFrame_pulledChart hN hx hy (spinorInChart x₀ c y)
  rw [← hw] at hk
  have h1 : bifundamentalDoubletFirstRep.curvatureResidual firstRepCouplings branchedCoverMetric.orthonormalFrame (potentialPart c) (spinorPart c) (pulledChart x₀ y) = (rhsFromZetaFrame Nz (pulledChart x₀ y) (c (pulledChart x₀ y)).snd).fst := by
    rw [← hE]; rfl
  have h2 : bifundamentalDoubletFirstRep.chiralOperator branchedCoverMetric.orthonormalFrame (potentialPart c) (spinorPart c) (pulledChart x₀ y) = (rhsFromZetaFrame Nz (pulledChart x₀ y) (c (pulledChart x₀ y)).snd).snd := by
    rw [← hE]; rfl
  constructor
  · rw [h.2 firstRepCouplings, h1, ← hk, equationSymmetryAction_apply]; rfl
  · rw [h.1, h2, ← hk, equationSymmetryAction_apply]; rfl

lemma covariantDeriv_sq_add_fieldStrength_sq_le_defectDensity (hsol : SolvesOn branchedCoverMetric.orthonormalFrame (rhsFromZetaFrame Nz) (tube ρ) c) (hx : 3 ≤ threeHalvesRadius x₀) (hρ : threeHalvesRadius x₀ + 1 < ρ) {y : RealFourSpace}
    (hy : y ∈ ball (0 : RealFourSpace) 1) :
    ‖covariantDeriv (complexCoordFrame x₀) (bifundamentalDoubletFirstRep.positiveSpinorConnection (complexCoordFrame x₀) (potentialInChart x₀ c)) (spinorInChart x₀ c) y‖ ^ 2 + ‖antiSelfDualFieldStrength (complexCoordFrame x₀) (potentialInChart x₀ c) y‖ ^ 2 ≤
      frameDefectDensity branchedCoverMetric.orthonormalFrame c (pulledChart x₀ y) := by
  have htr := isTransition_pulledChart hx hρ
  have hpar := ((Fact.out : ConnectionTransitionCovariance).isParallel_pullback_spinor_adjoint (A := potentialInChart x₀ c) (A' := potentialPart c) bifundamentalDoubletFirstRep_isQuaternionicUnitary htr (fun x _ => rfl)).1
  have hcov := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel (u := spinorInChart x₀ c) (u' := spinorPart c) htr.isLocalIsometry hpar
    (contDiffOn_positiveSpinorConnection (orthonormalFrame_isSmoothOn_tube ρ) (contDiffOn_potentialPart hsol.1)) (contDiffOn_spinorPart hsol.1) (fun x _ => rfl) y hy).1
  have hn : ‖covariantDeriv (complexCoordFrame x₀) (bifundamentalDoubletFirstRep.positiveSpinorConnection (complexCoordFrame x₀) (potentialInChart x₀ c)) (spinorInChart x₀ c) y‖ =
      ‖covariantDeriv branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection branchedCoverMetric.orthonormalFrame (potentialPart c)) (spinorPart c) (pulledChart x₀ y)‖ := by
    rw [hcov]
    exact ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap (htr.isLocalIsometry.norm_frameChange_apply y hy)
      ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary bifundamentalDoubletFirstRep_isQuaternionicUnitary (spinFrameChange_mem_unitary x₀ y)).1).1 _
  have hf : ‖antiSelfDualFieldStrength (complexCoordFrame x₀) (potentialInChart x₀ c) y‖ = ‖antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (potentialPart c) (pulledChart x₀ y)‖ :=
    ((Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition (A := potentialInChart x₀ c) htr (contDiffOn_potentialPart hsol.1) (fun x _ => rfl) y hy).2.2.2.2.2.1
  have hq : 0 ≤ doubletFirstDefect 1 3 (c (pulledChart x₀ y)).snd := (MonopoleEquations.QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp 1 3 _).2 le_rfl (by norm_num)
  rw [hn, hf, frameDefectDensity]
  nlinarith [sq_nonneg (‖(c (pulledChart x₀ y)).snd‖ ^ 2 - 3)]
end
end BranchedChartPullback
end MonopoleEquations
