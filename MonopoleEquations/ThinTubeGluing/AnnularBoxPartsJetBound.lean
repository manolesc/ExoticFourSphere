import MonopoleEquations.ThinTubeGluing.AnnularBoxJetDifferenceBound
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.UnitaryPerturbationJetBounds
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

def negCompSndL : (MatterSpace →L[ℝ] GaugeAlgebra) →L[ℝ] (FieldSpace →L[ℝ] GaugeAlgebra) := -(ContinuousLinearMap.compL ℝ FieldSpace MatterSpace GaugeAlgebra).flip (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace)

theorem negCompSndL_apply (X : MatterSpace →L[ℝ] GaugeAlgebra) (w : FieldSpace) : negCompSndL X w = -X w.snd := by
  simp only [negCompSndL, ContinuousLinearMap.neg_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
  rfl

set_option maxHeartbeats 1600000 in
theorem exists_integralJetNormSq_annularBox_parts_le_sub [hO : Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] [hMB : Fact JetProductRuleBound] [hRB : Fact ExactZeroUniformBounds] [hFO : Fact FarZoneOperatorRepresentation] :
    ∃ δF > 0, ∀ δ ≤ δF, ∀ {y : Fin 4 → ℝ} {R : ℝ} {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace}, IsModelData y δ R z N₀ →
    ∃ ε₀ > 0, ∃ C, 0 ≤ C ∧ ∀ {L : DeckLattice} {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace}
      {c v : RealFourSpace → FieldSpace} {κ : ℝ} {ξ : RealFourSpace → GaugeAlgebra}, IsSmallUnitaryPerturbation y δ R z N₀ ε₀ L ρ e N c v κ ξ →
      integralJetNormSq (annularBox 1 (R + 9 / 4) (R + 5)) 8 (potentialPart v) ≤ C * integralJetNormSq (annularBox 1 (R + 9 / 4) (R + 5)) 9 (v - infinitesimalGaugeAction e c ξ) ∧
      integralJetNormSq (annularBox 1 (R + 9 / 4) (R + 5)) 9 ξ ≤ C * integralJetNormSq (annularBox 1 (R + 9 / 4) (R + 5)) 9 (v - infinitesimalGaugeAction e c ξ) ∧
      integralJetNormSq (annularBox 1 (R + 9 / 4) (R + 5)) 9 (spinorPart v) ≤ C * integralJetNormSq (annularBox 1 (R + 9 / 4) (R + 5)) 9 (v - infinitesimalGaugeAction e c ξ) := by
  obtain ⟨δF, hδF, hFar⟩ := hFO.out
  refine ⟨δF, hδF, ?_⟩
  intro δ hδ y R z N₀ hM
  obtain ⟨θF, hθF, CF, hFarI⟩ := hFar δ hδ y R z N₀ hM
  obtain ⟨θR, hθR, CR, hRBi⟩ := hRB.out y δ R z N₀ 1 hM one_pos
  obtain ⟨C8, hC8, hMB8⟩ := hMB.out FieldSpace FieldSpace 8
  obtain ⟨C9, hC9, hMB9⟩ := hMB.out FieldSpace GaugeAlgebra 9
  obtain ⟨C9', hC9', hMB9'⟩ := hMB.out GaugeAlgebra MatterSpace 9
  set AF := max CF 0 with hAF
  set MX := ‖negCompSndL‖ * AF with hMX
  set Mρ := ‖(infinitesimalRepresentation : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace).flip‖ * max CR 0 with hMρ
  have hAF0 : 0 ≤ AF := le_max_right _ _
  have hMX0 : 0 ≤ MX := by positivity
  have hMρ0 : 0 ≤ Mρ := by positivity
  set Cv := C8 * AF ^ 2 with hCv
  set Cξ := C9 * MX ^ 2 with hCξ
  set CΦ := 2 + 2 * (C9' * Mρ ^ 2 * Cξ) with hCΦ
  have hR : 0 ≤ R := by linarith [hM.two_le_radius]
  refine ⟨min θF θR, by positivity, Cv + Cξ + CΦ, by positivity, ?_⟩
  intro L ρ e N c v κ ξ h
  have eF : min θF θR ≤ θF := min_le_left _ _
  have eR : min θF θR ≤ θR := min_le_right _ _
  have hρ := h.add_six_lt_radius
  have hU := isOpen_farAnnulus R
  have hUT : farAnnulus R ⊆ tube ρ := (farAnnulus_subset_tube R).trans (tube_mono hρ.le)
  have hJU : annularBox 1 (R + 9 / 4) (R + 5) ⊆ farAnnulus R := annularBox_subset_farAnnulus (by linarith) (by linarith)
  have hJ4 : annularBox 1 (R + 9 / 4) (R + 5) ⊆ box 4 (R + 6) :=
    annularBox_subset_box.trans (box_mono (by norm_num) (by linarith))
  have hJc := isCompact_annularBox 1 (R + 9 / 4) (R + 5)
  obtain ⟨-, hcB, -, -⟩ := hRBi L ρ e N c (isExactZeroNearModel_mono h.isExactZeroNearModel eR)
  obtain ⟨aF, bF, X, haF, hbF, hX, hjaF, hjbF, hjX, hrel⟩ := hFarI L ρ e N c (isExactZeroNearModel_mono h.isExactZeroNearModel eF)
  have hrel' := hrel v ξ h.isUnitaryPerturbedZero h.isBalancedSliceCorrection.contDiffOn
  have hpU : ContDiffOn ℝ ∞ (v - infinitesimalGaugeAction e c ξ) (farAnnulus R) := h.contDiffOn_sub_infinitesimalGaugeAction.mono hUT
  have hvU : ContDiffOn ℝ ∞ v (farAnnulus R) := h.contDiffOn_perturbation.mono hUT
  have hξU : ContDiffOn ℝ ∞ ξ (farAnnulus R) := h.isBalancedSliceCorrection.contDiffOn.mono hUT
  have hcU : ContDiffOn ℝ ∞ (spinorPart c) (farAnnulus R) := ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn h.contDiffOn_exactZero).mono hUT
  have pv : ∀ x ∈ annularBox 1 (R + 9 / 4) (R + 5), jetNormSq 8 (potentialPart v) x ≤ Cv * jetNormSq 9 (v - infinitesimalGaugeAction e c ξ) x := by
    intro x hx
    have hxU := hJU hx
    have e1 : jetNormSq 8 v x = jetNormSq 8 (firstOrderOp aF bF (v - infinitesimalGaugeAction e c ξ)) x :=
      jetNormSq_congr_of_eqOn hU hxU (fun y hy => (hrel' y hy).2) 8
    have h1 := (hMB8 (farAnnulus R) AF (v - infinitesimalGaugeAction e c ξ) x hU hxU hpU).2 aF bF haF hbF
      (fun j hj => ⟨(hjaF x ⟨hxU, hJ4 hx⟩ j hj).trans (le_max_left _ _),
        (hjbF x ⟨hxU, hJ4 hx⟩ j hj).trans (le_max_left _ _)⟩)
    have h2 := jetNormSq_comp_clm_le (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace) (contDiffAt_of_contDiffOn_of_isOpen hU hvU hxU) 8
    have h3 : ‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ ^ 2 ≤ 1 := by
      nlinarith [norm_orthogonalSumFst_le_one (α := CotangentTensor GaugeAlgebra) (β := MatterSpace), norm_nonneg (orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace)]
    have h4 := jetNormSq_nonneg 8 v x
    have h5 : jetNormSq 8 (potentialPart v) x ≤ jetNormSq 8 v x := by
      calc jetNormSq 8 (potentialPart v) x ≤ ‖orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace‖ ^ 2 * jetNormSq 8 v x := h2
        _ ≤ 1 * jetNormSq 8 v x := by gcongr
        _ = jetNormSq 8 v x := one_mul _
    rw [show (8 : ℕ) + 1 = 9 from rfl] at h1
    rw [hCv]; linarith
  have hBx : ContDiffOn ℝ ∞ (fun y => negCompSndL (X y)) (farAnnulus R) := negCompSndL.contDiff.comp_contDiffOn hX
  have pξ : ∀ x ∈ annularBox 1 (R + 9 / 4) (R + 5), jetNormSq 9 ξ x ≤ Cξ * jetNormSq 9 (v - infinitesimalGaugeAction e c ξ) x := by
    intro x hx
    have hxU := hJU hx
    have e1 : jetNormSq 9 ξ x = jetNormSq 9 (fun y => negCompSndL (X y) ((v - infinitesimalGaugeAction e c ξ) y)) x :=
      jetNormSq_congr_of_eqOn hU hxU (fun y hy => by rw [negCompSndL_apply]; exact (hrel' y hy).1) 9
    have hJX : IteratedFDerivNormLeUpTo (fun y => negCompSndL (X y)) x 9 MX :=
      iteratedFDerivNormLeUpTo_continuousLinearMap_comp negCompSndL (contDiffAt_of_contDiffOn_of_isOpen hU hX hxU) (fun j hj => (hjX x ⟨hxU, hJ4 hx⟩ j hj).trans (le_max_left _ _))
    have h1 := (hMB9 (farAnnulus R) MX (v - infinitesimalGaugeAction e c ξ) x hU hxU hpU).1 (fun y => negCompSndL (X y)) hBx hJX
    rw [e1]; exact h1
  have pΦ : ∀ x ∈ annularBox 1 (R + 9 / 4) (R + 5), jetNormSq 9 (spinorPart v) x ≤ CΦ * jetNormSq 9 (v - infinitesimalGaugeAction e c ξ) x := by
    intro x hx
    have hxU := hJU hx
    have e0 : spinorPart v = fun y => ((v - infinitesimalGaugeAction e c ξ) y).snd + (infinitesimalRepresentation : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace).flip (spinorPart c y) (ξ y) := by
      funext y
      show (v y).snd = (v y - infinitesimalGaugeAction e c ξ y).snd + bifundamentalDoubletFirstRep.infinitesimalAction (ξ y) ((c y).snd)
      rw [WithLp.sub_snd]
      show (v y).snd = (v y).snd - bifundamentalDoubletFirstRep.infinitesimalAction (ξ y) ((c y).snd) + bifundamentalDoubletFirstRep.infinitesimalAction (ξ y) ((c y).snd)
      abel
    have hpsU : ContDiffOn ℝ ∞ (fun y => ((v - infinitesimalGaugeAction e c ξ) y).snd) (farAnnulus R) :=
      (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hpU
    have hbρ : ContDiffOn ℝ ∞ (fun y => (infinitesimalRepresentation : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace).flip (spinorPart c y)) (farAnnulus R) :=
      (infinitesimalRepresentation : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace).flip.contDiff.comp_contDiffOn hcU
    have hρξ : ContDiffOn ℝ ∞ (fun y => (infinitesimalRepresentation : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace).flip (spinorPart c y) (ξ y)) (farAnnulus R) :=
      hbρ.clm_apply hξU
    have h1 := jetNormSq_add_le (contDiffAt_of_contDiffOn_of_isOpen hU hpsU hxU) (contDiffAt_of_contDiffOn_of_isOpen hU hρξ hxU) 9
    have h2 := jetNormSq_comp_clm_le (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace) (contDiffAt_of_contDiffOn_of_isOpen hU hpU hxU) 9
    have h3 : ‖orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace‖ ^ 2 ≤ 1 := by
      nlinarith [norm_orthogonalSumSnd_le_one (α := CotangentTensor GaugeAlgebra) (β := MatterSpace), norm_nonneg (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace)]
    have hJρ : IteratedFDerivNormLeUpTo (fun y => (infinitesimalRepresentation : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace).flip (spinorPart c y)) x 9 Mρ :=
      iteratedFDerivNormLeUpTo_continuousLinearMap_comp _ (contDiffAt_of_contDiffOn_of_isOpen hU hcU hxU) (iteratedFDerivNormLeUpTo_spinorPart (contDiffAt_of_contDiffOn_of_isOpen (isOpen_tube ρ) h.contDiffOn_exactZero (hUT hxU))
        (fun i hi => (hcB x (hJ4 hx) i (by omega)).trans (le_max_left _ _)))
    have h4 := (hMB9' (farAnnulus R) Mρ ξ x hU hxU hξU).1 _ hbρ hJρ
    have h5 := pξ x hx
    have h6 := jetNormSq_nonneg 9 (v - infinitesimalGaugeAction e c ξ) x
    have h7 := jetNormSq_nonneg 9 (fun y => ((v - infinitesimalGaugeAction e c ξ) y).snd) x
    have h8 : jetNormSq 9 (fun y => ((v - infinitesimalGaugeAction e c ξ) y).snd) x ≤ jetNormSq 9 (v - infinitesimalGaugeAction e c ξ) x := by
      calc _ ≤ ‖orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace‖ ^ 2 * jetNormSq 9 (v - infinitesimalGaugeAction e c ξ) x := h2
        _ ≤ 1 * jetNormSq 9 (v - infinitesimalGaugeAction e c ξ) x := by gcongr
        _ = _ := one_mul _
    have h9 : jetNormSq 9 ξ x ≤ Cξ * jetNormSq 9 (v - infinitesimalGaugeAction e c ξ) x := h5
    have h10 : C9' * Mρ ^ 2 * jetNormSq 9 ξ x ≤ C9' * Mρ ^ 2 * (Cξ * jetNormSq 9 (v - infinitesimalGaugeAction e c ξ) x) := by gcongr
    rw [e0, hCΦ]
    nlinarith
  have iv := integrableOn_jetNormSq hU ((orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hvU) hJc hJU 8
  have ip := integrableOn_jetNormSq hU hpU hJc hJU 9
  have iξ := integrableOn_jetNormSq hU hξU hJc hJU 9
  have iΦ := integrableOn_jetNormSq hU ((orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hvU) hJc hJU 9
  have f1 := setIntegral_le_mul_of_le hJc iv ip Cv pv
  have f2 := setIntegral_le_mul_of_le hJc iξ ip Cξ pξ
  have f3 := setIntegral_le_mul_of_le hJc iΦ ip CΦ pΦ
  have fp := integralJetNormSq_nonneg (annularBox 1 (R + 9 / 4) (R + 5)) 9 (v - infinitesimalGaugeAction e c ξ)
  have hCv0 : 0 ≤ Cv := by positivity
  have hCξ0 : 0 ≤ Cξ := by positivity
  have hCΦ0 : 0 ≤ CΦ := by positivity
  unfold integralJetNormSq
  refine ⟨?_, ?_, ?_⟩
  · refine f1.trans ?_; gcongr; linarith
  · refine f2.trans ?_; gcongr; linarith
  · refine f3.trans ?_; gcongr; linarith

end MonopoleEquations.UnitaryPerturbationJetBounds
