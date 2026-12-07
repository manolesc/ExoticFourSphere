import MonopoleEquations.ThinTubeGluing.PerturbationJetNormDifferenceBound
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.UnitaryPerturbationJetBounds
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
theorem jetNormSq_congr_of_eqOn {f g : RealFourSpace → A} {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) (h : EqOn f g U)
    (k : ℕ) : jetNormSq k f x = jetNormSq k g x := by
  have he : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h
  unfold jetNormSq
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]

theorem integralJetNormSq_zero (K : Set RealFourSpace) (k : ℕ) : integralJetNormSq K k (fun _ : RealFourSpace => (0 : A)) = 0 := by
  have : ∀ x, jetNormSq k (fun _ : RealFourSpace => (0 : A)) x = 0 := fun x => by
    unfold jetNormSq
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simp
  simp [integralJetNormSq, this]
end

theorem firstOrderOp_add {T T' : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup T']
    [NormedSpace ℝ T'] (a1 a2 : RealFourSpace → (RealFourSpace →L[ℝ] T) →L[ℝ] T') (b1 b2 : RealFourSpace → T →L[ℝ] T') (f : RealFourSpace → T) (x : RealFourSpace) :
    firstOrderOp (fun y => a1 y + a2 y) (fun y => b1 y + b2 y) f x = firstOrderOp a1 b1 f x + firstOrderOp a2 b2 f x := by
  simp only [firstOrderOp, ContinuousLinearMap.add_apply]; abel

def compMatterProjectionL : (MatterSpace →L[ℝ] EquationSpace) →L[ℝ] (FieldSpace →L[ℝ] EquationSpace) :=
  (ContinuousLinearMap.compL ℝ FieldSpace MatterSpace EquationSpace).flip (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace)

def farZoneLinearOperator (m : RealFourSpace → MatterSpace →L[ℝ] MatterSpace →L[ℝ] EquationSpace) (φ : RealFourSpace → MatterSpace) (v : RealFourSpace → FieldSpace) (y : RealFourSpace) : FieldSpace →L[ℝ] EquationSpace :=
  compMatterProjectionL (m y (φ y)) - quadraticPartCLM (v y)

theorem farZoneLinearOperator_apply (m : RealFourSpace → MatterSpace →L[ℝ] MatterSpace →L[ℝ] EquationSpace) (φ : RealFourSpace → MatterSpace) (v : RealFourSpace → FieldSpace) (y : RealFourSpace) (w : FieldSpace) :
    farZoneLinearOperator m φ v y w = m y (φ y) w.snd - bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings (v y) w := by
  simp only [farZoneLinearOperator, compMatterProjectionL, ContinuousLinearMap.sub_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, quadraticPartCLM_apply]
  rfl

theorem contDiffOn_farZoneLinearOperator {U : Set RealFourSpace} {m : RealFourSpace → MatterSpace →L[ℝ] MatterSpace →L[ℝ] EquationSpace} {φ : RealFourSpace → MatterSpace} {v : RealFourSpace → FieldSpace}
    (hm : ContDiffOn ℝ ∞ m U) (hφ : ContDiffOn ℝ ∞ φ U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (farZoneLinearOperator m φ v) U := by
  exact (compMatterProjectionL.contDiff.comp_contDiffOn (hm.clm_apply hφ)).sub
    (quadraticPartCLM.contDiff.comp_contDiffOn hv)

theorem iteratedFDerivNormLeUpTo_farZoneLinearOperator {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) {m : RealFourSpace → MatterSpace →L[ℝ] MatterSpace →L[ℝ] EquationSpace}
    {φ : RealFourSpace → MatterSpace} {v : RealFourSpace → FieldSpace} (hm : ContDiffOn ℝ ∞ m U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hv : ContDiffOn ℝ ∞ v U) {ε' Am : ℝ} (h1 : IteratedFDerivNormLeUpTo φ x 8 ε') (h2 : IteratedFDerivNormLeUpTo v x 8 ε') (h3 : IteratedFDerivNormLeUpTo m x 8 Am) :
    IteratedFDerivNormLeUpTo (farZoneLinearOperator m φ v) x 8 (ε' * (‖compMatterProjectionL‖ * (2 ^ 8 * Am) + ‖quadraticPartCLM‖)) := by
  have hmφ_sm : ContDiffOn ℝ ∞ (fun y => m y (φ y)) U := hm.clm_apply hφ
  have hmφ0 := iteratedFDerivNormLeUpTo_bilinear (ContinuousLinearMap.id ℝ (MatterSpace →L[ℝ] MatterSpace →L[ℝ] EquationSpace)) hU hm hφ hx h3 h1
  have hAm := h3.nonneg
  have hε' := h1.nonneg
  have hmφ : IteratedFDerivNormLeUpTo (fun y => m y (φ y)) x 8 (2 ^ 8 * ε' * Am) := hmφ0.mono le_rfl (by
    have hn := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := MatterSpace →L[ℝ] MatterSpace →L[ℝ] EquationSpace)
    have : 0 ≤ 2 ^ 8 * Am * ε' := by positivity
    nlinarith)
  have hc := iteratedFDerivNormLeUpTo_continuousLinearMap_comp compMatterProjectionL (contDiffAt_of_contDiffOn_of_isOpen hU hmφ_sm hx) hmφ
  have hq := iteratedFDerivNormLeUpTo_continuousLinearMap_comp quadraticPartCLM (contDiffAt_of_contDiffOn_of_isOpen hU hv hx) h2
  have hs := iteratedFDerivNormLeUpTo_sub (contDiffAt_of_contDiffOn_of_isOpen hU (compMatterProjectionL.contDiff.comp_contDiffOn hmφ_sm) hx) (contDiffAt_of_contDiffOn_of_isOpen hU (quadraticPartCLM.contDiff.comp_contDiffOn hv) hx) hc hq
  exact hs.mono le_rfl (le_of_eq (by ring))

theorem iteratedFDerivNormLeUpTo_comp {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace}
    (hx : x ∈ U) {Lf : RealFourSpace → FieldSpace →L[ℝ] EquationSpace} {aF : RealFourSpace → T →L[ℝ] FieldSpace} (hL : ContDiffOn ℝ ∞ Lf U)
    (ha : ContDiffOn ℝ ∞ aF U) {A B : ℝ} (h1 : IteratedFDerivNormLeUpTo Lf x 8 A) (h2 : IteratedFDerivNormLeUpTo aF x 8 B) :
    IteratedFDerivNormLeUpTo (fun y => (Lf y).comp (aF y)) x 8 (2 ^ 8 * A * B) := by
  have := iteratedFDerivNormLeUpTo_bilinear (ContinuousLinearMap.compL ℝ T FieldSpace EquationSpace) hU hL ha hx h1 h2
  have hA := h1.nonneg
  have hB := h2.nonneg
  refine this.mono le_rfl ?_
  have hn := ContinuousLinearMap.norm_compL_le ℝ T FieldSpace EquationSpace
  have : 0 ≤ 2 ^ 8 * A * B := by positivity
  calc ‖ContinuousLinearMap.compL ℝ T FieldSpace EquationSpace‖ * 2 ^ 8 * A * B = ‖ContinuousLinearMap.compL ℝ T FieldSpace EquationSpace‖ * (2 ^ 8 * A * B) := by ring
    _ ≤ 1 * (2 ^ 8 * A * B) := by gcongr
    _ = 2 ^ 8 * A * B := one_mul _

end MonopoleEquations.UnitaryPerturbationJetBounds

namespace MonopoleEquations.UnitaryPerturbationJetBounds
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

theorem jetNormSq_equationInclusion_comp_le {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {g : RealFourSpace → T →L[ℝ] EquationSpace} {x : RealFourSpace}
    (hg : ContDiffAt ℝ ∞ g x) : jetNormSq 8 (fun y => equationInclusion.comp (g y)) x ≤ jetNormSq 8 g x := by
  have e : (fun y => equationInclusion.comp (g y)) = fun y => (ContinuousLinearMap.compL ℝ T EquationSpace DeformationTarget equationInclusion) (g y) :=
    funext fun y => (ContinuousLinearMap.compL_apply (f := equationInclusion) (g := g y)).symm
  have hn : ‖ContinuousLinearMap.compL ℝ T EquationSpace DeformationTarget equationInclusion‖ ≤ 1 := by
    calc _ ≤ ‖ContinuousLinearMap.compL ℝ T EquationSpace DeformationTarget‖ * ‖equationInclusion‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * 1 := mul_le_mul (ContinuousLinearMap.norm_compL_le ℝ T EquationSpace DeformationTarget) norm_equationInclusion_le_one (norm_nonneg _)
          zero_le_one
      _ = 1 := one_mul 1
  rw [e]
  refine (jetNormSq_comp_clm_le _ hg 8).trans ?_
  have h0 := jetNormSq_nonneg 8 g x
  have h2 : ‖ContinuousLinearMap.compL ℝ T EquationSpace DeformationTarget equationInclusion‖ ^ 2 ≤ 1 := by
    rw [sq]; exact mul_le_one₀ hn (norm_nonneg _) hn
  exact mul_le_of_le_one_left h0 h2

theorem jetNormSq_add_equationInclusion_comp_le {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace}
    (hx : x ∈ U) {aT : RealFourSpace → T →L[ℝ] DeformationTarget} {Lf : RealFourSpace → FieldSpace →L[ℝ] EquationSpace} {aF : RealFourSpace → T →L[ℝ] FieldSpace}
    (haT : ContDiffAt ℝ ∞ aT x) (hLf : ContDiffOn ℝ ∞ Lf U) (haF : ContDiffOn ℝ ∞ aF U) {s A B : ℝ}
    (hT : jetNormSq 8 aT x ≤ s) (hL : IteratedFDerivNormLeUpTo Lf x 8 A) (hA : IteratedFDerivNormLeUpTo aF x 8 B)
    (hsmall : (((8 : ℕ) : ℝ) + 1) * (2 ^ 8 * A * B) ^ 2 ≤ s) :
    jetNormSq 8 (fun y => aT y + equationInclusion.comp ((Lf y).comp (aF y))) x ≤ 4 * s := by
  have haE : ContDiffOn ℝ ∞ (fun y => (Lf y).comp (aF y)) U := hLf.clm_comp haF
  have hE := iteratedFDerivNormLeUpTo_comp hU hx hLf haF hL hA
  have h1 := jetNormSq_le_of_iteratedFDerivNormLeUpTo hE
  have h2 := jetNormSq_equationInclusion_comp_le (contDiffAt_of_contDiffOn_of_isOpen hU haE hx)
  have h3 := jetNormSq_add_le (f := aT) (g := fun y => equationInclusion.comp ((Lf y).comp (aF y))) haT
    ((contDiffAt_const (c := equationInclusion)).clm_comp (contDiffAt_of_contDiffOn_of_isOpen hU haE hx)) 8
  linarith

theorem symbolFrameOperator_sub_firstOrderOp_eq_zero [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] {y : Fin 4 → ℝ} {δ R : ℝ} {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace} {ε : ℝ} {L : DeckLattice}
    {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace} {c v : RealFourSpace → FieldSpace} {κ : ℝ} {ξ : RealFourSpace → GaugeAlgebra}
    (h : IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ) {b0 : RealFourSpace → FieldSpace →L[ℝ] DeformationTarget}
    (hT0 : ∀ (w : RealFourSpace → FieldSpace) x, DifferentiableAt ℝ w x → deformationOperator branchedCoverMetric.orthonormalFrame N₀ (pullback z) w x = symbolFrameOperator branchedCoverMetric.orthonormalFrame deformationSymbol b0 w x)
    {aT : RealFourSpace → (RealFourSpace →L[ℝ] FieldSpace) →L[ℝ] DeformationTarget} {bT : RealFourSpace → FieldSpace →L[ℝ] DeformationTarget}
    (hTeq : ∀ (w : RealFourSpace → FieldSpace), ∀ x ∈ tube ρ, DifferentiableAt ℝ w x →
      deformationOperator e N c w x = deformationOperator branchedCoverMetric.orthonormalFrame N₀ (pullback z) w x - firstOrderOp aT bT w x)
    {m : RealFourSpace → MatterSpace →L[ℝ] MatterSpace →L[ℝ] EquationSpace} {aF : RealFourSpace → (RealFourSpace →L[ℝ] FieldSpace) →L[ℝ] FieldSpace} {bF : RealFourSpace → FieldSpace →L[ℝ] FieldSpace}
    {x : RealFourSpace} (hx : x ∈ farAnnulus R) (hxρ : x ∈ tube ρ)
    (hrem : linearizationError N (spinorPart c) (spinorPart v) x = m x (spinorPart v x) (spinorPart v x))
    (hrel : v x = firstOrderOp aF bF (v - infinitesimalGaugeAction e c ξ) x) :
    symbolFrameOperator branchedCoverMetric.orthonormalFrame deformationSymbol b0 (v - infinitesimalGaugeAction e c ξ) x - firstOrderOp (fun y => aT y + equationInclusion.comp ((farZoneLinearOperator m (spinorPart v) v y).comp (aF y)))
      (fun y => bT y + equationInclusion.comp ((farZoneLinearOperator m (spinorPart v) v y).comp (bF y))) (v - infinitesimalGaugeAction e c ξ) x = 0 := by
  have hd : DifferentiableAt ℝ (v - infinitesimalGaugeAction e c ξ) x :=
    (h.contDiffOn_sub_infinitesimalGaugeAction.contDiffAt ((isOpen_tube ρ).mem_nhds hxρ)).differentiableAt (by simp)
  have e1 : symbolFrameOperator branchedCoverMetric.orthonormalFrame deformationSymbol b0 (v - infinitesimalGaugeAction e c ξ) x - firstOrderOp aT bT (v - infinitesimalGaugeAction e c ξ) x = equationInclusion (periodicLinearizedEquations e N c v x) := by
    rw [← hT0 _ x hd, ← h.deformationOperator_sub_infinitesimalGaugeAction x (farAnnulus_subset_tube R hx), hTeq _ x hxρ hd]
  have e2 : firstOrderOp (fun y => equationInclusion.comp ((farZoneLinearOperator m (spinorPart v) v y).comp (aF y)))
      (fun y => equationInclusion.comp ((farZoneLinearOperator m (spinorPart v) v y).comp (bF y))) (v - infinitesimalGaugeAction e c ξ) x =
      equationInclusion (farZoneLinearOperator m (spinorPart v) v x (firstOrderOp aF bF (v - infinitesimalGaugeAction e c ξ) x)) := by
    simp only [firstOrderOp, ContinuousLinearMap.comp_apply, map_add]
  have e3 : farZoneLinearOperator m (spinorPart v) v x (firstOrderOp aF bF (v - infinitesimalGaugeAction e c ξ) x) = periodicLinearizedEquations e N c v x := by
    rw [← hrel, farZoneLinearOperator_apply, h.linearizedEquations_eq_remainder_sub_quadraticTerm x hxρ, hrem]
    rfl
  rw [firstOrderOp_add, ← sub_sub, e1, e2, e3, sub_self]

end MonopoleEquations.UnitaryPerturbationJetBounds
