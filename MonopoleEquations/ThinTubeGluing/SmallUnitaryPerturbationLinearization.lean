import MonopoleEquations.ThinTubeGluing.EquivariantBoxJetBounds
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.UnitaryPerturbationJetBounds
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable [hO : Fact DeformationOperatorCalculus] {y : Fin 4 → ℝ} {δ R : ℝ} {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace} {ε : ℝ} {L : DeckLattice}
  {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace} {c v : RealFourSpace → FieldSpace} {κ : ℝ} {ξ : RealFourSpace → GaugeAlgebra}
include hO

theorem IsSmallUnitaryPerturbation.contDiffOn_infinitesimalGaugeAction (h : IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ) : ContDiffOn ℝ ∞ (infinitesimalGaugeAction e c ξ) (tube ρ) := by
  obtain ⟨-, -, -, -, hξ, -⟩ := hO.out.2 e (tube ρ) N c h.isExactZeroNearModel.frame_isSmoothOn h.isExactZeroNearModel.isTubeBackground.contDiffOn_rhs h.contDiffOn_exactZero h.isExactZeroNearModel.isTubeBackground.map_groupAction
  exact (hξ ξ h.isBalancedSliceCorrection.contDiffOn).1

theorem IsSmallUnitaryPerturbation.linearizedEquations_infinitesimalGaugeAction (h : IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ) :
    ∀ x ∈ tube ρ, periodicLinearizedEquations e N c (infinitesimalGaugeAction e c ξ) x = 0 := by
  obtain ⟨-, -, -, -, hξ, -⟩ := hO.out.2 e (tube ρ) N c h.isExactZeroNearModel.frame_isSmoothOn h.isExactZeroNearModel.isTubeBackground.contDiffOn_rhs h.contDiffOn_exactZero h.isExactZeroNearModel.isTubeBackground.map_groupAction
  exact (hξ ξ h.isBalancedSliceCorrection.contDiffOn).2 h.isExactZeroNearModel.solvesOn

theorem IsSmallUnitaryPerturbation.contDiffOn_sub_infinitesimalGaugeAction (h : IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ) : ContDiffOn ℝ ∞ (v - infinitesimalGaugeAction e c ξ) (tube ρ) :=
  h.contDiffOn_perturbation.sub h.contDiffOn_infinitesimalGaugeAction

theorem IsSmallUnitaryPerturbation.linearizedEquations_eq_remainder_sub_quadraticTerm (h : IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ) :
    ∀ x ∈ tube ρ, periodicLinearizedEquations e N c v x = linearizationError N (spinorPart c) (spinorPart v) x - quadraticPartCLM (v x) (v x) := by
  intro x hx
  obtain ⟨-, -, -, hv, -⟩ := hO.out.2 e (tube ρ) N c h.isExactZeroNearModel.frame_isSmoothOn h.isExactZeroNearModel.isTubeBackground.contDiffOn_rhs h.contDiffOn_exactZero h.isExactZeroNearModel.isTubeBackground.map_groupAction
  obtain ⟨-, -, -, hvx⟩ := hv v h.contDiffOn_perturbation
  obtain ⟨-, h1, h2, -⟩ := hvx x hx
  have s1 := h.isUnitaryPerturbedZero.solvesOn_add.2 x hx
  have s2 := h.isExactZeroNearModel.solvesOn.2 x hx
  rw [h2, quadraticPartCLM_apply]
  have e3 : ((c + v) x).snd = (c x).snd + (v x).snd := rfl
  rw [e3] at s1
  rw [s1, s2] at h1
  have h1' : periodicLinearizedEquations e 0 c v x = N x ((c x).snd + (v x).snd) - N x (c x).snd - bifundamentalDoubletFirstRep.equationQuadraticPart firstRepCouplings (v x) (v x) := by
    rw [h1]; abel
  rw [h1']
  simp only [linearizationError, spinorPart]
  abel

theorem IsSmallUnitaryPerturbation.deformationOperator_sub_infinitesimalGaugeAction (h : IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ) :
    ∀ x ∈ tube (R + 6), deformationOperator e N c (v - infinitesimalGaugeAction e c ξ) x = equationInclusion (periodicLinearizedEquations e N c v x) := by
  intro x hx6
  have hx : x ∈ tube ρ := tube_mono h.add_six_lt_radius.le hx6
  obtain ⟨-, -, -, hv, -⟩ := hO.out.2 e (tube ρ) N c h.isExactZeroNearModel.frame_isSmoothOn h.isExactZeroNearModel.isTubeBackground.contDiffOn_rhs h.contDiffOn_exactZero h.isExactZeroNearModel.isTubeBackground.map_groupAction
  obtain ⟨-, -, -, hix⟩ := hv (infinitesimalGaugeAction e c ξ) h.contDiffOn_infinitesimalGaugeAction
  obtain ⟨-, -, -, hχ⟩ := hix x hx
  have key := hχ (fun _ => (-1 : ℝ)) v contDiffOn_const h.contDiffOn_perturbation
  have ef : (fun y => (-1 : ℝ) • infinitesimalGaugeAction e c ξ y + v y) = v - infinitesimalGaugeAction e c ξ := by
    funext y; simp only [Pi.sub_apply, neg_one_smul]; abel
  have ed : ∀ i, e.directionalDeriv i (fun _ : RealFourSpace => (-1 : ℝ)) x = 0 := fun i => by simp [Frame.directionalDeriv]
  rw [ef] at key
  simp only [ed, zero_smul, Finset.sum_const_zero, add_zero, neg_one_smul] at key
  have hl := h.linearizedEquations_infinitesimalGaugeAction x hx
  refine withLp_prod_ext (withLp_prod_ext ?_ ?_) ?_
  · exact h.isBalancedSliceCorrection.balancedGaugeCondition_eq_zero x hx6
  · rw [key]
    show -(periodicLinearizedEquations e N c (infinitesimalGaugeAction e c ξ) x).fst + (periodicLinearizedEquations e N c v x).fst = (periodicLinearizedEquations e N c v x).fst
    rw [hl]; simp
  · rw [key]
    show -(periodicLinearizedEquations e N c (infinitesimalGaugeAction e c ξ) x).snd + (periodicLinearizedEquations e N c v x).snd = (periodicLinearizedEquations e N c v x).snd
    rw [hl]; simp

end
end MonopoleEquations.UnitaryPerturbationJetBounds

namespace MonopoleEquations.UnitaryPerturbationJetBounds
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

theorem exists_pos_le_volumeDensity [Fact CoverCoordinateDeckProperties] (K : Set RealFourSpace) (hK : IsCompact K) : ∃ m > 0, ∀ x ∈ K, m ≤ branchedCoverMetric.volumeDensity (planeComplexCoord x) := by
  rcases K.eq_empty_or_nonempty with hE | hne
  · exact ⟨1, one_pos, fun x hx => by simp [hE] at hx⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne continuous_volumeDensity_complexCoord.continuousOn
    exact ⟨branchedCoverMetric.volumeDensity (planeComplexCoord x₀), volumeDensity_complexCoord_pos x₀, fun x hx => hmin hx⟩

section
variable [hO : Fact DeformationOperatorCalculus] [hE : Fact DeformationOperatorDeckEquivariance] {y : Fin 4 → ℝ} {δ R : ℝ} {z : ℂ → FieldSpace}
  {N₀ : RealFourSpace → MatterSpace → EquationSpace} {ε : ℝ} {L : DeckLattice} {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace} {c v : RealFourSpace → FieldSpace} {κ : ℝ}
  {ξ : RealFourSpace → GaugeAlgebra}

theorem IsSmallUnitaryPerturbation.isDeckEquivariantField_infinitesimalGaugeAction (h : IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ) (hu : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    IsDeckEquivariantField L ρ (typeIsotropy y) (infinitesimalGaugeAction e c ξ) :=
  ((hE.out L ρ e N h.isExactZeroNearModel.isTubeBackground).2 (typeIsotropy y) hu c h.contDiffOn_exactZero h.isExactZeroNearModel.isDeckEquivariantField).2.2.2.2.2.2.2.1 ξ h.isBalancedSliceCorrection.contDiffOn h.isBalancedSliceCorrection.isDeckEquivariantGaugeAlgebra

theorem IsSmallUnitaryPerturbation.isDeckEquivariantField_sub (h : IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ) (hu : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    IsDeckEquivariantField L ρ (typeIsotropy y) (v - infinitesimalGaugeAction e c ξ) := fun x hx => by
  obtain ⟨a1, a2⟩ := h.isUnitaryPerturbedZero.isDeckEquivariantField x hx
  obtain ⟨b1, b2⟩ := h.isDeckEquivariantField_infinitesimalGaugeAction hu x hx
  refine ⟨?_, ?_⟩
  · simp only [Pi.sub_apply]; rw [a1, b1, map_sub]
  · simp only [Pi.sub_apply]; rw [a2, b2]

theorem IsSmallUnitaryPerturbation.isDeckInvariant_norm_sq_sub (h : IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ) (hu : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    IsDeckInvariant L ρ (fun x => ‖(v - infinitesimalGaugeAction e c ξ) x‖ ^ 2) :=
  (((hE.out L ρ e N h.isExactZeroNearModel.isTubeBackground).2 (typeIsotropy y) hu c h.contDiffOn_exactZero h.isExactZeroNearModel.isDeckEquivariantField).2.2.2.2.2.2.1 _ h.contDiffOn_sub_infinitesimalGaugeAction (h.isDeckEquivariantField_sub hu)).1
end

theorem exists_integralJetNormSq_zero_sub_le [Fact DeformationOperatorCalculus] [Fact DeformationOperatorDeckEquivariance] [hB : Fact NormalizedIntegralProperties] [Fact CoverCoordinateDeckProperties] (R : ℝ) (hR : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ {y : Fin 4 → ℝ} {δ : ℝ} {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace} {ε : ℝ} {L : DeckLattice} {ρ : ℝ}
      {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace} {c v : RealFourSpace → FieldSpace} {κ : ℝ} {ξ : RealFourSpace → GaugeAlgebra},
      IsSmallUnitaryPerturbation y δ R z N₀ ε L ρ e N c v κ ξ → typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) → ε ≤ 1 →
      0 ≤ κ ∧ integralJetNormSq (box 2 (R + 11 / 2)) 0 (v - infinitesimalGaugeAction e c ξ) ≤ C * κ := by
  obtain ⟨m, hm, hmK⟩ := exists_pos_le_volumeDensity (box 2 (R + 11 / 2)) (isCompact_box _ _)
  refine ⟨36 / m, by positivity, ?_⟩
  intro y δ z N₀ ε L ρ e N c v κ ξ h hu hε
  set p := v - infinitesimalGaugeAction e c ξ with hp
  set u : RealFourSpace → ℝ := fun x => ‖p x‖ ^ 2 with hu_def
  have huc : ContinuousOn u (tube ρ) := (h.contDiffOn_sub_infinitesimalGaugeAction.continuousOn.norm).pow 2
  have hun : ∀ x ∈ tube ρ, 0 ≤ u x := fun x _ => sq_nonneg _
  have hρ := h.add_six_lt_radius
  have PB1 := hB.out L ρ u huc hun 0 (R + 6) (by linarith)
  have PB2 := hB.out L ρ u huc hun (R + 11 / 2) (R + 6) (by linarith)
  have PB3 := hB.out L ρ u huc hun 0 (R + 11 / 2) (by linarith)
  have hadd := PB1.2.2.1 (R + 11 / 2) (by linarith) (by linarith)
  have n2 := PB2.1
  have hsmall : L.normalizedIntegral 0 (R + 6) u ≤ κ := h.isBalancedSliceCorrection.normalizedIntegral_sq_le
  have hκ : 0 ≤ κ := by linarith [PB1.1]
  refine ⟨hκ, ?_⟩
  have hbox := PB3.2.2.2.2.2.2.2 (h.isDeckInvariant_norm_sq_sub hu) 0 0 2 2 (by norm_num) (by norm_num)
  have hS : {x : RealFourSpace | |x 1 - 0| ≤ 2 ∧ |x 3 - 0| ≤ 2 ∧ 0 ≤ threeHalvesRadius x ∧ threeHalvesRadius x ≤ R + 11 / 2} = box 2 (R + 11 / 2) := by
    ext x; simp only [box, mem_setOf_eq, sub_zero]
    constructor
    · rintro ⟨a, b, -, d⟩; exact ⟨a, b, d⟩
    · rintro ⟨a, b, d⟩; exact ⟨a, b, threeHalvesRadius_nonneg x, d⟩
  rw [hS] at hbox
  have hmesh : L.mesh ≤ 1 := h.mesh_le.trans hε
  have hmesh0 : 0 < L.mesh := (deckLattice_area_pos_and_mesh_pos L).2
  have hK := isCompact_box 2 (R + 11 / 2)
  have hKT : box 2 (R + 11 / 2) ⊆ tube ρ := box_subset_tube_of_lt (by linarith)
  have i1 : IntegrableOn u (box 2 (R + 11 / 2)) := (huc.mono hKT).integrableOn_compact hK
  have i2 : IntegrableOn (fun x => u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) (box 2 (R + 11 / 2)) :=
    ((huc.mono hKT).mul continuous_volumeDensity_complexCoord.continuousOn).integrableOn_compact hK
  have hint := setIntegral_le_mul_of_le hK i1 i2 (1 / m) (fun x hx => by
    have h1 := hmK x hx
    have h2 : 0 ≤ u x := sq_nonneg _
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm]
    nlinarith)
  have hfn : integralJetNormSq (box 2 (R + 11 / 2)) 0 p = ∫ x in box 2 (R + 11 / 2), u x := by
    simp only [integralJetNormSq, jetNormSq_zero, hu_def]
  have hnI : L.normalizedIntegral 0 (R + 11 / 2) u ≤ κ := by linarith
  have hnI0 : 0 ≤ L.normalizedIntegral 0 (R + 11 / 2) u := PB3.1
  have h36 : 4 * (2 + L.mesh) * (2 + L.mesh) ≤ 36 := by nlinarith
  have hfin : (∫ x in box 2 (R + 11 / 2), u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ≤ 36 * κ := by
    calc (∫ x in box 2 (R + 11 / 2), u x * branchedCoverMetric.volumeDensity (planeComplexCoord x)) ≤ 4 * (2 + L.mesh) * (2 + L.mesh) * L.normalizedIntegral 0 (R + 11 / 2) u := hbox
      _ ≤ 36 * L.normalizedIntegral 0 (R + 11 / 2) u := by gcongr
      _ ≤ 36 * κ := by gcongr
  rw [hfn]
  calc (∫ x in box 2 (R + 11 / 2), u x) ≤ 1 / m * ∫ x in box 2 (R + 11 / 2), u x * branchedCoverMetric.volumeDensity (planeComplexCoord x) := hint
    _ ≤ 1 / m * (36 * κ) := by gcongr
    _ = 36 / m * κ := by ring

end MonopoleEquations.UnitaryPerturbationJetBounds
