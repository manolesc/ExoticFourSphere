import MonopoleEquations.WeightedAnalysis.DeformationMassPartRescaling
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.FibreMassTerm
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

variable (D : CouplingPath)

theorem eq_zero_of_massTerm_eq_zero (hL : LinearizedCrossTermAndMassBound) (hD : D.IsAdmissible) (u : FieldSpace) (hu : D.massTerm u = 0) : u = 0 := by
  obtain ⟨δ, hδ, μ, hμ, hB⟩ := hL.2 D.firstCoupling D.secondCoupling (by linarith [hD.one_le_firstCoupling]) (by linarith [hD.two_lt_secondCoupling])
  have hN : NearBasePointOrbit δ basePointSpinor := ⟨1, one_mem _, by simp [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one, hδ]⟩
  have hb := hB basePointSpinor hN (fieldCouplingScale D.sqrtTwiceCoupling u)
  have m0 : bifundamentalDoubletFirstRep.infinitesimalActionDual basePointSpinor u.snd = 0 := by
    have e := massTerm_fst_fst D u
    rw [hu] at e
    exact eq_zero_of_couplingScale_sqrtTwiceCoupling_eq_zero D hD _ (neg_eq_zero.1 e.symm)
  have m2 : ∀ k, bifundamentalDoubletFirstRep.polarizedMomentMap k basePointSpinor u.snd = 0 := fun k => by
    have e := massTerm_fst_snd D u k
    rw [hu] at e
    exact eq_zero_of_couplingScale_sqrtTwiceCoupling_eq_zero D hD _ (neg_eq_zero.1 e.symm)
  have hLM : deformationMassPart (doubletCouplings D.firstCoupling D.secondCoupling) basePointSpinor (fieldCouplingScale D.sqrtTwiceCoupling u) = 0 := by
    apply deformationTarget_ext
    · rw [deformationMassPart_fst_fst, fieldCouplingScale_snd, m0]; simp
    · intro k; rw [deformationMassPart_fst_snd, fieldCouplingScale_snd, m2]; simp
    · have e := massTerm_snd_eq_sum_symbol_gaugeAction D u
      rw [hu] at e
      rw [deformationMassPart_snd]
      exact e.symm
  rw [hLM] at hb
  have h0 : deformationWeightedInner (doubletCouplings D.firstCoupling D.secondCoupling) 0 0 = 0 := by simp [deformationWeightedInner, couplingWeightedInner]
  rw [h0] at hb
  have hsq : ‖fieldCouplingScale D.sqrtTwiceCoupling u‖ ^ 2 ≤ 0 := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos hμ hc]
  have hn : ‖fieldCouplingScale D.sqrtTwiceCoupling u‖ = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hsq (sq_nonneg _))
  have hz : fieldCouplingScale D.sqrtTwiceCoupling u = 0 := norm_eq_zero.1 hn
  apply fieldSpace_ext
  · intro i
    have e := fieldCouplingScale_fst D.sqrtTwiceCoupling u i
    rw [hz] at e
    exact eq_zero_of_couplingScale_sqrtTwiceCoupling_eq_zero D hD _ e.symm
  · have e := fieldCouplingScale_snd D.sqrtTwiceCoupling u
    rw [hz] at e
    exact e.symm

theorem massTerm_injective (hL : LinearizedCrossTermAndMassBound) (hD : D.IsAdmissible) : Function.Injective D.massTerm := by
  intro u v h
  have := eq_zero_of_massTerm_eq_zero D hL hD (u - v) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.1 this

theorem adjoint_massTerm_injective (hS : SymbolComplexStructureProperties) (hinj : Function.Injective D.massTerm) :
    Function.Injective (ContinuousLinearMap.adjoint (𝕜 := ℝ) D.massTerm) := by
  refine (injective_iff_map_eq_zero (ContinuousLinearMap.adjoint (𝕜 := ℝ) D.massTerm)).2 fun w hw => ?_
  have hb : D.massTerm (symbolAdjoint 0 w) = 0 := by
    refine ext_inner_left ℝ fun x => ?_
    rw [inner_zero_right]
    calc ⟪x, D.massTerm (symbolAdjoint 0 w)⟫ = ⟪symbol 0 (symbolAdjoint 0 x), D.massTerm (symbolAdjoint 0 w)⟫ := by rw [symbol_zero_symbolAdjoint_zero hS]
      _ = ⟪symbol 0 (symbolAdjoint 0 w), D.massTerm (symbolAdjoint 0 x)⟫ := inner_symbol_zero_massTerm_comm D _ _
      _ = ⟪w, D.massTerm (symbolAdjoint 0 x)⟫ := by rw [symbol_zero_symbolAdjoint_zero hS]
      _ = ⟪ContinuousLinearMap.adjoint (𝕜 := ℝ) D.massTerm w, symbolAdjoint 0 x⟫ :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = 0 := by rw [hw, inner_zero_left]
  have h2 : symbolAdjoint 0 w = 0 := hinj (hb.trans (map_zero D.massTerm).symm)
  rw [← symbol_zero_symbolAdjoint_zero hS w, h2, map_zero]

end MonopoleEquations.FibreMassTerm

namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath FibreMassTerm

theorem massTermProperties_holds [Fact FieldComponentProperties] [Fact SymbolComplexStructureProperties] [Fact FrameChangeActionProperties] [Fact LinearizedCrossTermAndMassBound] : MassTermProperties := by
  intro D hD
  have hF : FieldComponentProperties := Fact.out
  have hS : SymbolComplexStructureProperties := Fact.out
  have hA : FrameChangeActionProperties := Fact.out
  have hL : LinearizedCrossTermAndMassBound := Fact.out
  exact ⟨massTerm_injective D hL hD, adjoint_massTerm_injective D hS (massTerm_injective D hL hD), massTerm_comp_fieldNegationSymmetry D hF hS hA, inner_symbol_massTerm_symm D hS, inner_symbolAdjoint_adjoint_massTerm_symm D hS, massTerm_comp_fieldMassComplexStructure D hS,
    isAdjointPair_quaternionicSymbolAdjoint_comp_massTerm D hS, rescaled_deformationMassPart_eq_smul_massTerm D⟩

instance instFactMassTermProperties
    [Fact FieldComponentProperties] [Fact SymbolComplexStructureProperties] [Fact FrameChangeActionProperties] [Fact LinearizedCrossTermAndMassBound] : Fact MassTermProperties := ⟨massTermProperties_holds⟩

end MonopoleEquations
