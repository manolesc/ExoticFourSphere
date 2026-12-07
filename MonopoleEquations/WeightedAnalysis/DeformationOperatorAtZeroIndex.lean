import MonopoleEquations.WeightedAnalysis.FiniteRankLimitCompletion
open scoped Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorAtZero

variable {SX SY SL SV SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST]

theorem equationDeriv_zero (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST) (t : ℝ) : 𝒮.equationDeriv t 0 = 𝒮.equationLinear t := by
  simp [ScaledGaugeSliceSystem.equationDeriv]

theorem gaugeFixing_zero (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST) (t : ℝ) : 𝒮.gaugeFixing t 0 = 𝒮.gaugeFixingLinear t := by
  simp [ScaledGaugeSliceSystem.gaugeFixing]

theorem deformationOperator_zero_eq_splitting_comp [Fact SliceCompletionValues] [Fact RegularitySplitTarget] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST) (hV : 𝒮.IsWellPosed) (J : Set ℝ)
    (G : Type) [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G) (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2))
    (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (t : ℝ) {SW : Type} [AddCommGroup SW] [Module ℝ SW] (σW : InnerProductScale SW)
    (pY : SW →ₗ[ℝ] SY) (pM : SW →ₗ[ℝ] SV) (iY : SY →ₗ[ℝ] SW) (iM : SV →ₗ[ℝ] SW) (T : SX →ₗ[ℝ] SW)
    (hσW : σW.IsAdmissible) (hSp : σW.OrthogonalSplitting 𝒮.equationScale 𝒮.sliceScale pY pM iY iM) (hT : InnerProductScale.HasEllipticRegularity 𝒮.configScale σW 1 T)
    (hpYT : pY ∘ₗ T = 𝒮.equationLinear t) (hDT : pM ∘ₗ T = 𝒮.gaugeFixingLinear t) :
    index (𝒢.deformationOperator t 0) = InnerProductScale.algebraicIndex T ∧ ∃ e : σW.CompletedLevel 7 ≃L[ℝ] (𝒮.equationScale.CompletedLevel 7 × 𝒮.sliceScale.CompletedLevel 7),
      (∀ x, e x = (σW.continuousExtension 𝒮.equationScale 7 7 pY x, σW.continuousExtension 𝒮.sliceScale 7 7 pM x)) ∧
      (∀ y z, e.symm (y, z) = 𝒮.equationScale.continuousExtension σW 7 7 iY y + 𝒮.sliceScale.continuousExtension σW 7 7 iM z) ∧
      𝒢.deformationOperator t 0 = (e : σW.CompletedLevel 7 →L[ℝ] 𝒮.equationScale.CompletedLevel 7 × 𝒮.sliceScale.CompletedLevel 7) ∘L 𝒮.configScale.continuousExtension σW (7 + 1) 7 T := by
  have hF := (Fact.out : RegularitySplitTarget) SX 𝒮.configScale SW σW SY 𝒮.equationScale SV 𝒮.sliceScale T pY pM iY iM hV.isAdmissible_config hσW hV.isAdmissible_equation hV.isAdmissible_gaugeFixing hSp hT 7
  obtain ⟨-, -, -, -, -, hDF, hδ⟩ :=
    ((Fact.out : SliceCompletionValues) _ _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR).2.2.2.2 t 0
  have h0 : 𝒢.deformationOperator t 0 = (𝒮.configScale.continuousExtension 𝒮.equationScale (7 + 1) 7 (pY ∘ₗ T)).prod (𝒮.configScale.continuousExtension 𝒮.sliceScale (7 + 1) 7 (pM ∘ₗ T)) := by
    rw [hpYT, hDT, ← equationDeriv_zero, ← gaugeFixing_zero, ← hDF, ← hδ, map_zero]; rfl
  obtain ⟨e, he, hes, hcomp⟩ := hF.2.2
  refine ⟨by rw [h0]; exact hF.1.2, e, he, hes, ?_⟩
  rw [h0, hcomp T (hT.isBoundedLinear 7)]

theorem index_deformationOperator_eq_zero [Fact SliceCompletionValues] [Fact RegularitySplitTarget] [Fact SliceCompletionFiniteIndex] [Fact HypoellipticLowerOrderPerturbation] [Fact IndexHomotopyAndSymmetry]
    (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST) (hV : 𝒮.IsWellPosed) (J : Set ℝ) (G : Type) [Group G]
    (𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (7 + 1)) (𝒮.equationScale.CompletedLevel 7) (𝒮.infinitesimalScale.CompletedLevel (7 + 2)) (𝒮.sliceScale.CompletedLevel 7) G) (val : G → 𝒮.algebraScale.CompletedLevel (7 + 2))
    (hR : 𝒮.IsLevelCompletion 7 J 𝒢 val) (t : ℝ) (hOri : 𝒮.IsComplexOrientableAt t) (x : 𝒮.configScale.CompletedLevel (7 + 1)) :
    index (𝒢.deformationOperator t x) = 0 := by
  obtain ⟨SW, inst1, inst2, σW, pY, pM, iY, iM, T₀, B, K, -, -, hσW, hSp, hpYT, hDT, hK, hB, hHy, hind, -⟩ :=
    hOri
  have hHy1 : InnerProductScale.HasEllipticRegularity 𝒮.configScale σW 1 (T₀ + B) := by
    have := hHy 1 ⟨zero_le_one, le_rfl⟩; rwa [one_smul] at this
  have hAdd := (Fact.out : HypoellipticLowerOrderPerturbation) SX 𝒮.configScale SW σW 0 (T₀ + B) K hV.isAdmissible_config hσW hHy1 (fun k => hK k)
  have hId := ((Fact.out : IndexHomotopyAndSymmetry) SX 𝒮.configScale SW σW hV.isAdmissible_config hσW).1 T₀ B hB hHy
  rw [((Fact.out : SliceCompletionFiniteIndex) _ _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR).2.1 t t x 0,
    (deformationOperator_zero_eq_splitting_comp 𝒮 hV J G 𝒢 val hR t σW pY pM iY iM (T₀ + B + K) hσW hSp hAdd.1 hpYT hDT).1, hAdd.2.1, hId, hind]

end DeformationOperatorAtZero
end MonopoleEquations
