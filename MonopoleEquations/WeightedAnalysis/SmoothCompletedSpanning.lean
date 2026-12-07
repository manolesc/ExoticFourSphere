import MonopoleEquations.WeightedAnalysis.AlgebraicWellPosedness
import MonopoleEquations.WeightedAnalysis.ScaleLevelExtensions
import MonopoleEquations.WeightedAnalysis.RangeOrthogonalComplement
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RangeComplementSpanning
open GaugeFixedEquationRegularity

section
variable {SX SY SL SV SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SV] [Module ℝ SV] [AddCommGroup SA] [Module ℝ SA]
  [AddCommGroup ST] [Module ℝ ST] (𝒮 : ScaledGaugeSliceSystem SX SY SL SV SA ST)

theorem surjective_gaugeFixing_comp_infinitesimalAction (hH : HypoellipticConsequences) (hV : 𝒮.IsWellPosed) (t : ℝ) (u : SX) (hIrr : 𝒮.IsIrreducible t u) :
    Function.Surjective fun ξ => 𝒮.gaugeFixing t u (𝒮.infinitesimalAction t u ξ) := by
  obtain ⟨hHy, hind, hker⟩ := hV.hasEllipticRegularity_gaugeFixing_comp_infinitesimalAction t u
  have hfq : FiniteDimensional ℝ (SV ⧸ LinearMap.range (𝒮.gaugeFixing t u ∘ₗ 𝒮.infinitesimalAction t u)) :=
    (hH SL 𝒮.infinitesimalScale SV 𝒮.sliceScale 2 _ hV.isAdmissible_infinitesimalGauge hV.isAdmissible_gaugeFixing hHy).2.2.1
  have hk : LinearMap.ker (𝒮.gaugeFixing t u ∘ₗ 𝒮.infinitesimalAction t u) = ⊥ := by
    rw [hker]; exact LinearMap.ker_eq_bot.2 hIrr.1
  unfold InnerProductScale.algebraicIndex at hind
  rw [hk, finrank_bot] at hind
  have h0 : Module.finrank ℝ (SV ⧸ LinearMap.range (𝒮.gaugeFixing t u ∘ₗ 𝒮.infinitesimalAction t u)) = 0 := by omega
  have hsub : Subsingleton (SV ⧸ LinearMap.range (𝒮.gaugeFixing t u ∘ₗ 𝒮.infinitesimalAction t u)) := Module.finrank_zero_iff.1 h0
  intro m
  have hm : m ∈ LinearMap.range (𝒮.gaugeFixing t u ∘ₗ 𝒮.infinitesimalAction t u) :=
    (Submodule.Quotient.mk_eq_zero _).1 (Subsingleton.elim _ _)
  obtain ⟨ξ, hξ⟩ := LinearMap.mem_range.1 hm
  exact ⟨ξ, hξ⟩

end

end RangeComplementSpanning

open RangeComplementSpanning GaugeFixedEquationRegularity in
theorem spanningSmoothIffCompleted_holds [Fact SliceCompletionValues] [Fact SliceCompletionSmoothGauge] [Fact SliceCompletionAdmissible] [Fact SliceCompletionFiniteIndex] [Fact SliceSystemBootstrap]
    [Fact OrbitDirectionsEquivariant] [Fact ContinuousExtensionProperties] [Fact EllipticRangeKernelDecomposition] [Fact HypoellipticConsequences] : SpanningSmoothIffCompleted := by
  have hVal : SliceCompletionValues := Fact.out
  have hGa : SliceCompletionSmoothGauge := Fact.out
  have hAdm : SliceCompletionAdmissible := Fact.out
  have hFr : SliceCompletionFiniteIndex := Fact.out
  have hBoot : SliceSystemBootstrap := Fact.out
  have hOT : OrbitDirectionsEquivariant := Fact.out
  have hS : ContinuousExtensionProperties := Fact.out
  have hEH : EllipticRangeKernelDecomposition := Fact.out
  have hH : HypoellipticConsequences := Fact.out
  intro SX SY SL SV SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hV J G _ 𝒢 val hR hJ t ht u hF hIrr
  have hv := (hVal SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR).2.2.2.2 t u
  have hmem : (t, 𝒮.configScale.toCompletedLevel (7 + 1) u) ∈ 𝒢.domain :=
    ((hGa SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR).2 t u).2 ⟨ht, hIrr⟩
  have h𝒢 : 𝒢.IsAdmissible := (hAdm SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR).2 hJ
  have hF0 : 𝒢.fieldEquation t (𝒮.configScale.toCompletedLevel (7 + 1) u) = 0 := by rw [hv.1, hF, map_zero]
  have hz := ((hOT _ _ _ _ _ 𝒢 h𝒢).2.2.2.2 t _ hmem).1 hF0
  have hdfd : ∀ ξ, 𝒮.equationDeriv t u (𝒮.infinitesimalAction t u ξ) = 0 := by
    intro ξ
    apply toCompletedLevel_injective hS 𝒮.equationScale 7
    rw [map_zero, ← continuousExtension_toCompletedLevel hS _ _ hv.2.2.1, ← continuousExtension_toCompletedLevel hS _ _ hv.2.1, ← hv.2.2.2.2.1, ← hv.2.2.2.2.2.1]
    have := congrArg (fun f => f (𝒮.infinitesimalScale.toCompletedLevel (7 + 2) ξ)) hz
    simpa using this
  refine ⟨fun n w => ⟨fun hs => ?_, fun hc y => ?_⟩, fun hE α w horth => ?_⟩
  · have hfred : IsFiniteIndex (𝒢.deformationOperator t (𝒮.configScale.toCompletedLevel (7 + 1) u)) :=
      ((hFr SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR).1 t _).1
    refine forall_exists_add_sum_of_denseRange (𝒢.linearizedEquation t (𝒮.configScale.toCompletedLevel (7 + 1) u)) (𝒢.gaugeFixing t (𝒮.configScale.toCompletedLevel (7 + 1) u)) hfred (𝒮.equationScale.toCompletedLevel 7)
      (denseRange_toCompletedLevel hS _ _) (fun j => 𝒮.equationScale.toCompletedLevel 7 (w j)) (fun s => ?_)
    obtain ⟨v, c, hsv⟩ := hs s
    refine ⟨𝒮.configScale.toCompletedLevel (7 + 1) v, c, ?_⟩
    rw [hsv, map_add, map_sum, hv.2.2.2.2.2.1, continuousExtension_toCompletedLevel hS _ _ hv.2.2.1]
    simp [map_smul]
  · obtain ⟨v, c, hyv⟩ := hc (𝒮.equationScale.toCompletedLevel 7 y)
    obtain ⟨e, he⟩ := h𝒢.isInvertible_gaugeFixing_comp_infinitesimalAction t _ hmem
    set x := 𝒮.configScale.toCompletedLevel (7 + 1) u with hx
    set ξ := e.symm (𝒢.gaugeFixing t x v) with hξ
    have hδd : 𝒢.gaugeFixing t x (𝒢.infinitesimalAction t x ξ) = 𝒢.gaugeFixing t x v := by
      have := congrArg (fun f : _ →L[ℝ] _ => f ξ) he
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at this
      rw [← this, hξ, ContinuousLinearEquiv.apply_symm_apply]
    have hDFd : 𝒢.linearizedEquation t x (𝒢.infinitesimalAction t x ξ) = 0 := by
      have := congrArg (fun f : _ →L[ℝ] _ => f ξ) hz
      simpa using this
    have hδ' : 𝒢.gaugeFixing t x (v - 𝒢.infinitesimalAction t x ξ) = 0 := by rw [map_sub, hδd, sub_self]
    have hDF' : 𝒢.linearizedEquation t x (v - 𝒢.infinitesimalAction t x ξ) = 𝒢.linearizedEquation t x v := by rw [map_sub, hDFd, sub_zero]
    obtain ⟨v'', hv''⟩ := ((hBoot SX SY SL SV SA ST 𝒮 hV 7 le_rfl J).2.2 t u).1 (v - 𝒢.infinitesimalAction t x ξ)
      (y - ∑ j, c j • w j) 0 (by
        rw [← hv.2.2.2.2.2.1, hDF', map_sub, map_sum, hyv]
        simp [map_smul]) (by rw [← hv.2.2.2.2.2.2, hδ', map_zero])
    refine ⟨v'', c, ?_⟩
    apply toCompletedLevel_injective hS 𝒮.equationScale 7
    have h3 := continuousExtension_toCompletedLevel hS _ _ hv.2.2.1 v''
    rw [hv'', ← hv.2.2.2.2.2.1, hDF'] at h3
    rw [map_add, map_sum, ← h3, hyv]
    simp [map_smul]
  · obtain ⟨SW, _, _, σW, pY, pM, iY, iM, T, Ts, hWg, hsp, hell, hY, hM⟩ := hE
    have h1 := hEH SX 𝒮.configScale SW σW T Ts hV.isAdmissible_config hWg hell
    have h2 := hEH SW σW SX 𝒮.configScale Ts T hWg hV.isAdmissible_config ⟨hell.adjoint_overdetermined_elliptic, hell.overdetermined_elliptic⟩
    have hls := surjective_gaugeFixing_comp_infinitesimalAction 𝒮 hH hV t u hIrr
    refine exists_fin_forall_exists_add_sum_of_orthogonal 𝒮.configScale 𝒮.equationScale σW 𝒮.sliceScale T Ts pY pM iY iM (𝒮.equationDeriv t u) (𝒮.infinitesimalAction t u)
      (fun v => by rw [← hY]; rfl) hell.overdetermined_elliptic.inner_apply_eq_inner_adjoint hsp h1.2.2.1 h2.2.1 (fun ξ => ?_) (fun m => ?_) α w horth
    · have := LinearMap.congr_fun hY (𝒮.infinitesimalAction t u ξ)
      rw [LinearMap.comp_apply] at this
      rw [this]; exact hdfd ξ
    · obtain ⟨ξ, hξ⟩ := hls m
      refine ⟨ξ, ?_⟩
      have := LinearMap.congr_fun hM (𝒮.infinitesimalAction t u ξ)
      rw [LinearMap.comp_apply] at this
      simp only at hξ ⊢
      rw [this]; exact hξ

open RangeComplementSpanning in
instance instFactSpanningSmoothIffCompleted
    [Fact SliceCompletionValues] [Fact SliceCompletionSmoothGauge] [Fact SliceCompletionAdmissible] [Fact SliceCompletionFiniteIndex] [Fact SliceSystemBootstrap]
    [Fact OrbitDirectionsEquivariant] [Fact ContinuousExtensionProperties] [Fact EllipticRangeKernelDecomposition] [Fact HypoellipticConsequences] : Fact SpanningSmoothIffCompleted := ⟨spanningSmoothIffCompleted_holds⟩

end MonopoleEquations
