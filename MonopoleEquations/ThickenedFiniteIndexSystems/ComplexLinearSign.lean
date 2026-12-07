import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
import MonopoleEquations.ThickenedFiniteIndexSystems.ComplexStructureDeterminant
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace ComplexStructureDeterminant

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isFiniteRank_smul_sub_comp_comp (J K0 : E →L[ℝ] E) (h : IsFiniteRank K0) :
    IsFiniteRank ((1/2 : ℝ) • (K0 - J ∘L K0 ∘L J)) := by
  have : FiniteDimensional ℝ K0.range := h
  let W : Submodule ℝ E := K0.range ⊔ (K0.range).map (J : E →ₗ[ℝ] E)
  have hW : FiniteDimensional ℝ W := inferInstance
  have hle : ((1/2 : ℝ) • (K0 - J ∘L K0 ∘L J)).range ≤ W := by
    rintro _ ⟨x, rfl⟩
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem ⟨J x, rfl⟩)))
  exact Submodule.finiteDimensional_of_le hle

theorem isInvertible_iff_isUnit (T : E →L[ℝ] E) : T.IsInvertible ↔ IsUnit T := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ E).symm e, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ E u, rfl⟩

theorem exists_pos_isInvertible_of_dist_lt [CompleteSpace E] (T : E →L[ℝ] E) (hT : T.IsInvertible) :
    ∃ δ > 0, ∀ S : E →L[ℝ] E, dist S T < δ → S.IsInvertible := by
  have ho : IsOpen {S : E →L[ℝ] E | IsUnit S} := Units.isOpen
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 ho T ((isInvertible_iff_isUnit T).1 hT)
  exact ⟨δ, hδ, fun S hS => (isInvertible_iff_isUnit S).2 (hb hS)⟩

end ComplexStructureDeterminant

open ComplexStructureDeterminant in
theorem signEqOneOfComplexLinear_holds [Fact ApproximableIsClosedIdeal] [Fact SignFiniteRankEqDetSign] [Fact SignIsLocallyConstantHom] : SignEqOneOfComplexLinear := by
  intro E _ _ _ J hJ T hT hTJ
  obtain ⟨hTi, hTc⟩ := hT
  have hJx : ∀ x, J (J x) = -x := fun x => by
    simpa using congrArg (fun f : E →L[ℝ] E => f x) hJ
  have hTJx : ∀ x, T (J x) = J (T x) := fun x => by
    simpa using congrArg (fun f : E →L[ℝ] E => f x) hTJ
  have hloc := ((Fact.out : SignIsLocallyConstantHom) E).2.2.1 T ⟨hTi, hTc⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
  obtain ⟨δ1, hδ1, hδ1'⟩ := hloc
  obtain ⟨δ2, hδ2, hδ2'⟩ := exists_pos_isInvertible_of_dist_lt T hTi
  set c : ℝ := 1 + ‖J‖ ^ 2 with hc
  have hcpos : 0 < c := by positivity
  set ε : ℝ := min δ1 δ2 / c with hε
  have hεpos : 0 < ε := div_pos (lt_min hδ1 hδ2) hcpos
  obtain ⟨K0, hK0f, hK0d⟩ := Metric.mem_closure_iff.1 hTc ε hεpos
  have hK0f' : IsFiniteRank K0 := hK0f
  set K1 : E →L[ℝ] E := (1/2 : ℝ) • (K0 - J ∘L K0 ∘L J) with hK1
  set T' : E →L[ℝ] E := 1 + K1 with hT'
  have hK1x : ∀ x, K1 x = (1/2 : ℝ) • (K0 x - J (K0 (J x))) := fun x => rfl
  have hK1J : ∀ x, K1 (J x) = J (K1 x) := by
    intro x
    simp only [hK1x, map_neg, map_smul, map_sub, hJx]
    module
  set D : E →L[ℝ] E := K0 - (T - 1) with hD
  have hkey : T' - T = (1/2 : ℝ) • (D - J ∘L D ∘L J) := by
    ext x
    simp only [hT', hD, sub_apply, add_apply,
      one_apply_eq_self, smul_apply,
      ContinuousLinearMap.comp_apply, hK1x, map_sub, hTJx, hJx]
    module
  have hDn : ‖D‖ < ε := by
    rw [hD, ← dist_eq_norm, dist_comm]; exact hK0d
  have hest : ‖T' - T‖ ≤ (1/2 : ℝ) * (‖D‖ + ‖J‖ * ‖D‖ * ‖J‖) := by
    rw [hkey, norm_smul]
    have h1 : ‖D - J ∘L D ∘L J‖ ≤ ‖D‖ + ‖J‖ * ‖D‖ * ‖J‖ := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      calc ‖J ∘L D ∘L J‖ ≤ ‖J‖ * ‖D ∘L J‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖J‖ * (‖D‖ * ‖J‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = ‖J‖ * ‖D‖ * ‖J‖ := by ring
    have : ‖(1/2 : ℝ)‖ = 1/2 := by norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hdist : dist T' T < min δ1 δ2 := by
    rw [dist_eq_norm]
    have hce : c * ε = min δ1 δ2 := by rw [hε]; field_simp
    have hDpos : 0 ≤ ‖D‖ := norm_nonneg _
    have : (1/2 : ℝ) * (‖D‖ + ‖J‖ * ‖D‖ * ‖J‖) = c / 2 * ‖D‖ := by rw [hc]; ring
    rw [← hce]
    calc ‖T' - T‖ ≤ c / 2 * ‖D‖ := this ▸ hest
      _ < c * ε := by nlinarith
  have hT'i : T'.IsInvertible := hδ2' T' (lt_of_lt_of_le hdist (min_le_right _ _))
  have hK1f : IsFiniteRank K1 := isFiniteRank_smul_sub_comp_comp J K0 hK0f'
  have hT'c : IsFiniteRankLimit (T' - 1) := by
    have : T' - 1 = K1 := by rw [hT']; abel
    rw [this]; exact ((Fact.out : ApproximableIsClosedIdeal) E E E).1 K1 hK1f
  have hsgn : compactPerturbationSign T' = compactPerturbationSign T := hδ1' (lt_of_lt_of_le hdist (min_le_left _ _)) ⟨hT'i, hT'c⟩
  rw [← hsgn]
  let V : Submodule ℝ E := K1.range
  haveI : FiniteDimensional ℝ V := hK1f
  have hT'x : ∀ x, T' x = x + K1 x := fun x => rfl
  have hV : ∀ x ∈ V, (T' : E →ₗ[ℝ] E) x ∈ V := by
    rintro _ ⟨y, rfl⟩
    show T' (K1 y) ∈ V
    rw [hT'x]
    exact Submodule.add_mem _ ⟨y, rfl⟩ ⟨K1 y, rfl⟩
  have hVx : ∀ x, T' x - x ∈ V := fun x => by
    rw [hT'x, add_sub_cancel_left]; exact ⟨x, rfl⟩
  have hJV : ∀ x ∈ V, (J : E →ₗ[ℝ] E) x ∈ V := by
    rintro _ ⟨y, rfl⟩
    exact ⟨J y, hK1J y⟩
  refine ((Fact.out : SignFiniteRankEqDetSign) E T' V hV hT'i hVx).2 ?_
  refine det_pos_of_commute_complexStructure_of_injective ((J : E →ₗ[ℝ] E).restrict hJV) _ ?_ ?_ ?_
  · ext ⟨x, hx⟩
    simp [LinearMap.restrict_apply, hJx]
  · ext ⟨x, hx⟩
    simp only [Module.End.mul_apply, LinearMap.restrict_apply, ContinuousLinearMap.coe_coe]
    rw [hT'x, hT'x, hK1J, map_add]
  · intro v w h
    obtain ⟨e, he⟩ := hT'i
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [LinearMap.restrict_apply, ContinuousLinearMap.coe_coe] at h'
    rw [← he] at h'
    exact e.injective h'

instance instFactSignEqOneOfComplexLinear [Fact ApproximableIsClosedIdeal] [Fact SignFiniteRankEqDetSign] [Fact SignIsLocallyConstantHom] :
    Fact SignEqOneOfComplexLinear := ⟨signEqOneOfComplexLinear_holds⟩

end MonopoleEquations
