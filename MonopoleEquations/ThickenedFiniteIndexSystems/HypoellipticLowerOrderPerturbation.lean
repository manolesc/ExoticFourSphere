import MonopoleEquations.ThickenedFiniteIndexSystems.IndexContinuousExtension
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace NormScaleExtension
open InnerProductScale

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem isFiniteRankLimit_continuousExtension_of_lower_order [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] (σ : InnerProductScale S) (σ' : InnerProductScale S')
    (hσ : σ.IsAdmissible) (d : ℕ) (K : S →ₗ[ℝ] S') (hK : ∀ k, σ.IsBoundedLinear σ' (k + d) k K) (k : ℕ) :
    IsFiniteRankLimit (σ.continuousExtension σ' (k + (d + 1)) k K) := by
  rw [continuousExtension_eq_comp_inclusion σ σ' (hK k) (by omega : k + d ≤ k + (d + 1))]
  have hi : IsFiniteRankLimit (σ.inclusion (k + (d + 1)) (k + d)) :=
    ((Fact.out : InclusionProperties) S σ).2.1 hσ.hasCompactEmbedding _ _ (by omega)
  exact ((Fact.out : ApproximableIsClosedIdeal) (σ.CompletedLevel (k + (d + 1))) (σ.CompletedLevel (k + d)) (σ'.CompletedLevel k)).2.2.2.2.1 _ _ hi

end NormScaleExtension

open NormScaleExtension InnerProductScale in
theorem hypoellipticLowerOrderPerturbation_holds [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact IndexStability] : HypoellipticLowerOrderPerturbation := by
  intro S _ _ σ S' _ _ σ' d P K hσ hσ' hP hK
  have hKb : ∀ k, σ.IsBoundedLinear σ' (k + (d + 1)) k K := fun k => isBoundedLinear_of_le σ σ' (hK k) (by omega)
  have hc : ∀ k, IsFiniteRankLimit (σ.continuousExtension σ' (k + (d + 1)) k K) := isFiniteRankLimit_continuousExtension_of_lower_order σ σ' hσ d K hK
  have hadd : ∀ k, σ.IsBoundedLinear σ' (k + (d + 1)) k (P + K) ∧
      σ.continuousExtension σ' (k + (d + 1)) k (P + K) = σ.continuousExtension σ' (k + (d + 1)) k P + σ.continuousExtension σ' (k + (d + 1)) k K :=
    fun k => continuousExtension_add σ σ' (hP.isBoundedLinear k) (hKb k)
  have hfr : ∀ k, IsFiniteIndex (σ.continuousExtension σ' (k + (d + 1)) k (P + K)) ∧
      index (σ.continuousExtension σ' (k + (d + 1)) k (P + K)) = algebraicIndex P := by
    intro k
    rw [(hadd k).2]
    have hcomp : IsCompactOperator (σ.continuousExtension σ' (k + (d + 1)) k K) :=
      ((Fact.out : ApproximableIsClosedIdeal) (σ.CompletedLevel (k + (d + 1))) (σ'.CompletedLevel k) (σ'.CompletedLevel k)).2.2.2.2.2.2.2.1 _ (hc k)
    have h := ((Fact.out : IndexStability) (σ.CompletedLevel (k + (d + 1))) (σ'.CompletedLevel k) _ (hP.isFiniteIndex_and_index_eq k).1).2.1 _ hcomp
    exact ⟨h.1, h.2.trans (hP.isFiniteIndex_and_index_eq k).2⟩
  have hreg : ∀ k (x : σ.CompletedLevel (k + (d + 1))) (y : σ'.CompletedLevel (k + 1)),
      σ.continuousExtension σ' (k + (d + 1)) k (P + K) x = σ'.inclusion (k + 1) k y →
      ∃ z : σ.CompletedLevel (k + 1 + (d + 1)), σ.inclusion (k + 1 + (d + 1)) (k + (d + 1)) z = x := by
    intro k x y hxy
    have hb1 : σ.IsBoundedLinear σ' (k + (d + 1)) (k + 1) K := by
      have := hK (k + 1)
      rw [show k + 1 + d = k + (d + 1) by omega] at this
      exact this
    have e1 : σ'.inclusion (k + 1) k (σ.continuousExtension σ' (k + (d + 1)) (k + 1) K x) =
        σ.continuousExtension σ' (k + (d + 1)) k K x :=
      (congrArg (fun T => T x) (continuousExtension_eq_inclusion_comp σ σ' hb1 (Nat.le_succ k))).symm
    apply hP.exists_inclusion_eq_of_extension_eq_inclusion k x (y - σ.continuousExtension σ' (k + (d + 1)) (k + 1) K x)
    rw [(hadd k).2, add_apply] at hxy
    rw [map_sub, e1, ← hxy, add_sub_cancel_right]
  have hind : algebraicIndex (P + K) = algebraicIndex P := by
    rw [← (hfr 0).2]
    exact (index_continuousExtension_eq_algebraicIndex σ σ' (d + 1) (P + K) hσ hσ' (fun k => (hadd k).1) hreg 0 (hfr 0).1.isClosed_range
      (hfr 0).1.finiteDimensional_cokernel).symm
  exact ⟨⟨fun k => (hadd k).1, fun k => ⟨(hfr k).1, (hfr k).2.trans hind.symm⟩, hreg⟩, hind, hc⟩

instance instFactHypoellipticLowerOrderPerturbation
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact IndexStability] : Fact HypoellipticLowerOrderPerturbation :=
  ⟨hypoellipticLowerOrderPerturbation_holds⟩

end MonopoleEquations
