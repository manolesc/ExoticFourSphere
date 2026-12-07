import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularityOfAdjointComposition
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open InnerProductScale AdjointCompositionRegularity

theorem operatorTimesAdjointHypoelliptic_of_indexCalculus [Fact ContinuousExtensionProperties] [Fact EllipticRangeKernelDecomposition] [Fact HypoellipticConsequences] [Fact HypoellipticLowerOrderPerturbation] [Fact IndexCalculus] :
    OperatorTimesAdjointHypoelliptic := by
  intro S _ _ σ S' _ _ σ' L _ _ lam T Ts i p hσ hσ' hlam hEll hO hpi h1 h2
  have hE : ContinuousExtensionProperties := Fact.out
  have hI : IndexCalculus := Fact.out
  have adjT := hEll.overdetermined_elliptic.inner_apply_eq_inner_adjoint
  obtain ⟨hT, -, hc1, hi1⟩ := (Fact.out : EllipticRangeKernelDecomposition) S σ S' σ' T Ts hσ hσ' hEll
  obtain ⟨hTs, -, hc2, hi2⟩ := (Fact.out : EllipticRangeKernelDecomposition) S' σ' S σ Ts T hσ' hσ ⟨hEll.adjoint_overdetermined_elliptic, hEll.overdetermined_elliptic⟩
  have hA0 : algebraicIndex (T ∘ₗ Ts) = 0 := algebraicIndex_comp_adjoint_eq_zero adjT hc1 hc2
  have hA : HasEllipticRegularity σ' σ' 2 (T ∘ₗ Ts) := hasEllipticRegularity_comp_adjoint hE hI hT hTs (by rw [hA0, hi1, hi2]; ring)
  obtain ⟨hB, hB0, -⟩ := (Fact.out : HypoellipticLowerOrderPerturbation) S' σ' S' σ' 1 (T ∘ₗ Ts) (offDiagonalCorrection T Ts i p) hσ' hσ' hA
    (offDiagonalCorrection_isBoundedLinear T Ts i p hE hO h1 h2)
  have hB2 : HasEllipticRegularity σ' σ' 2 (T ∘ₗ Ts + offDiagonalCorrection T Ts i p) := hB
  have HS := (Fact.out : HypoellipticConsequences) S' σ' S' σ' 2 _ hσ' hσ' hB2
  have hBinj := injective_add_offDiagonalCorrection T Ts i p adjT hO
  have hBinv : ∀ k, (σ'.continuousExtension σ' (k + 2) k (T ∘ₗ Ts + offDiagonalCorrection T Ts i p)).IsInvertible := fun k =>
    (hI _ _ _).2.1 (hB2.isFiniteIndex_and_index_eq k).1 (by rw [(hB2.isFiniteIndex_and_index_eq k).2, hB0, hA0])
      (Or.inl (LinearMap.ker_eq_bot.mpr ((HS.2.2.2.2.2.1 k).2 hBinj)))
  have hBbij : Function.Bijective (T ∘ₗ Ts + offDiagonalCorrection T Ts i p) := (HS.2.2.2.1 0).1 (hBinv 0)
  have hBi := add_offDiagonalCorrection_comp_eq_comp T Ts i p hpi
  have hpB := comp_add_offDiagonalCorrection_eq_comp T Ts i p hpi
  set B := T ∘ₗ Ts + offDiagonalCorrection T Ts i p with hBdef
  set D : L →ₗ[ℝ] L := p ∘ₗ T ∘ₗ Ts ∘ₗ i + LinearMap.id with hDdef
  have hDbij : Function.Bijective D := by
    refine ⟨fun ξ η h => ?_, fun f => ?_⟩
    · have e := congrArg i h
      rw [← LinearMap.comp_apply i D, ← LinearMap.comp_apply i D, ← hBi,
        LinearMap.comp_apply, LinearMap.comp_apply] at e
      have := congrArg p (hBbij.1 e)
      rwa [hpi, hpi] at this
    · obtain ⟨v, hv⟩ := hBbij.2 (i f)
      refine ⟨p v, ?_⟩
      rw [← LinearMap.comp_apply D p, ← hpB, LinearMap.comp_apply, hv, hpi]
  have hDind : algebraicIndex D = 0 := by
    unfold algebraicIndex
    rw [LinearMap.ker_eq_bot.mpr hDbij.1, LinearMap.range_eq_top.mpr hDbij.2]
    have : Subsingleton (L ⧸ (⊤ : Submodule ℝ L)) :=
      ⟨fun a b => Submodule.Quotient.induction_on _ a fun x => Submodule.Quotient.induction_on _ b
        fun y => (Submodule.Quotient.eq _).2 trivial⟩
    simp [Module.finrank_zero_of_subsingleton]
  have hDbdd : ∀ k, lam.IsBoundedLinear lam (k + 2) k D := fun k =>
    isBoundedLinear_add hE (isBoundedLinear_comp hE (isBoundedLinear_comp hE (isBoundedLinear_comp hE (hO.bounded (k + 2)) (hTs.isBoundedLinear (k + 1)))
      (hT.isBoundedLinear k)) (hO.adjoint_bounded k)) (isBoundedLinear_id_of_le hE (by omega))
  have hDH : HasEllipticRegularity lam lam 2 D := hasEllipticRegularity_of_comp_eq_comp hE hI hB2 hBinv hO hpi hBi hpB hDbdd hDind
  have hK : ∀ k, lam.IsBoundedLinear lam (k + 1) k ((-1 : ℝ) • LinearMap.id) := fun k => by
    have h0 : lam.IsBoundedLinear lam (k + 1) k (0 : L →ₗ[ℝ] L) := ⟨0, fun u => by simp [InnerProductScale.levelNorm]⟩
    simpa using isBoundedLinear_add_smul hE (-1) h0 (isBoundedLinear_id_of_le hE (Nat.le_succ k))
  obtain ⟨hΔ, hΔind, -⟩ := (Fact.out : HypoellipticLowerOrderPerturbation) L lam L lam 1 D ((-1 : ℝ) • LinearMap.id)
    hlam hlam hDH hK
  have e : D + (-1 : ℝ) • LinearMap.id = p ∘ₗ T ∘ₗ Ts ∘ₗ i := by
    ext ξ; simp [hDdef]
  rw [e] at hΔ hΔind
  refine ⟨hΔ, by rw [hΔind, hDind], ?_⟩
  ext ξ
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  refine ⟨fun hξ => σ.eq_zero_of_inner_self_eq_zero _ ?_, fun hξ => by rw [hξ, map_zero, map_zero]⟩
  rw [← adjT, σ'.inner_symm, hO.inner_apply_eq_inner_adjoint, hξ]
  simp

instance instFactSecondOrderOperatorHypoelliptic
    [Fact ContinuousExtensionProperties] [Fact EllipticRangeKernelDecomposition] [Fact HypoellipticConsequences] [Fact HypoellipticLowerOrderPerturbation] [Fact IndexCalculus] :
    Fact OperatorTimesAdjointHypoelliptic := ⟨operatorTimesAdjointHypoelliptic_of_indexCalculus⟩

end MonopoleEquations
