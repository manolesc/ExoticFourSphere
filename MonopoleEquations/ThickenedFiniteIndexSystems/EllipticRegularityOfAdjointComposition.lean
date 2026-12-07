import MonopoleEquations.ThickenedFiniteIndexSystems.AdjointCompositionRegularity
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace AdjointCompositionRegularity
open InnerProductScale

variable {S' L : Type} [AddCommGroup S'] [Module ℝ S'] [AddCommGroup L] [Module ℝ L]

theorem hasEllipticRegularity_of_comp_eq_comp (hE : ContinuousExtensionProperties) (hI : IndexCalculus) {σ' : InnerProductScale S'} {lam : InnerProductScale L}
    {B : S' →ₗ[ℝ] S'} {D : L →ₗ[ℝ] L} {i : L →ₗ[ℝ] S'} {p : S' →ₗ[ℝ] L}
    (hB : HasEllipticRegularity σ' σ' 2 B) (hBinv : ∀ k, (σ'.continuousExtension σ' (k + 2) k B).IsInvertible)
    (hO : IsOrderZeroWithAdjoint lam σ' i p) (hpi : ∀ ξ, p (i ξ) = ξ) (hBi : B ∘ₗ i = i ∘ₗ D)
    (hpB : p ∘ₗ B = D ∘ₗ p) (hDbdd : ∀ k, lam.IsBoundedLinear lam (k + 2) k D) (hDind : algebraicIndex D = 0) :
    HasEllipticRegularity lam lam 2 D := by
  have hpi' : p ∘ₗ i = LinearMap.id := by ext ξ; simp [hpi]
  have pi1 : ∀ j, σ'.continuousExtension lam j j p ∘L lam.continuousExtension σ' j j i = 1 := fun j => by
    rw [← continuousExtension_comp hE (hO.bounded j) (hO.adjoint_bounded j), hpi']; exact continuousExtension_id hE j
  have sq1 : ∀ k, σ'.continuousExtension lam k k p ∘L σ'.continuousExtension σ' (k + 2) k B =
      lam.continuousExtension lam (k + 2) k D ∘L σ'.continuousExtension lam (k + 2) (k + 2) p := fun k =>
    continuousExtension_comp_eq_of_comp_eq hE (hB.isBoundedLinear k) (hO.adjoint_bounded k) (hO.adjoint_bounded (k + 2)) (hDbdd k) hpB
  have sq2 : ∀ k, lam.continuousExtension σ' k k i ∘L lam.continuousExtension lam (k + 2) k D =
      σ'.continuousExtension σ' (k + 2) k B ∘L lam.continuousExtension σ' (k + 2) (k + 2) i := fun k =>
    continuousExtension_comp_eq_of_comp_eq hE (hDbdd k) (hO.bounded k) (hO.bounded (k + 2)) (hB.isBoundedLinear k) hBi.symm
  have sqi : ∀ j k, k ≤ j → lam.continuousExtension σ' k k i ∘L lam.inclusion j k = σ'.inclusion j k ∘L lam.continuousExtension σ' j j i :=
    fun j k hkj => continuousExtension_comp_eq_of_comp_eq hE (isBoundedLinear_id_of_le hE hkj) (hO.bounded k) (hO.bounded j) (isBoundedLinear_id_of_le hE hkj) rfl
  have sqp : ∀ j k, k ≤ j → σ'.continuousExtension lam k k p ∘L σ'.inclusion j k = lam.inclusion j k ∘L σ'.continuousExtension lam j j p :=
    fun j k hkj => continuousExtension_comp_eq_of_comp_eq hE (isBoundedLinear_id_of_le hE hkj) (hO.adjoint_bounded k) (hO.adjoint_bounded j) (isBoundedLinear_id_of_le hE hkj) rfl
  refine ⟨hDbdd, fun k => ?_, fun k x y h => ?_⟩
  · obtain ⟨e, he⟩ := hBinv k
    let G := σ'.continuousExtension lam (k + 2) (k + 2) p ∘L (e.symm : σ'.CompletedLevel k →L[ℝ] σ'.CompletedLevel (k + 2)) ∘L
      lam.continuousExtension σ' k k i
    have h1 : Function.LeftInverse G (lam.continuousExtension lam (k + 2) k D) := fun x => by
      have := congrArg (fun f => f x) (sq2 k)
      simp only [ContinuousLinearMap.comp_apply] at this
      simp only [G, ContinuousLinearMap.comp_apply, this, ← he, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply]
      exact congrArg (fun f => f x) (pi1 (k + 2))
    have h2 : Function.RightInverse G (lam.continuousExtension lam (k + 2) k D) := fun y => by
      have := congrArg (fun f => f ((e.symm : σ'.CompletedLevel k →L[ℝ] σ'.CompletedLevel (k + 2)) (lam.continuousExtension σ' k k i y)))
        (sq1 k)
      rw [← he] at this
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply] at this
      simp only [G, ContinuousLinearMap.comp_apply]
      exact this.symm.trans (congrArg (fun f => f y) (pi1 k))
    have hinv : (lam.continuousExtension lam (k + 2) k D).IsInvertible :=
      ⟨ContinuousLinearEquiv.equivOfInverse _ G h1 h2, rfl⟩
    obtain ⟨hf, hi⟩ := (hI _ _ _).1 hinv
    exact ⟨hf, by rw [hi, hDind]⟩
  · have hx : σ'.continuousExtension σ' (k + 2) k B (lam.continuousExtension σ' (k + 2) (k + 2) i x) =
        σ'.inclusion (k + 1) k (lam.continuousExtension σ' (k + 1) (k + 1) i y) := by
      have a := congrArg (fun f => f x) (sq2 k)
      have b := congrArg (fun f => f y) (sqi (k + 1) k (Nat.le_succ k))
      simp only [ContinuousLinearMap.comp_apply] at a b
      rw [← a, h, b]
    obtain ⟨z', hz'⟩ := hB.exists_inclusion_eq_of_extension_eq_inclusion k _ _ hx
    refine ⟨σ'.continuousExtension lam (k + 1 + 2) (k + 1 + 2) p z', ?_⟩
    have b := congrArg (fun f => f z') (sqp (k + 1 + 2) (k + 2) (by omega))
    simp only [ContinuousLinearMap.comp_apply] at b
    rw [← b, hz']
    exact congrArg (fun f => f x) (pi1 (k + 2))

end AdjointCompositionRegularity
end MonopoleEquations
