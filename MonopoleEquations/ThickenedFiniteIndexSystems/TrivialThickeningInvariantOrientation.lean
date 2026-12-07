import MonopoleEquations.ThickenedFiniteIndexSystems.TrivialThickeningIsAdmissible
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TrivialThickeningValidity
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G) {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (ε : ℝ)

section
variable {E F E' F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']

omit [CompleteSpace E] [CompleteSpace F] in
theorem isInvertible_prodMap {A : E →L[ℝ] F} {B : E' →L[ℝ] F'} (hA : A.IsInvertible) (hB : B.IsInvertible) :
    (A.prodMap B).IsInvertible := by
  obtain ⟨e, rfl⟩ := hA; obtain ⟨e', rfl⟩ := hB
  exact ⟨e.prodCongr e', by ext <;> simp⟩

omit [CompleteSpace E] [CompleteSpace F] in
theorem isInvertible_conjugate {B : E →L[ℝ] F} (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (hB : B.IsInvertible) :
    (conjugate a b B).IsInvertible := by
  unfold conjugate
  exact ContinuousLinearMap.isInvertible_equiv.comp (hB.comp ContinuousLinearMap.isInvertible_equiv)

omit [CompleteSpace E] [CompleteSpace F] in
theorem isInvertible_one : (1 : E →L[ℝ] E).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩

theorem isFiniteRankLimit_sub_of_relativeSign_eq_one (hC : ApproximableIsClosedIdeal) {S T : E →L[ℝ] F} (hS : S.IsInvertible) (h : relativeSign S T = 1) :
    IsFiniteRankLimit (T - S) := by
  unfold relativeSign compactPerturbationSign at h
  split_ifs at h with hj
  have hm := hj.target_mem
  have := isFiniteRankLimit_clm_comp hC S hm.2
  have e : S ∘L (S.inverse ∘L T - 1) = T - S := by
    ext v; simp [hS.self_apply_inverse]
  rwa [e] at this

end

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] [Group G] in
theorem coe_prodRealCoordinateZeroEquiv (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ((prodRealCoordinateZeroEquiv F : (F × RealCoordinateSpace 0) →L[ℝ] F)) = ContinuousLinearMap.fst ℝ F (RealCoordinateSpace 0) := rfl

theorem invariantOrientation_trivialThickening (hC : ApproximableIsClosedIdeal) (hI : IndexCalculus) (hS : IndexStability) (hRs : RelativeSignCalculus) (hO : 𝒢.IsOpenInvariant O)
    (hOΩ : O ⊆ 𝒢.domain) (hP : ∀ i, 𝒢.IsEquivariantPerturbation O (σ i)) (hV : 𝒢.IsAdmissible)
    (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hOri : 𝒢.InvariantOrientation 0 R) : (𝒢.trivialThickening σ O ε).InvariantOrientation N (trivialThickeningOrientation R N) where
  continuousOn := by
    have hsub : Prod.fst '' (𝒢.trivialThickening σ O ε).domain ⊆ Prod.fst '' 𝒢.domain := by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨(z.1, z.2.1), hOΩ hz.1, rfl⟩
    exact (continuousOn_const.clm_comp (hOri.continuousOn.mono hsub)).prod_mapL ℝ continuousOn_const
  isInvertible_and_isFiniteRankLimit_sub t x h := by
    obtain ⟨hRi, hRc⟩ := hOri.isInvertible_and_isFiniteRankLimit_sub t x.1 (hOΩ h.1)
    have hp1 : (t, x.1) ∈ O := h.1
    refine ⟨isInvertible_prodMap (ContinuousLinearMap.isInvertible_equiv.comp hRi :
      ((prodRealCoordinateZeroEquiv (Y × L') : ((Y × L') × RealCoordinateSpace 0) →L[ℝ] (Y × L')) ∘L R t).IsInvertible)
      (isInvertible_one (E := RealCoordinateSpace N)), ?_⟩
    have hTR : IsFiniteRankLimit (𝒢.deformationOperator t x.1 - ContinuousLinearMap.fst ℝ (Y × L') (RealCoordinateSpace 0) ∘L R t) := by
      have := isFiniteRankLimit_clm_comp hC (ContinuousLinearMap.fst ℝ (Y × L') (RealCoordinateSpace 0)) hRc
      convert this using 1; ext v <;> simp
    rw [deformationOperator_trivialThickening 𝒢 σ O ε t x (differentiableAt_of_contDiffOn_uncurry 𝒢.fieldEquation hV.isOpen_domain hV.contDiffOn_equation (hOΩ hp1))
      (fun i => differentiableAt_of_contDiffOn_uncurry (σ i) hO.1 (hP i).contDiffOn hp1)]
    have e : (𝒢.deformationOperator t x.1 ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N) +
        (-perturbationDeriv σ t x).prod (0 : (X × RealCoordinateSpace N) →L[ℝ] L')).prod (0 : (X × RealCoordinateSpace N) →L[ℝ] RealCoordinateSpace N) - trivialThickeningOrientation R N t =
        ((𝒢.deformationOperator t x.1 - ContinuousLinearMap.fst ℝ (Y × L') (RealCoordinateSpace 0) ∘L R t) ∘L
          ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N) + (-perturbationDeriv σ t x).prod (0 : (X × RealCoordinateSpace N) →L[ℝ] L')).prod
          (-ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N)) := by
      ext v <;> (simp [trivialThickeningOrientation]; try abel)
    rw [e]
    exact isFiniteRankLimit_prod hC (isFiniteRankLimit_add hC (isFiniteRankLimit_comp_clm hC _ hTR) (isFiniteRankLimit_prod hC (isFiniteRankLimit_neg hC
      (isFiniteRankLimit_perturbationDeriv σ hC t x fun i => (hP i).isFiniteRankLimit_fderiv t x.1 hp1)) isFiniteRankLimit_zero)) (isFiniteRankLimit_of_finiteDimensional_codomain hC _)
  relativeSign_conjugate_eq_one t x g h := by
    have hR1 := hOri.relativeSign_conjugate_eq_one t x.1 g (hOΩ h.1)
    obtain ⟨hRi, -⟩ := hOri.isInvertible_and_isFiniteRankLimit_sub t x.1 (hOΩ h.1)
    set b : (Y × L') ≃L[ℝ] (Y × L') := (𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g) with hb
    set R' := conjugate (𝒢.configurationAction g) (b.prodCongr (.refl ℝ (RealCoordinateSpace 0))) (R t) with hR'
    have hR'i : R'.IsInvertible := isInvertible_conjugate _ _ hRi
    have hc : IsFiniteRankLimit (R' - R t) := isFiniteRankLimit_sub_of_relativeSign_eq_one hC hRi hR1
    set S : X →L[ℝ] (Y × L') := ContinuousLinearMap.fst ℝ (Y × L') (RealCoordinateSpace 0) ∘L R t with hSdef
    have hSi : S.IsInvertible := (ContinuousLinearMap.isInvertible_equiv.comp hRi :
      ((prodRealCoordinateZeroEquiv (Y × L') : ((Y × L') × RealCoordinateSpace 0) →L[ℝ] (Y × L')) ∘L R t).IsInvertible)
    have e1 : S = conjugate (.refl ℝ X) (prodRealCoordinateZeroEquiv (Y × L')) (R t) := by ext v <;> simp [conjugate, hSdef]
    have e2 : conjugate (𝒢.configurationAction g) b S = conjugate (.refl ℝ X) (prodRealCoordinateZeroEquiv (Y × L')) R' := by
      ext v <;> simp [conjugate, hSdef, hR']
    have hSc : IsFiniteRankLimit (conjugate (𝒢.configurationAction g) b S - S) := by
      have := isFiniteRankLimit_clm_comp hC (ContinuousLinearMap.fst ℝ (Y × L') (RealCoordinateSpace 0)) hc
      convert this using 1; ext v <;> simp [conjugate, hSdef, hR']
    have k1 : relativeSign S (conjugate (𝒢.configurationAction g) b S) = 1 := by
      rw [e2, e1, ((hRs X ((Y × L') × RealCoordinateSpace 0)).2.2 (R t) R' hRi hR'i hc).2.1 X (Y × L')]
      exact hR1
    have hcji : (conjugate (𝒢.configurationAction g) b S).IsInvertible := isInvertible_conjugate _ _ hSi
    have k2 := ((hRs X (Y × L')).2.2 S _ hSi hcji hSc).2.2.1 (RealCoordinateSpace N) (RealCoordinateSpace N) 1 1 isInvertible_one isInvertible_one
      (by rw [sub_self]; exact isFiniteRankLimit_zero)
    have k3 := (hRs (RealCoordinateSpace N) (RealCoordinateSpace N)).1 1 isInvertible_one
    have e3 : trivialThickeningOrientation R N t = S.prodMap (1 : RealCoordinateSpace N →L[ℝ] RealCoordinateSpace N) := rfl
    have e4 : conjugate ((𝒢.trivialThickening σ O ε).configurationAction g) ((((𝒢.trivialThickening σ O ε).equationAction g).prodCongr ((𝒢.trivialThickening σ O ε).gaugeFixingAction g)).prodCongr
        (.refl ℝ (RealCoordinateSpace N))) (trivialThickeningOrientation R N t) = (conjugate (𝒢.configurationAction g) b S).prodMap (1 : RealCoordinateSpace N →L[ℝ] RealCoordinateSpace N) := by
      rw [e3]; ext v <;> simp [conjugate, ParametrizedGaugeSystem.trivialThickening, hb]
    rw [e4, e3, k2, k1, k3]; rfl

end TrivialThickeningValidity
end MonopoleEquations
