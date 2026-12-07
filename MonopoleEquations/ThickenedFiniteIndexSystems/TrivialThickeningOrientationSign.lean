import MonopoleEquations.ThickenedFiniteIndexSystems.TrivialThickeningUnipotentRelativeSign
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

set_option maxHeartbeats 1600000 in
theorem det_ne_zero_and_orientationSign_trivialThickening_eq (hC : ApproximableIsClosedIdeal) (hI : IndexCalculus) (hS : IndexStability) (hRs : RelativeSignCalculus) (hOT : OrbitDirectionsEquivariant)
    (hSg : BasisSignWellDefined) (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain) (hP : ∀ i, 𝒢.IsEquivariantPerturbation O (σ i)) (hV : 𝒢.IsAdmissible)
    (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hOri : 𝒢.InvariantOrientation 0 R)
    (t : ℝ) (x : X) (v : RealCoordinateSpace N →L[ℝ] X × RealCoordinateSpace N)
    (hz : (t, x, (0 : RealCoordinateSpace N)) ∈ (𝒢.trivialThickening σ O ε).zeroSet) (hsurj : Function.Surjective (𝒢.linearizedEquation t x))
    (hB : (𝒢.trivialThickening σ O ε).IsKernelBasisModOrbit t (x, 0) v) :
    (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) ∘L v).det ≠ 0 ∧
      (𝒢.trivialThickening σ O ε).orientationSign (trivialThickeningOrientation R N) t (x, 0) v *
        (if 0 < (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) ∘L v).det then 1 else -1) =
        relativeSign (R t) ((𝒢.deformationOperator t x).prod 0) := by
  have hxO : (t, x) ∈ O := hz.1.1
  have hx : (t, x) ∈ 𝒢.domain := hOΩ hxO
  have hF0 : 𝒢.fieldEquation t x = 0 := by
    have := hz.2
    simpa [ParametrizedGaugeSystem.trivialThickening] using this
  have hFd := differentiableAt_of_contDiffOn_uncurry 𝒢.fieldEquation hV.isOpen_domain hV.contDiffOn_equation hx
  have hσd := fun i => differentiableAt_of_contDiffOn_uncurry (σ i) hO.1 (hP i).contDiffOn hxO
  have hDF : (𝒢.trivialThickening σ O ε).linearizedEquation t (x, 0) = 𝒢.linearizedEquation t x ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N) -
      linearCombinationSections σ t x ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) := by
    rw [linearizedEquation_trivialThickening 𝒢 σ O ε t (x, 0) hFd hσd, perturbationDeriv_mk_zero]
  have hd := infinitesimalAction_trivialThickening 𝒢 σ O ε t (x, 0) (differentiableAt_action_expMap 𝒢 hV.contDiff_act_exp t x)
  have hTt : (𝒢.trivialThickening σ O ε).deformationOperator t (x, 0) = 𝒢.deformationOperator t x ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N) +
      (-(linearCombinationSections σ t x ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N))).prod (0 : (X × RealCoordinateSpace N) →L[ℝ] L') := by
    rw [deformationOperator_trivialThickening 𝒢 σ O ε t (x, 0) hFd hσd, perturbationDeriv_mk_zero]
  have hDd : 𝒢.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0 := ((hOT X Y L L' G 𝒢 hV).2.2.2.2 t x hx).1 hF0
  have hT := isInvertible_deformationOperator_of_surjective 𝒢 hC hI hS hOT hV R hOri hx hF0 hsurj
  have hinj := injective_snd_comp_of_isKernelBasisModOrbit 𝒢 σ O ε v hB hd hDF (exists_infinitesimalAction_eq_of_linearizedEquation_eq_zero 𝒢 hV hx hT hDd)
  set A := ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) ∘L v with hA
  set eA : RealCoordinateSpace N ≃L[ℝ] RealCoordinateSpace N :=
    (LinearEquiv.ofInjectiveEndo (A : RealCoordinateSpace N →ₗ[ℝ] RealCoordinateSpace N) hinj).toContinuousLinearEquiv with heAdef
  have heA : (eA : RealCoordinateSpace N →L[ℝ] RealCoordinateSpace N) = A := by ext u; rfl
  set A' : RealCoordinateSpace N →L[ℝ] RealCoordinateSpace N := (eA.symm : RealCoordinateSpace N →L[ℝ] RealCoordinateSpace N) with hA'def
  have hAA'u : ∀ m, A (A' m) = m := fun m => by
    rw [← heA, hA'def]; exact eA.apply_symm_apply m
  have hA'Au : ∀ m, A' (A m) = m := fun m => by
    rw [← heA, hA'def]; exact eA.symm_apply_apply m
  have hAA' : A ∘L A' = 1 := ContinuousLinearMap.ext fun m => hAA'u m
  have hA'A : A' ∘L A = 1 := ContinuousLinearMap.ext fun m => hA'Au m
  have hdet : A.det * A'.det = 1 := by
    have h1 : (A ∘L A').det = A.det * A'.det := by
      show LinearMap.det ((A : RealCoordinateSpace N →ₗ[ℝ] RealCoordinateSpace N) ∘ₗ (A' : RealCoordinateSpace N →ₗ[ℝ] RealCoordinateSpace N)) = _
      exact LinearMap.det_comp _ _
    rw [← h1, hAA']
    simp [ContinuousLinearMap.det]
  have hdA : A.det ≠ 0 := fun h => by rw [h, zero_mul] at hdet; exact zero_ne_one hdet
  refine ⟨hdA, ?_⟩
  have hs : (if 0 < A'.det then (1 : ℤ) else -1) * (if 0 < A.det then 1 else -1) = 1 := by
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; have : A.det ≤ 0 := not_lt.1 h2; nlinarith
    · exfalso; have : A'.det ≤ 0 := not_lt.1 h1; nlinarith
    · rfl
  set P : (X × RealCoordinateSpace N) →L[ℝ] RealCoordinateSpace N := A' ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) with hPdef
  have hPv : P ∘L v = 1 := ContinuousLinearMap.ext fun u => hA'Au u
  have hPd : P ∘L (𝒢.trivialThickening σ O ε).infinitesimalAction t (x, 0) = 0 := by
    rw [hd]; ext ξ; simp [hPdef]
  have hsurjT : Function.Surjective ((𝒢.trivialThickening σ O ε).linearizedEquation t (x, 0)) := fun y => by
    obtain ⟨w, hw⟩ := hsurj y
    exact ⟨(w, 0), by rw [hDF]; simp [hw]⟩
  have hVt := isAdmissible_trivialThickening 𝒢 σ O ε hC hI hS hO hOΩ hP hV
  have hOriN := invariantOrientation_trivialThickening 𝒢 σ O ε hC hI hS hRs hO hOΩ hP hV R hOri
  have hsg := ((hSg (X × RealCoordinateSpace N) Y L L' G (𝒢.trivialThickening σ O ε) hVt N (trivialThickeningOrientation R N) hOriN t (x, 0) hz
    hsurjT).2 v hB).2.1 P hPv hPd
  rw [hsg.2]
  set Tt := (𝒢.trivialThickening σ O ε).deformationOperator t (x, 0) with hTtdef
  set M := Tt.prod (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N)) with hMdef
  have e1 : Tt.prod P = ((1 : (Y × L') →L[ℝ] (Y × L')).prodMap A') ∘L M := by
    refine ContinuousLinearMap.ext fun z => ?_; simp [hPdef, hMdef]
  have hMe : M = ((1 : (Y × L') →L[ℝ] (Y × L')).prodMap A) ∘L Tt.prod P := by
    refine ContinuousLinearMap.ext fun z => ?_; simp [hPdef, hMdef, hAA'u]
  have hAi : A.IsInvertible := heA ▸ ContinuousLinearMap.isInvertible_equiv
  have hA'i : A'.IsInvertible := ContinuousLinearMap.isInvertible_equiv
  have hMi : M.IsInvertible := by rw [hMe]; exact (isInvertible_prodMap isInvertible_one hAi).comp hsg.1
  obtain ⟨hRi, hRc⟩ := hOri.isInvertible_and_isFiniteRankLimit_sub t x hx
  set S : X →L[ℝ] (Y × L') := ContinuousLinearMap.fst ℝ (Y × L') (RealCoordinateSpace 0) ∘L R t with hSdef
  have hSi : S.IsInvertible := (ContinuousLinearMap.isInvertible_equiv.comp hRi :
      ((prodRealCoordinateZeroEquiv (Y × L') : ((Y × L') × RealCoordinateSpace 0) →L[ℝ] (Y × L')) ∘L R t).IsInvertible)
  have hTS : IsFiniteRankLimit (𝒢.deformationOperator t x - S) := by
    have := isFiniteRankLimit_clm_comp hC (ContinuousLinearMap.fst ℝ (Y × L') (RealCoordinateSpace 0)) hRc
    convert this using 1; ext v <;> simp [hSdef]
  have hQ : IsFiniteRankLimit ((-(linearCombinationSections σ t x ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N))).prod (0 : (X × RealCoordinateSpace N) →L[ℝ] L')) :=
    isFiniteRankLimit_prod hC (isFiniteRankLimit_neg hC (isFiniteRankLimit_comp_clm hC _ (isFiniteRankLimit_of_finiteDimensional_domain hC _))) isFiniteRankLimit_zero
  have hMc : IsFiniteRankLimit (M - stabilization S N N) := by
    have e : M - stabilization S N N = ((𝒢.deformationOperator t x - S) ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N) +
        (-(linearCombinationSections σ t x ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N))).prod (0 : (X × RealCoordinateSpace N) →L[ℝ] L')).prod
        (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N)) := by
      rw [hMdef, hTt]; ext z <;> simp [stabilization]
    rw [e]; exact isFiniteRankLimit_prod hC (isFiniteRankLimit_add hC (isFiniteRankLimit_comp_clm hC _ hTS) hQ) (isFiniteRankLimit_of_finiteDimensional_codomain hC _)
  have k1 := ((hRs X (Y × L')).2.2 S S hSi hSi (by rw [sub_self]; exact isFiniteRankLimit_zero)).2.2.2 N A' M hA'i hMi hMc
  have e3 : trivialThickeningOrientation R N t = S.prodMap (1 : RealCoordinateSpace N →L[ℝ] RealCoordinateSpace N) := rfl
  rw [e3, e1, k1]
  set Ti := (𝒢.deformationOperator t x).prodMap (1 : RealCoordinateSpace N →L[ℝ] RealCoordinateSpace N) with hTidef
  have hTii : Ti.IsInvertible := isInvertible_prodMap hT isInvertible_one
  have hS1i : (S.prodMap (1 : RealCoordinateSpace N →L[ℝ] RealCoordinateSpace N)).IsInvertible := isInvertible_prodMap hSi isInvertible_one
  have hc1 : IsFiniteRankLimit (Ti - S.prodMap (1 : RealCoordinateSpace N →L[ℝ] RealCoordinateSpace N)) := by
    have e : Ti - S.prodMap (1 : RealCoordinateSpace N →L[ℝ] RealCoordinateSpace N) =
        ((𝒢.deformationOperator t x - S) ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N)).prod (0 : (X × RealCoordinateSpace N) →L[ℝ] RealCoordinateSpace N) := by
      ext z <;> simp [hTidef]
    rw [e]; exact isFiniteRankLimit_prod hC (isFiniteRankLimit_comp_clm hC _ hTS) isFiniteRankLimit_zero
  have hc2 : IsFiniteRankLimit (M - S.prodMap (1 : RealCoordinateSpace N →L[ℝ] RealCoordinateSpace N)) := by
    have e : M - S.prodMap (1 : RealCoordinateSpace N →L[ℝ] RealCoordinateSpace N) = ((𝒢.deformationOperator t x - S) ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N) +
        (-(linearCombinationSections σ t x ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N))).prod (0 : (X × RealCoordinateSpace N) →L[ℝ] L')).prod
        (0 : (X × RealCoordinateSpace N) →L[ℝ] RealCoordinateSpace N) := by
      rw [hMdef, hTt]; ext z <;> simp
    rw [e]
    exact isFiniteRankLimit_prod hC (isFiniteRankLimit_add hC (isFiniteRankLimit_comp_clm hC _ hTS) hQ) (isFiniteRankLimit_zero (E := X × RealCoordinateSpace N) (F := RealCoordinateSpace N))
  have k2 := ((hRs (X × RealCoordinateSpace N) ((Y × L') × RealCoordinateSpace N)).2.1 (S.prodMap 1) Ti M hS1i hTii hMi hc1 hc2).1
  have k3 := ((hRs X (Y × L')).2.2 S (𝒢.deformationOperator t x) hSi hT hTS).2.2.1 (RealCoordinateSpace N) (RealCoordinateSpace N) 1 1 isInvertible_one isInvertible_one
    (by rw [sub_self]; exact isFiniteRankLimit_zero)
  have k4 := (hRs (RealCoordinateSpace N) (RealCoordinateSpace N)).1 1 isInvertible_one
  have k5 : relativeSign S (𝒢.deformationOperator t x) = relativeSign (R t) ((𝒢.deformationOperator t x).prod 0) := by
    have := ((hRs X (Y × L')).2.2 S (𝒢.deformationOperator t x) hSi hT hTS).2.1 X ((Y × L') × RealCoordinateSpace 0)
      (.refl ℝ X) (prodRealCoordinateZeroEquiv (Y × L')).symm
    have ea : conjugate (.refl ℝ X) (prodRealCoordinateZeroEquiv (Y × L')).symm S = R t :=
      ContinuousLinearMap.ext fun w => Prod.ext (by simp [conjugate, hSdef]) ((eq_zero_of_realCoordinateSpace_zero _).trans (eq_zero_of_realCoordinateSpace_zero _).symm)
    have eb : conjugate (.refl ℝ X) (prodRealCoordinateZeroEquiv (Y × L')).symm (𝒢.deformationOperator t x) = (𝒢.deformationOperator t x).prod 0 :=
      ContinuousLinearMap.ext fun w => Prod.ext (by simp [conjugate]) ((eq_zero_of_realCoordinateSpace_zero _).trans (eq_zero_of_realCoordinateSpace_zero _).symm)
    rw [ea, eb] at this; exact this.symm
  have hMD : M = Ti + (ContinuousLinearMap.inl ℝ (Y × L') (RealCoordinateSpace N) ∘L
      (-(linearCombinationSections σ t x)).prod (0 : RealCoordinateSpace N →L[ℝ] L')) ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) := by
    rw [hMdef, hTt]; ext z <;> simp [hTidef]
  have k6 : relativeSign Ti M = 1 := by rw [hMD, hTidef]; exact relativeSign_prodMap_add_unipotent_eq_one hC _ hT _
  rw [k2, k3, k4, k6, k5, mul_assoc, hs]; ring

end TrivialThickeningValidity
end MonopoleEquations
