import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace FiniteIndexParametrix
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_parametrix (T : E →L[ℝ] F) (hT : IsFiniteIndex T) :
    ∃ S : F →L[ℝ] E, IsFiniteRank (S ∘L T - 1) ∧ IsFiniteRank (T ∘L S - 1) ∧ T ∘L S ∘L T = T := by
  have := hT.finiteDimensional_ker
  have := hT.finiteDimensional_cokernel
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) (T.ker)
  obtain ⟨Q, hQ⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient hT.isClosed_range
  set X : Submodule ℝ E := LinearMap.ker (P : E →ₗ[ℝ] T.ker) with hXdef
  have hXc : IsClosed (X : Set E) := P.isClosed_ker
  haveI : CompleteSpace X := hXc.completeSpace_coe
  haveI : CompleteSpace (T.range) := hT.isClosed_range.completeSpace_coe
  have hPP : ∀ x : E, P ((P x : E)) = P x := fun x => hP (P x)
  have hTP : ∀ x : E, T ((P x : E)) = 0 := fun x => (P x).2
  have hmemX : ∀ x : E, x - (P x : E) ∈ X := by
    intro x
    show P (x - (P x : E)) = 0
    rw [map_sub, hPP, sub_self]
  let A : X →L[ℝ] T.range :=
    (T.comp X.subtypeL).codRestrict (T.range) (fun x => ⟨x, rfl⟩)
  have hA : ∀ x : X, (A x : F) = T x := fun x => rfl
  have hinj : LinearMap.ker (A : X →ₗ[ℝ] T.range) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h0 : T x = 0 := by
      have := congrArg Subtype.val hx
      simpa [hA] using this
    have hxX : P (x : E) = 0 := x.2
    have : P (x : E) = ⟨x, h0⟩ := hP ⟨x, h0⟩
    ext
    have := congrArg Subtype.val (this.symm.trans hxX)
    simpa using this
  have hsurj : LinearMap.range (A : X →ₗ[ℝ] T.range) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, x, rfl⟩
    refine ⟨⟨x - (P x : E), hmemX x⟩, ?_⟩
    ext
    simp [hA, hTP]
  let e := ContinuousLinearEquiv.ofBijective A hinj hsurj
  have he : ∀ x : E, (e.symm (Q (T x)) : E) = x - (P x : E) := by
    intro x
    have hQT : Q (T x) = ⟨T x, LinearMap.mem_range_self (T : E →ₗ[ℝ] F) x⟩ := hQ ⟨T x, _⟩
    have h2 : e.symm (Q (T x)) = ⟨x - (P x : E), hmemX x⟩ := by
      rw [ContinuousLinearEquiv.symm_apply_eq, hQT]
      ext
      show T x = T (x - (P x : E))
      simp [hTP]
    rw [h2]
  refine ⟨X.subtypeL ∘L (e.symm : T.range →L[ℝ] X) ∘L Q, ?_, ?_, ?_⟩
  · have hle : (X.subtypeL ∘L (e.symm : T.range →L[ℝ] X) ∘L Q ∘L T - 1).range ≤ T.ker := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      show T ((e.symm (Q (T x)) : X) - x) = 0
      rw [he]; simp [hTP]
    exact Submodule.finiteDimensional_of_le hle
  · have hQQ : ∀ y : F, Q ((Q y : F)) = Q y := fun y => hQ (Q y)
    have hTS : ∀ y : F, T ((e.symm (Q y) : X) : E) = Q y := by
      intro y
      exact congrArg Subtype.val (e.apply_symm_apply (Q y))
    have hle : (T ∘L (X.subtypeL ∘L (e.symm : T.range →L[ℝ] X) ∘L Q) - 1).range ≤
        LinearMap.ker (Q : F →ₗ[ℝ] T.range) := by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      show Q (T ((e.symm (Q y) : X) : E) - y) = 0
      rw [map_sub, hTS, hQQ, sub_self]
    have hfd : FiniteDimensional ℝ (LinearMap.ker (Q : F →ₗ[ℝ] T.range)) := by
      have hinj : Function.Injective
          (T.range.mkQ ∘ₗ (LinearMap.ker (Q : F →ₗ[ℝ] T.range)).subtype) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro w hw
        have hw' : (w : F) ∈ T.range := by
          simpa [Submodule.Quotient.mk_eq_zero] using hw
        have h1 : Q w = ⟨w, hw'⟩ := hQ ⟨w, hw'⟩
        have h2 : Q w = 0 := w.2
        ext
        have := congrArg Subtype.val (h1.symm.trans h2)
        simpa using this
      exact Module.Finite.of_injective _ hinj
    exact Submodule.finiteDimensional_of_le hle
  · ext x
    show T ((e.symm (Q (T x)) : X) : E) = T x
    rw [he]; simp [hTP]

theorem finiteDimensional_quotient_range_of_isCompactOperator (T : E →L[ℝ] F) (S' : F →L[ℝ] E) (hc : IsClosed (T.range : Set F))
    (hS' : IsCompactOperator (T ∘L S' - 1 : F →L[ℝ] F)) :
    FiniteDimensional ℝ (F ⧸ T.range) := by
  have : IsClosed (T.range : Set F) := hc
  set q : F →L[ℝ] F ⧸ T.range := T.range.mkQL with hq
  have hqK : ∀ y, q y = -q ((T ∘L S' - 1) y) := by
    intro y
    have hm : T (S' y) ∈ T.range := LinearMap.mem_range_self (T : E →ₗ[ℝ] F) _
    have h0 : q (T (S' y)) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hm
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply, map_sub, neg_sub, h0, zero_sub, neg_neg]
  have hqc : IsCompactOperator (q : F → F ⧸ T.range) := by
    have h := (hS'.continuous_comp q.continuous).neg
    have hfun : (q : F → F ⧸ T.range) =
        -((q : F → F ⧸ T.range) ∘ (T ∘L S' - 1 : F →L[ℝ] F)) := funext hqK
    rw [hfun]; exact h
  have hid : IsCompactOperator (id : F ⧸ T.range → F ⧸ T.range) := by
    obtain ⟨K, hK, hKn⟩ := hqc
    refine ⟨K, hK, ?_⟩
    have h1 := (Submodule.isOpenMap_mkQ T.range).image_mem_nhds hKn
    rw [map_zero] at h1
    exact Filter.mem_of_superset h1 (Set.image_preimage_subset _ _)
  have := LocallyCompactSpace.of_isCompactOperator_id hid
  exact FiniteDimensional.of_locallyCompactSpace ℝ

theorem isFiniteIndex_of_isCompactOperator_parametrix [Fact KerFiniteRangeClosedOfEstimate] (T : E →L[ℝ] F) (S S' : F →L[ℝ] E)
    (hS : IsCompactOperator (S ∘L T - 1 : E →L[ℝ] E))
    (hS' : IsCompactOperator (T ∘L S' - 1 : F →L[ℝ] F)) : IsFiniteIndex T := by
  obtain ⟨hk, hc⟩ := (Fact.out : KerFiniteRangeClosedOfEstimate) E F E T (S ∘L T - 1) (‖S‖ + 1) hS (by
    intro x
    have h1 : x = S (T x) - (S ∘L T - 1) x := by simp
    calc ‖x‖ = ‖S (T x) - (S ∘L T - 1) x‖ := congrArg _ h1
      _ ≤ ‖S (T x)‖ + ‖(S ∘L T - 1) x‖ := norm_sub_le _ _
      _ ≤ ‖S‖ * ‖T x‖ + ‖(S ∘L T - 1) x‖ := by gcongr; exact S.le_opNorm _
      _ ≤ (‖S‖ + 1) * (‖T x‖ + ‖(S ∘L T - 1) x‖) := by
        nlinarith [norm_nonneg S, norm_nonneg (T x), norm_nonneg ((S ∘L T - 1) x)])
  exact ⟨hk, hc, finiteDimensional_quotient_range_of_isCompactOperator T S' hc hS'⟩

end FiniteIndexParametrix

theorem finiteIndexParametrixCriterion_holds [Fact KerFiniteRangeClosedOfEstimate] : FiniteIndexParametrixCriterion := by
  intro E _ _ _ F _ _ _ T
  exact ⟨FiniteIndexParametrix.exists_parametrix T, fun S S' hS hS' => FiniteIndexParametrix.isFiniteIndex_of_isCompactOperator_parametrix T S S' hS hS'⟩

instance instFactFiniteIndexParametrixCriterion [Fact KerFiniteRangeClosedOfEstimate] : Fact FiniteIndexParametrixCriterion := ⟨finiteIndexParametrixCriterion_holds⟩

end MonopoleEquations
