import MonopoleEquations.WeightedAnalysis.InnerProductScaleProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.IndexContinuousExtension
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace NormScaleBlockDiagonal
open InnerProductScale

section
variable {E F E' F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']

theorem isFiniteIndex_of_prodMap (T : E →L[ℝ] F) (T' : E' →L[ℝ] F') (h : IsFiniteIndex (T.prodMap T')) : IsFiniteIndex T := by
  obtain ⟨hk, hc, hq⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · let φ : LinearMap.ker (T : E →ₗ[ℝ] F) →ₗ[ℝ]
        LinearMap.ker ((T.prodMap T' : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F') :=
      LinearMap.codRestrict _ (LinearMap.inl ℝ E E' ∘ₗ (LinearMap.ker (T : E →ₗ[ℝ] F)).subtype)
        (fun x => by simp)
    refine FiniteDimensional.of_injective φ (fun x y hxy => Subtype.ext ?_)
    have := congrArg Prod.fst (congrArg Subtype.val hxy)
    exact this
  · have e : (T.range : Set F) = (ContinuousLinearMap.inl ℝ F F') ⁻¹'
        ((T.prodMap T').range : Set (F × F')) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(x, 0), by simp⟩
      · rintro ⟨⟨x, x'⟩, hx⟩
        exact ⟨x, congrArg Prod.fst hx⟩
    rw [e]
    exact hc.preimage (ContinuousLinearMap.continuous _)
  · let ψ : (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) →ₗ[ℝ]
        ((F × F') ⧸ LinearMap.range ((T.prodMap T' : E × E' →L[ℝ] F × F') : E × E' →ₗ[ℝ] F × F')) :=
      Submodule.mapQ _ _ (LinearMap.inl ℝ F F') (by
        rintro y ⟨x, rfl⟩
        exact ⟨(x, 0), by simp⟩)
    refine FiniteDimensional.of_injective ψ ?_
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have h0 : ψ (Submodule.Quotient.mk y) = 0 := hq
    simp only [ψ, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨⟨x, x'⟩, hx⟩ := h0
    exact (Submodule.mem_bot ℝ).2 ((Submodule.Quotient.mk_eq_zero _).2 ⟨x, congrArg Prod.fst hx⟩)

theorem isFiniteIndex_iff_of_comp_eq_comp [Fact IndexCalculus] (T : E →L[ℝ] F) (U : E' →L[ℝ] F') (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F')
    (h : (b : F →L[ℝ] F') ∘L T = U ∘L (a : E →L[ℝ] E')) :
    (IsFiniteIndex T ↔ IsFiniteIndex U) ∧ (IsFiniteIndex U → index T = index U) := by
  have hI : IndexCalculus := Fact.out
  obtain ⟨fa, ia⟩ := (hI E E' (a : E →L[ℝ] E')).1 ⟨a, rfl⟩
  obtain ⟨fas, ias⟩ := (hI E' E (a.symm : E' →L[ℝ] E)).1 ⟨a.symm, rfl⟩
  obtain ⟨fb, ib⟩ := (hI F F' (b : F →L[ℝ] F')).1 ⟨b, rfl⟩
  obtain ⟨fbs, ibs⟩ := (hI F' F (b.symm : F' →L[ℝ] F)).1 ⟨b.symm, rfl⟩
  have hT : T = (b.symm : F' →L[ℝ] F) ∘L (U ∘L (a : E →L[ℝ] E')) := by
    rw [← h]; ext x; simp
  have hU : U = (b : F →L[ℝ] F') ∘L (T ∘L (a.symm : E' →L[ℝ] E)) := by
    rw [← ContinuousLinearMap.comp_assoc, h]; ext x; simp
  have fwdU : IsFiniteIndex U → IsFiniteIndex T ∧ index T = index U := by
    intro fU
    obtain ⟨f1, i1⟩ := (hI E E' (a : E →L[ℝ] E')).2.2.2.2.1 F' U fa fU
    obtain ⟨f2, i2⟩ := (hI E F' (U ∘L (a : E →L[ℝ] E'))).2.2.2.2.1 F _ f1 fbs
    rw [hT]
    exact ⟨f2, by rw [i2, i1, ia, ibs]; ring⟩
  refine ⟨⟨fun fT => ?_, fun fU => (fwdU fU).1⟩, fun fU => (fwdU fU).2⟩
  obtain ⟨f1, -⟩ := (hI E' E (a.symm : E' →L[ℝ] E)).2.2.2.2.1 F T fas fT
  obtain ⟨f2, -⟩ := (hI E' F (T ∘L (a.symm : E' →L[ℝ] E))).2.2.2.2.1 F' _ f1 fb
  rw [hU]
  exact f2
end

section
variable {S S' S'' S''' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S''] [AddCommGroup S'''] [Module ℝ S''']
variable [Fact ContinuousExtensionProperties]

theorem isBoundedLinear_comp {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {j k l : ℕ} {P : S →ₗ[ℝ] S'}
    {R : S' →ₗ[ℝ] S''} (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) : σ.IsBoundedLinear σ'' j l (R ∘ₗ P) :=
  (NormScaleExtension.continuousExtension_comp σ σ' σ'' hP hR).1

theorem continuousExtension_comp_eq_of_comp_eq {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''} {σ''' : InnerProductScale S'''} {j k l m : ℕ}
    {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} {P' : S →ₗ[ℝ] S'''} {R' : S''' →ₗ[ℝ] S''}
    (hP : σ.IsBoundedLinear σ' j k P) (hR : σ'.IsBoundedLinear σ'' k l R) (hP' : σ.IsBoundedLinear σ''' j m P')
    (hR' : σ'''.IsBoundedLinear σ'' m l R') (h : R ∘ₗ P = R' ∘ₗ P') (x : σ.CompletedLevel j) :
    σ'.continuousExtension σ'' k l R (σ.continuousExtension σ' j k P x) = σ'''.continuousExtension σ'' m l R' (σ.continuousExtension σ''' j m P' x) := by
  rw [← ContinuousLinearMap.comp_apply, ← (NormScaleExtension.continuousExtension_comp σ σ' σ'' hP hR).2, h,
    (NormScaleExtension.continuousExtension_comp σ σ''' σ'' hP' hR').2, ContinuousLinearMap.comp_apply]

theorem inclusion_continuousExtension {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'} (h1 : σ.IsBoundedLinear σ' j j P)
    (h2 : σ.IsBoundedLinear σ' k k P) (h : k ≤ j) (x : σ.CompletedLevel j) :
    σ'.inclusion j k (σ.continuousExtension σ' j j P x) = σ.continuousExtension σ' k k P (σ.inclusion j k x) := by
  have e1 := NormScaleExtension.continuousExtension_eq_inclusion_comp σ σ' h1 h
  have e2 := NormScaleExtension.continuousExtension_eq_comp_inclusion σ σ' h2 h
  exact congrArg (fun T => T x) (e1.symm.trans e2)

theorem continuousExtension_id_apply (σ : InnerProductScale S) (k : ℕ) (x : σ.CompletedLevel k) : σ.continuousExtension σ k k LinearMap.id x = x := by
  have := NormScaleExtension.inclusion_self σ k
  simp only [InnerProductScale.inclusion] at this
  rw [this]; rfl

theorem orthogonalSplitting_swap {σ : InnerProductScale S} {σ₁ : InnerProductScale S'} {σ₂ : InnerProductScale S''} {p₁ : S →ₗ[ℝ] S'}
    {p₂ : S →ₗ[ℝ] S''} {i₁ : S' →ₗ[ℝ] S} {i₂ : S'' →ₗ[ℝ] S} (h : OrthogonalSplitting σ σ₁ σ₂ p₁ p₂ i₁ i₂) :
    OrthogonalSplitting σ σ₂ σ₁ p₂ p₁ i₂ i₁ :=
  ⟨h.isOrderZeroWithAdjoint_right, h.isOrderZeroWithAdjoint_left, fun u => by rw [add_comm]; exact h.incl_proj_add_incl_proj u, h.proj_right_incl_right, h.proj_left_incl_left, h.proj_right_incl_left, h.proj_left_incl_right⟩
end

end NormScaleBlockDiagonal
end MonopoleEquations
