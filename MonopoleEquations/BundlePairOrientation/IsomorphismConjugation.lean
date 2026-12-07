import MonopoleEquations.BundlePairOrientation.BundlePairWithSymbol
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace SymbolIsomorphismInvariance
open InnerProductScale

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' W₁ W₁' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁']

theorem smoothSections_ext {κ : TransitionCocycle 𝒜 W} {u v : κ.smoothSections} (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.1 a x = v.1 a x) :
    u = v := by
  apply Subtype.ext; funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h a x hx
  · rw [u.2.2 a x hx, v.2.2 a x hx]

theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2

theorem eq_of_comp_isInvertible {A B : W →L[ℝ] W'} {s : W₁ →L[ℝ] W} (hs : s.IsInvertible)
    (h : ∀ v, A (s v) = B (s v)) : A = B := by
  ext v
  simpa [hs.self_apply_inverse] using h (s.inverse v)

theorem eq_comp_inverse_of_comp_eq {s : W →L[ℝ] W₁} {L : W →L[ℝ] W} {L₁ : W₁ →L[ℝ] W₁} (hs : s.IsInvertible)
    (h : L₁ ∘L s = s ∘L L) : L₁ = s ∘L L ∘L s.inverse := by
  ext v
  have := DFunLike.congr_fun h (s.inverse v)
  simpa [hs.self_apply_inverse] using this

theorem isBundleMorphism_conj {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {s : 𝒜.LocalFamily (W →L[ℝ] W₁)}
    {L : 𝒜.LocalFamily (W →L[ℝ] W)} {L₁ : 𝒜.LocalFamily (W₁ →L[ℝ] W₁)} (hs : κ.IsBundleMorphism κ₁ s)
    (hsi : κ₁.IsBundleMorphism κ fun a x => (s a x).inverse) (hL : κ.IsBundleMorphism κ L)
    (hinv : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (s a x).IsInvertible)
    (hc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, L₁ a x ∘L s a x = s a x ∘L L a x) : κ₁.IsBundleMorphism κ₁ L₁ where
  isSmooth a := by
    have h := (hs.isSmooth a).clm_comp ((hL.isSmooth a).clm_comp (hsi.isSmooth a))
    exact h.congr fun x hx => eq_comp_inverse_of_comp_eq (hinv a x hx) (hc a x hx)
  comp_transition_eq a b x hx := by
    have hxa : x ∈ 𝒜.chartTarget a := hx.1
    have hyb := transition_mem_chartTarget hx
    apply eq_of_comp_isInvertible (hinv b _ hyb)
    intro v
    have h_s : ∀ w, s a x (κ a b x w) = κ₁ a b x (s b (𝒜.transition a b x) w) :=
      fun w => DFunLike.congr_fun (hs.comp_transition_eq a b x hx) w
    have h_L : ∀ w, L a x (κ a b x w) = κ a b x (L b (𝒜.transition a b x) w) :=
      fun w => DFunLike.congr_fun (hL.comp_transition_eq a b x hx) w
    have h_1a : ∀ w, L₁ a x (s a x w) = s a x (L a x w) :=
      fun w => DFunLike.congr_fun (hc a x hxa) w
    have h_1b : ∀ w, L₁ b (𝒜.transition a b x) (s b (𝒜.transition a b x) w) = s b (𝒜.transition a b x) (L b (𝒜.transition a b x) w) :=
      fun w => DFunLike.congr_fun (hc b _ hyb) w
    show L₁ a x (κ₁ a b x (s b (𝒜.transition a b x) v)) = κ₁ a b x (L₁ b (𝒜.transition a b x) (s b (𝒜.transition a b x) v))
    rw [← h_s v, h_1a, h_L, h_s, ← h_1b]

theorem isIso_inverse {C : BundlePairWithSymbol 𝒜 W W'} {C₁ : BundlePairWithSymbol 𝒜 W₁ W₁'} {s : 𝒜.LocalFamily (W →L[ℝ] W₁)}
    {r : 𝒜.LocalFamily (W' →L[ℝ] W₁')} (hI : C.IsIso C₁ s r)
    (hm : C₁.sourceCocycle.IsBundleMorphism C.sourceCocycle fun a x => (s a x).inverse)
    (hm' : C₁.targetCocycle.IsBundleMorphism C.targetCocycle fun a x => (r a x).inverse) :
    C₁.IsIso C (fun a x => (s a x).inverse) (fun a x => (r a x).inverse) where
  isBundleMap_source := hm
  isBundleMap_target := hm'
  isInvertible_apply a x hx := ⟨(hI.isInvertible_apply a x hx).1.inverse, (hI.isInvertible_apply a x hx).2.inverse⟩
  comp_symbol_eq_symbol_comp a x hx i := by
    obtain ⟨hs, hr⟩ := hI.isInvertible_apply a x hx
    apply eq_of_comp_isInvertible hs
    intro v
    have h1 : r a x (C.symbol i v) = C₁.symbol i (s a x v) := DFunLike.congr_fun (hI.comp_symbol_eq_symbol_comp a x hx i) v
    show (r a x).inverse (C₁.symbol i (s a x v)) = C.symbol i ((s a x).inverse (s a x v))
    rw [← h1, hr.inverse_apply_self, hs.inverse_apply_self]

theorem isIso_conj {C : BundlePairWithSymbol 𝒜 W W'} {C₁ : BundlePairWithSymbol 𝒜 W₁ W₁'} {s : 𝒜.LocalFamily (W →L[ℝ] W₁)}
    {r : 𝒜.LocalFamily (W' →L[ℝ] W₁')} (hI : C.IsIso C₁ s r)
    (hm : C₁.sourceCocycle.IsBundleMorphism C.sourceCocycle fun a x => (s a x).inverse)
    (hm' : C₁.targetCocycle.IsBundleMorphism C.targetCocycle fun a x => (r a x).inverse)
    {L : 𝒜.LocalFamily (W →L[ℝ] W)} {L' : 𝒜.LocalFamily (W' →L[ℝ] W')} {L₁ : 𝒜.LocalFamily (W₁ →L[ℝ] W₁)}
    {L₁' : 𝒜.LocalFamily (W₁' →L[ℝ] W₁')} (hL : C.IsIso C L L')
    (hc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, L₁ a x ∘L s a x = s a x ∘L L a x ∧
      L₁' a x ∘L r a x = r a x ∘L L' a x) : C₁.IsIso C₁ L₁ L₁' where
  isBundleMap_source := isBundleMorphism_conj hI.isBundleMap_source hm hL.isBundleMap_source (fun a x hx => (hI.isInvertible_apply a x hx).1) fun a x hx => (hc a x hx).1
  isBundleMap_target := isBundleMorphism_conj hI.isBundleMap_target hm' hL.isBundleMap_target (fun a x hx => (hI.isInvertible_apply a x hx).2) fun a x hx => (hc a x hx).2
  isInvertible_apply a x hx := by
    obtain ⟨hs, hr⟩ := hI.isInvertible_apply a x hx
    obtain ⟨hl, hl'⟩ := hL.isInvertible_apply a x hx
    rw [eq_comp_inverse_of_comp_eq hs (hc a x hx).1, eq_comp_inverse_of_comp_eq hr (hc a x hx).2]
    exact ⟨hs.comp (hl.comp hs.inverse), hr.comp (hl'.comp hr.inverse)⟩
  comp_symbol_eq_symbol_comp a x hx i := by
    obtain ⟨hs, hr⟩ := hI.isInvertible_apply a x hx
    apply eq_of_comp_isInvertible hs
    intro v
    have h1 : ∀ w, r a x (C.symbol i w) = C₁.symbol i (s a x w) := fun w => DFunLike.congr_fun (hI.comp_symbol_eq_symbol_comp a x hx i) w
    have hLs : ∀ w, L' a x (C.symbol i w) = C.symbol i (L a x w) := fun w => DFunLike.congr_fun (hL.comp_symbol_eq_symbol_comp a x hx i) w
    have h_1 : ∀ w, L₁ a x (s a x w) = s a x (L a x w) := fun w => DFunLike.congr_fun (hc a x hx).1 w
    have h_1' : ∀ w, L₁' a x (r a x w) = r a x (L' a x w) := fun w => DFunLike.congr_fun (hc a x hx).2 w
    show L₁' a x (C₁.symbol i (s a x v)) = C₁.symbol i (L₁ a x (s a x v))
    rw [← h1, h_1', hLs, h1, ← h_1]

theorem isPointwiseMultiplication_conj {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {s : 𝒜.LocalFamily (W →L[ℝ] W₁)}
    {L : 𝒜.LocalFamily (W →L[ℝ] W)} {L₁ : 𝒜.LocalFamily (W₁ →L[ℝ] W₁)}
    (S : κ.smoothSections ≃ₗ[ℝ] κ₁.smoothSections) (A : κ.smoothSections ≃ₗ[ℝ] κ.smoothSections) (hS : IsPointwiseMultiplication S.toLinearMap s)
    (hSs : IsPointwiseMultiplication S.symm.toLinearMap fun a x => (s a x).inverse) (hA : IsPointwiseMultiplication A.toLinearMap L)
    (hinv : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (s a x).IsInvertible)
    (hc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, L₁ a x ∘L s a x = s a x ∘L L a x) :
    IsPointwiseMultiplication (S.symm.trans (A.trans S)).toLinearMap L₁ := by
  intro u a x hx
  have e1 : ∀ v, (S v).1 a x = s a x (v.1 a x) := fun v => hS v a x hx
  have e2 : ∀ v, (A v).1 a x = L a x (v.1 a x) := fun v => hA v a x hx
  have e3 : ∀ v, (S.symm v).1 a x = (s a x).inverse (v.1 a x) := fun v => hSs v a x hx
  show (S (A (S.symm u))).1 a x = _
  rw [e1, e2, e3]
  have := DFunLike.congr_fun (hc a x hx) ((s a x).inverse (u.1 a x))
  simp only [ContinuousLinearMap.comp_apply, (hinv a x hx).self_apply_inverse] at this
  exact this.symm

end SymbolIsomorphismInvariance
end MonopoleEquations
