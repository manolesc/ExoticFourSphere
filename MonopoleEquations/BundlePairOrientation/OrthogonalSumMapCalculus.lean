import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace OrthogonalSumMapCalculus

section
variable {W W' W₁ W₁' W'' W₁'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']
  [NormedAddCommGroup W₁''] [InnerProductSpace ℝ W₁'']

theorem orthogonalSum_ext {v w : OrthogonalSum W W₁} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) : v = w := by
  rw [WithLp.ext_iff]; exact Prod.ext h1 h2

theorem orthogonalSumMap_comp (f : W' →L[ℝ] W'') (g : W₁' →L[ℝ] W₁'') (f' : W →L[ℝ] W') (g' : W₁ →L[ℝ] W₁') :
    orthogonalSumMap f g ∘L orthogonalSumMap f' g' = orthogonalSumMap (f ∘L f') (g ∘L g') := by
  ext v <;> rfl

def orthogonalSumInl (W W₁ : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W₁]
    [InnerProductSpace ℝ W₁] : W →L[ℝ] OrthogonalSum W W₁ := orthogonalSumProd (ContinuousLinearMap.id ℝ W) 0
def orthogonalSumInr (W W₁ : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W₁]
    [InnerProductSpace ℝ W₁] : W₁ →L[ℝ] OrthogonalSum W W₁ := orthogonalSumProd 0 (ContinuousLinearMap.id ℝ W₁)

theorem orthogonalSumMap_eq_inl_comp_add_inr_comp (f : W →L[ℝ] W') (g : W₁ →L[ℝ] W₁') :
    orthogonalSumMap f g = orthogonalSumInl W' W₁' ∘L (f ∘L orthogonalSumFst W W₁) + orthogonalSumInr W' W₁' ∘L (g ∘L orthogonalSumSnd W W₁) := by
  ext v
  apply orthogonalSum_ext
  · show f v.fst = f v.fst + 0; simp
  · show g v.snd = 0 + g v.snd; simp

theorem contDiffOn_orthogonalSumMap {s : Set RealFourSpace} {f : RealFourSpace → W →L[ℝ] W'} {g : RealFourSpace → W₁ →L[ℝ] W₁'}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => orthogonalSumMap (f x) (g x)) s := by
  simp only [orthogonalSumMap_eq_inl_comp_add_inr_comp]
  exact (contDiffOn_const.clm_comp (hf.clm_comp contDiffOn_const)).add
    (contDiffOn_const.clm_comp (hg.clm_comp contDiffOn_const))

theorem isInvertible_orthogonalSumMap {f : W →L[ℝ] W'} {g : W₁ →L[ℝ] W₁'} (hf : f.IsInvertible) (hg : g.IsInvertible) :
    (orthogonalSumMap f g).IsInvertible := by
  obtain ⟨e, rfl⟩ := hf
  obtain ⟨e₁, rfl⟩ := hg
  refine ⟨ContinuousLinearEquiv.equivOfInverse (orthogonalSumMap (e : W →L[ℝ] W') (e₁ : W₁ →L[ℝ] W₁'))
    (orthogonalSumMap (e.symm : W' →L[ℝ] W) (e₁.symm : W₁' →L[ℝ] W₁)) ?_ ?_, rfl⟩
  · intro v; exact orthogonalSum_ext (e.symm_apply_apply _) (e₁.symm_apply_apply _)
  · intro v; exact orthogonalSum_ext (e.apply_symm_apply _) (e₁.apply_symm_apply _)

theorem eq_of_apply_comp_eq_of_isInvertible {A B : W →L[ℝ] W'} {s : W₁ →L[ℝ] W} (hs : s.IsInvertible)
    (h : ∀ v, A (s v) = B (s v)) : A = B := by
  ext v
  simpa [hs.self_apply_inverse] using h (s.inverse v)

theorem eq_comp_comp_inverse_of_comp_eq {s : W →L[ℝ] W₁} {L : W →L[ℝ] W} {L₁ : W₁ →L[ℝ] W₁} (hs : s.IsInvertible)
    (h : L₁ ∘L s = s ∘L L) : L₁ = s ∘L L ∘L s.inverse := by
  ext v
  have := DFunLike.congr_fun h (s.inverse v)
  simpa [hs.self_apply_inverse] using this

theorem map_neg_one_of_map_one_of_linear {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (F : (W →L[ℝ] W) → (U →L[ℝ] U)) (h1 : F 1 = 1)
    (hlin : ∀ (c : ℝ) (L L' : W →L[ℝ] W), F (L + c • L') = F L + c • F L') : F (-1) = -1 := by
  have h0 : F 0 = 0 := by simpa [h1] using hlin (-1) 1 1
  simpa [h0, h1] using hlin (-1) 0 1
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W₁ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]

theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2

theorem isBundleIsomorphism_mul {κ : TransitionCocycle 𝒜 W} {L L₁ : 𝒜.LocalFamily (W →L[ℝ] W)} (hL : κ.IsBundleIsomorphism κ L)
    (hL₁ : κ.IsBundleIsomorphism κ L₁) : κ.IsBundleIsomorphism κ (fun a x => L a x * L₁ a x) := by
  refine ⟨⟨fun a => (hL.1.isSmooth a).clm_comp (hL₁.1.isSmooth a), fun a b x hx => ?_⟩,
    fun a x hx => ?_⟩
  · show (L a x ∘L L₁ a x) ∘L κ a b x = κ a b x ∘L (L b (𝒜.transition a b x) ∘L L₁ b (𝒜.transition a b x))
    rw [ContinuousLinearMap.comp_assoc, hL₁.1.comp_transition_eq a b x hx, ← ContinuousLinearMap.comp_assoc,
      hL.1.comp_transition_eq a b x hx, ContinuousLinearMap.comp_assoc]
  · show (L a x ∘L L₁ a x).IsInvertible
    exact (hL.2 a x hx).comp (hL₁.2 a x hx)

theorem isBundleIsomorphism_orthogonalSumMap {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {L : 𝒜.LocalFamily (W →L[ℝ] W)}
    {L₁ : 𝒜.LocalFamily (W₁ →L[ℝ] W₁)} (hL : κ.IsBundleIsomorphism κ L) (hL₁ : κ₁.IsBundleIsomorphism κ₁ L₁) :
    (κ.orthogonalSum κ₁).IsBundleIsomorphism (κ.orthogonalSum κ₁) (fun a x => orthogonalSumMap (L a x) (L₁ a x)) := by
  refine ⟨⟨fun a => contDiffOn_orthogonalSumMap (hL.1.isSmooth a) (hL₁.1.isSmooth a), fun a b x hx => ?_⟩,
    fun a x hx => isInvertible_orthogonalSumMap (hL.2 a x hx) (hL₁.2 a x hx)⟩
  show orthogonalSumMap _ _ ∘L orthogonalSumMap _ _ = orthogonalSumMap _ _ ∘L orthogonalSumMap _ _
  rw [orthogonalSumMap_comp, orthogonalSumMap_comp, hL.1.comp_transition_eq a b x hx, hL₁.1.comp_transition_eq a b x hx]

theorem isBundleMorphism_conj {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {s : 𝒜.LocalFamily (W →L[ℝ] W₁)}
    {L : 𝒜.LocalFamily (W →L[ℝ] W)} {L₁ : 𝒜.LocalFamily (W₁ →L[ℝ] W₁)} (hs : κ.IsBundleMorphism κ₁ s)
    (hsi : κ₁.IsBundleMorphism κ fun a x => (s a x).inverse) (hL : κ.IsBundleMorphism κ L)
    (hinv : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (s a x).IsInvertible)
    (hc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, L₁ a x ∘L s a x = s a x ∘L L a x) : κ₁.IsBundleMorphism κ₁ L₁ where
  isSmooth a := by
    have h := (hs.isSmooth a).clm_comp ((hL.isSmooth a).clm_comp (hsi.isSmooth a))
    exact h.congr fun x hx => eq_comp_comp_inverse_of_comp_eq (hinv a x hx) (hc a x hx)
  comp_transition_eq a b x hx := by
    have hxa : x ∈ 𝒜.chartTarget a := hx.1
    have hyb := transition_mem_chartTarget hx
    apply eq_of_apply_comp_eq_of_isInvertible (hinv b _ hyb)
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

theorem isBundleIsomorphism_conj {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {s : 𝒜.LocalFamily (W →L[ℝ] W₁)}
    {L : 𝒜.LocalFamily (W →L[ℝ] W)} {L₁ : 𝒜.LocalFamily (W₁ →L[ℝ] W₁)} (hs : κ.IsBundleIsomorphism κ₁ s)
    (hsi : κ₁.IsBundleMorphism κ fun a x => (s a x).inverse) (hL : κ.IsBundleIsomorphism κ L)
    (hc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, L₁ a x ∘L s a x = s a x ∘L L a x) : κ₁.IsBundleIsomorphism κ₁ L₁ := by
  refine ⟨isBundleMorphism_conj hs.1 hsi hL.1 hs.2 hc, fun a x hx => ?_⟩
  rw [eq_comp_comp_inverse_of_comp_eq (hs.2 a x hx) (hc a x hx)]
  exact (hs.2 a x hx).comp ((hL.2 a x hx).comp (hs.2 a x hx).inverse)
end

end OrthogonalSumMapCalculus
end MonopoleEquations
