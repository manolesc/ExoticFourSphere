import MonopoleEquations.BundlePairOrientation.OrientationSignProperties

open scoped Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace TripleOrthogonalSumSections

section
variable {W W₁ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
theorem orthogonalSum_ext {v w : OrthogonalSum W W₁} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) : v = w := by
  rw [WithLp.ext_iff]; exact Prod.ext h1 h2
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W₁ W₂ W₃ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
  [NormedAddCommGroup W₃] [InnerProductSpace ℝ W₃]

theorem fst_mem_smoothSections {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {u : 𝒜.LocalFamily (OrthogonalSum W W₁)} (hu : u ∈ (κ.orthogonalSum κ₁).smoothSections) :
    (fun a x => (u a x).fst) ∈ κ.smoothSections := by
  obtain ⟨⟨hs, hsec⟩, hj⟩ := hu
  refine ⟨⟨fun a => (orthogonalSumFst W W₁).contDiff.comp_contDiffOn (hs a), fun a b x hx => ?_⟩, fun a x hx => ?_⟩
  · show (u a x).fst = _; rw [hsec a b x hx]; rfl
  · show (u a x).fst = 0; rw [hj a x hx]; rfl

theorem snd_mem_smoothSections {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {u : 𝒜.LocalFamily (OrthogonalSum W W₁)} (hu : u ∈ (κ.orthogonalSum κ₁).smoothSections) :
    (fun a x => (u a x).snd) ∈ κ₁.smoothSections := by
  obtain ⟨⟨hs, hsec⟩, hj⟩ := hu
  refine ⟨⟨fun a => (orthogonalSumSnd W W₁).contDiff.comp_contDiffOn (hs a), fun a b x hx => ?_⟩, fun a x hx => ?_⟩
  · show (u a x).snd = _; rw [hsec a b x hx]; rfl
  · show (u a x).snd = 0; rw [hj a x hx]; rfl

theorem toLp_mem_smoothSections_orthogonalSum {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {u : 𝒜.LocalFamily W} {v : 𝒜.LocalFamily W₁} (hu : u ∈ κ.smoothSections)
    (hv : v ∈ κ₁.smoothSections) : (fun a x => WithLp.toLp 2 (u a x, v a x)) ∈ (κ.orthogonalSum κ₁).smoothSections := by
  obtain ⟨⟨hs, hsec⟩, hj⟩ := hu
  obtain ⟨⟨hs₁, hsec₁⟩, hj₁⟩ := hv
  refine ⟨⟨fun a => (WithLp.prodContinuousLinearEquiv 2 ℝ W W₁).symm.contDiff.comp_contDiffOn
    ((hs a).prodMk (hs₁ a)), fun a b x hx => ?_⟩, fun a x hx => ?_⟩
  · exact orthogonalSum_ext (hsec a b x hx) (hsec₁ a b x hx)
  · exact orthogonalSum_ext (hj a x hx) (hj₁ a x hx)

theorem zero_mem_smoothSections (κ : TransitionCocycle 𝒜 W) : (fun (_ : Fin 𝒜.numCharts) (_ : RealFourSpace) => (0 : W)) ∈ κ.smoothSections := κ.smoothSections.zero_mem

variable (κ₁ : TransitionCocycle 𝒜 W₁) (κ₂ : TransitionCocycle 𝒜 W₂) (κ₃ : TransitionCocycle 𝒜 W₃)

def projRest : OrthogonalSum (OrthogonalSum W₁ W₂) W₃ →L[ℝ] OrthogonalSum W₂ W₃ := orthogonalSumProd (orthogonalSumSnd W₁ W₂ ∘L orthogonalSumFst _ W₃) (orthogonalSumSnd _ W₃)
def projFirst : OrthogonalSum (OrthogonalSum W₁ W₂) W₃ →L[ℝ] W₁ := orthogonalSumFst W₁ W₂ ∘L orthogonalSumFst _ W₃
def inclRest : OrthogonalSum W₂ W₃ →L[ℝ] OrthogonalSum (OrthogonalSum W₁ W₂) W₃ := orthogonalSumProd (orthogonalSumProd 0 (orthogonalSumFst W₂ W₃)) (orthogonalSumSnd W₂ W₃)
def inclFirst : W₁ →L[ℝ] OrthogonalSum (OrthogonalSum W₁ W₂) W₃ := orthogonalSumProd (orthogonalSumProd (ContinuousLinearMap.id ℝ W₁) 0) 0

theorem projRest_apply (w : OrthogonalSum (OrthogonalSum W₁ W₂) W₃) : projRest w = WithLp.toLp 2 (w.fst.snd, w.snd) := rfl
theorem projFirst_apply (w : OrthogonalSum (OrthogonalSum W₁ W₂) W₃) : projFirst w = w.fst.fst := rfl
theorem inclRest_apply (v : OrthogonalSum W₂ W₃) :
    (inclRest v : OrthogonalSum (OrthogonalSum W₁ W₂) W₃) = WithLp.toLp 2 (WithLp.toLp 2 (0, v.fst), v.snd) := rfl
theorem inclFirst_apply (ξ : W₁) :
    (inclFirst ξ : OrthogonalSum (OrthogonalSum W₁ W₂) W₃) = WithLp.toLp 2 (WithLp.toLp 2 (ξ, 0), 0) := rfl

def sectionsProjRest : ((κ₁.orthogonalSum κ₂).orthogonalSum κ₃).smoothSections →ₗ[ℝ] (κ₂.orthogonalSum κ₃).smoothSections where
  toFun u := ⟨fun a x => WithLp.toLp 2 ((u.1 a x).fst.snd, (u.1 a x).snd),
    toLp_mem_smoothSections_orthogonalSum (snd_mem_smoothSections (fst_mem_smoothSections u.2)) (snd_mem_smoothSections u.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def sectionsProjFirst : ((κ₁.orthogonalSum κ₂).orthogonalSum κ₃).smoothSections →ₗ[ℝ] κ₁.smoothSections where
  toFun u := ⟨fun a x => (u.1 a x).fst.fst, fst_mem_smoothSections (fst_mem_smoothSections u.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def sectionsInclRest : (κ₂.orthogonalSum κ₃).smoothSections →ₗ[ℝ] ((κ₁.orthogonalSum κ₂).orthogonalSum κ₃).smoothSections where
  toFun v := ⟨fun a x => WithLp.toLp 2 (WithLp.toLp 2 (0, (v.1 a x).fst), (v.1 a x).snd),
    toLp_mem_smoothSections_orthogonalSum (toLp_mem_smoothSections_orthogonalSum (zero_mem_smoothSections κ₁) (fst_mem_smoothSections v.2)) (snd_mem_smoothSections v.2)⟩
  map_add' u v := by
    apply Subtype.ext; funext a x
    exact orthogonalSum_ext (orthogonalSum_ext (by simp) rfl) rfl
  map_smul' c u := by
    apply Subtype.ext; funext a x
    exact orthogonalSum_ext (orthogonalSum_ext (by simp) rfl) rfl
def sectionsInclFirst : κ₁.smoothSections →ₗ[ℝ] ((κ₁.orthogonalSum κ₂).orthogonalSum κ₃).smoothSections where
  toFun ξ := ⟨fun a x => WithLp.toLp 2 (WithLp.toLp 2 (ξ.1 a x, 0), 0),
    toLp_mem_smoothSections_orthogonalSum (toLp_mem_smoothSections_orthogonalSum ξ.2 (zero_mem_smoothSections κ₂)) (zero_mem_smoothSections κ₃)⟩
  map_add' u v := by
    apply Subtype.ext; funext a x
    exact orthogonalSum_ext (orthogonalSum_ext rfl (by simp)) (by simp)
  map_smul' c u := by
    apply Subtype.ext; funext a x
    exact orthogonalSum_ext (orthogonalSum_ext rfl (by simp)) (by simp)

theorem sectionsProjRest_sectionsInclRest (v : (κ₂.orthogonalSum κ₃).smoothSections) : sectionsProjRest κ₁ κ₂ κ₃ (sectionsInclRest κ₁ κ₂ κ₃ v) = v := rfl
theorem sectionsProjFirst_sectionsInclFirst (ξ : κ₁.smoothSections) : sectionsProjFirst κ₁ κ₂ κ₃ (sectionsInclFirst κ₁ κ₂ κ₃ ξ) = ξ := rfl
theorem sectionsProjRest_sectionsInclFirst (ξ : κ₁.smoothSections) : sectionsProjRest κ₁ κ₂ κ₃ (sectionsInclFirst κ₁ κ₂ κ₃ ξ) = 0 := rfl
theorem sectionsProjFirst_sectionsInclRest (v : (κ₂.orthogonalSum κ₃).smoothSections) : sectionsProjFirst κ₁ κ₂ κ₃ (sectionsInclRest κ₁ κ₂ κ₃ v) = 0 := rfl

end
end TripleOrthogonalSumSections
end MonopoleEquations
