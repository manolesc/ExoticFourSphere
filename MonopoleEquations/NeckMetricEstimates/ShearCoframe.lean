import MonopoleEquations.NeckMetricEstimates.MidRegionComplexCoordinates
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace MidRegionPositivity

def shearCoframe (A B : ℂ →L[ℝ] ℂ) : RealFourSpace →L[ℝ] RealFourSpace := ofComplexCoords (firstComplexCoord + A ∘L secondComplexCoord) (B ∘L secondComplexCoord)

theorem secondComplexCoord_shearCoframe (A B : ℂ →L[ℝ] ℂ) (v : RealFourSpace) : secondComplexCoord (shearCoframe A B v) = B (secondComplexCoord v) := by
  simp [shearCoframe, secondComplexCoord_ofComplexCoords]

theorem firstComplexCoord_shearCoframe (A B : ℂ →L[ℝ] ℂ) (v : RealFourSpace) : firstComplexCoord (shearCoframe A B v) = firstComplexCoord v + A (secondComplexCoord v) := by
  simp [shearCoframe, firstComplexCoord_ofComplexCoords]

theorem shearCoframe_apply_of_secondComplexCoord_eq_zero (A B : ℂ →L[ℝ] ℂ) (t : RealFourSpace) (ht : secondComplexCoord t = 0) : shearCoframe A B t = t := by
  apply eq_of_complexCoords_eq
  · rw [firstComplexCoord_shearCoframe, ht, map_zero, add_zero]
  · rw [secondComplexCoord_shearCoframe, ht, map_zero]

theorem isInvertible_shearCoframe (A B : ℂ →L[ℝ] ℂ) (hB : Function.Injective B) : (shearCoframe A B).IsInvertible := by
  apply isInvertible_of_injective_fourDim
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h2 : secondComplexCoord v = 0 := by
    apply hB; rw [← secondComplexCoord_shearCoframe A B, hv, map_zero, map_zero]
  have h1 : firstComplexCoord v = 0 := by
    have := congrArg firstComplexCoord hv
    rw [firstComplexCoord_shearCoframe, h2, map_zero, add_zero, map_zero] at this
    exact this
  exact eq_of_complexCoords_eq v 0 (by rw [h1, map_zero]) (by rw [h2, map_zero])

theorem shearCoframe_inverse_apply_of_secondComplexCoord_eq_zero (A B : ℂ →L[ℝ] ℂ) (hB : Function.Injective B) (t : RealFourSpace) (ht : secondComplexCoord t = 0) :
    (shearCoframe A B).inverse t = t := by
  conv_lhs => rw [← shearCoframe_apply_of_secondComplexCoord_eq_zero A B t ht]
  exact inverse_apply_self_of_isInvertible (isInvertible_shearCoframe A B hB) t

theorem secondComplexCoord_shearCoframe_inverse_eq (A A' B : ℂ →L[ℝ] ℂ) (hB : Function.Injective B) (w : RealFourSpace) :
    secondComplexCoord ((shearCoframe A B).inverse w) = secondComplexCoord ((shearCoframe A' B).inverse w) := by
  apply hB
  rw [← secondComplexCoord_shearCoframe A B, apply_inverse_self_of_isInvertible (isInvertible_shearCoframe A B hB), ← secondComplexCoord_shearCoframe A' B, apply_inverse_self_of_isInvertible (isInvertible_shearCoframe A' B hB)]

theorem fderiv_apply_eq_zero_of_translation_invariant {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : RealFourSpace → F) (t x : RealFourSpace)
    (hf : ∀ (s : ℝ) y, f (y + s • t) = f y) : fderiv ℝ f x t = 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · have hl : HasDerivAt (fun s : ℝ => x + s • t) t 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const t).const_add x
    have h1 : HasDerivAt (fun s : ℝ => f (x + s • t)) (fderiv ℝ f x t) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have hc : (fun s : ℝ => f (x + s • t)) = fun _ => f x := funext fun s => hf s x
    rw [hc] at h1
    exact h1.unique (hasDerivAt_const _ _)
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

def IsFirstPlaneInvariant {F : Type} (f : RealFourSpace → F) : Prop := ∀ y t, secondComplexCoord t = 0 → f (y + t) = f y

theorem IsFirstPlaneInvariant.apply_add_smul {F : Type} {f : RealFourSpace → F} (h : IsFirstPlaneInvariant f) (t : RealFourSpace) (ht : secondComplexCoord t = 0) :
    ∀ (s : ℝ) y, f (y + s • t) = f y := fun s y => h y (s • t) (by rw [map_smul, ht, smul_zero])

theorem isFirstPlaneInvariant_comp_snd {F : Type} (g : ℂ → F) : IsFirstPlaneInvariant (fun y : RealFourSpace => g (realFourSpaceToComplexPair y).2) := by
  intro y t ht
  simp only [realFourSpaceToComplexPair_snd_eq, map_add, ht, add_zero]

theorem fderiv_add_eq_of_isFirstPlaneInvariant {u : RealFourSpace → ℝ} (hu : IsFirstPlaneInvariant u) (y t : RealFourSpace) (ht : secondComplexCoord t = 0) :
    fderiv ℝ u (y + t) = fderiv ℝ u y := by
  rw [← fderiv_comp_add_right]
  congr 1
  funext z; exact hu z t ht

theorem isFirstPlaneInvariant_coframeDeriv {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {u : RealFourSpace → ℝ} (hθ : IsFirstPlaneInvariant θ) (hu : IsFirstPlaneInvariant u) :
    IsFirstPlaneInvariant (coframeDeriv θ u) := by
  intro y t ht
  simp only [coframeDeriv, fderiv_add_eq_of_isFirstPlaneInvariant hu y t ht, hθ y t ht]

theorem apply_eq_of_secondComplexCoord_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : RealFourSpace →L[ℝ] F)
    (hL : ∀ t, secondComplexCoord t = 0 → L t = 0) (a b : RealFourSpace) (h : secondComplexCoord a = secondComplexCoord b) : L a = L b := by
  have := hL (a - b) (by rw [map_sub, h, sub_self])
  rw [map_sub, sub_eq_zero] at this
  exact this

def coframeGradient (θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (u : RealFourSpace → ℝ) (y : RealFourSpace) : RealFourSpace :=
  (InnerProductSpace.toDual ℝ RealFourSpace).symm (coframeDeriv θ u y)

theorem coframeSecondDeriv_eq (θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (u : RealFourSpace → ℝ) (x : RealFourSpace) :
    coframeSecondDeriv θ u x = fderiv ℝ (coframeGradient θ u) x ∘L (θ x).inverse := rfl

theorem fderiv_coframeGradient_apply_eq_zero {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {u : RealFourSpace → ℝ} (hθ : IsFirstPlaneInvariant θ) (hu : IsFirstPlaneInvariant u) (x t : RealFourSpace)
    (ht : secondComplexCoord t = 0) : fderiv ℝ (coframeGradient θ u) x t = 0 := by
  apply fderiv_apply_eq_zero_of_translation_invariant
  have h := (isFirstPlaneInvariant_coframeDeriv hθ hu).apply_add_smul t ht
  intro s y
  simp only [coframeGradient, h s y]

theorem coframeComplexSecondDeriv_apply_eq_zero {θ : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {u : RealFourSpace → ℝ} (hθ : IsFirstPlaneInvariant θ) (hu : IsFirstPlaneInvariant u) (x : RealFourSpace)
    (hx : ∀ t, secondComplexCoord t = 0 → (θ x).inverse t = t) (t : RealFourSpace) (ht : secondComplexCoord t = 0) : coframeComplexSecondDeriv θ u x t = 0 := by
  have h1 : coframeSecondDeriv θ u x t = 0 := by
    rw [coframeSecondDeriv_eq, ContinuousLinearMap.comp_apply, hx t ht, fderiv_coframeGradient_apply_eq_zero hθ hu x t ht]
  have h2 : coframeSecondDeriv θ u x (complexStructureCLM t) = 0 := by
    have hJ : secondComplexCoord (complexStructureCLM t) = 0 := secondComplexCoord_complexStructure_eq_zero t ht
    rw [coframeSecondDeriv_eq, ContinuousLinearMap.comp_apply, hx _ hJ, fderiv_coframeGradient_apply_eq_zero hθ hu x _ hJ]
  simp [coframeComplexSecondDeriv, h1, h2]

theorem coframeComplexSecondDeriv_congr {θ θ' : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {u : RealFourSpace → ℝ} (hθ : IsFirstPlaneInvariant θ) (hu : IsFirstPlaneInvariant u) (x : RealFourSpace)
    (hd : ∀ᶠ y in 𝓝 x, coframeDeriv θ u y = coframeDeriv θ' u y)
    (h2 : ∀ w, secondComplexCoord ((θ x).inverse w) = secondComplexCoord ((θ' x).inverse w)) : coframeComplexSecondDeriv θ u x = coframeComplexSecondDeriv θ' u x := by
  have hg : coframeGradient θ u =ᶠ[𝓝 x] coframeGradient θ' u := by
    filter_upwards [hd] with y hy; simp only [coframeGradient, hy]
  have hh : coframeSecondDeriv θ u x = coframeSecondDeriv θ' u x := by
    ext1 w
    rw [coframeSecondDeriv_eq, coframeSecondDeriv_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hg.fderiv_eq]
    exact apply_eq_of_secondComplexCoord_eq _ (fun t ht => fderiv_coframeGradient_apply_eq_zero hθ hu x t ht) _ _ (h2 w)
  simp only [coframeComplexSecondDeriv, hh]

theorem coframeDeriv_congr {θ θ' : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {u : RealFourSpace → ℝ} (hu : IsFirstPlaneInvariant u) (y : RealFourSpace)
    (h2 : ∀ w, secondComplexCoord ((θ y).inverse w) = secondComplexCoord ((θ' y).inverse w)) : coframeDeriv θ u y = coframeDeriv θ' u y := by
  ext1 w
  simp only [coframeDeriv, ContinuousLinearMap.comp_apply]
  exact apply_eq_of_secondComplexCoord_eq _ (fun t ht => fderiv_apply_eq_zero_of_translation_invariant u t y (hu.apply_add_smul t ht)) _ _ (h2 w)

end MidRegionPositivity
end MonopoleEquations
