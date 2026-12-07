import MonopoleEquations.NeckMetricEstimates.UniformBoundsInverseSqrt
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace UniformDerivBoundsComposition

variable {ι E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
  [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem hasUniformDerivBounds_succ_iff [hU : Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) (S : ι → Set E) (w : ι → ℝ) (g : ι → E → A) :
    HasUniformDerivBounds (k + 1) S w g ↔ HasUniformDerivBounds 0 S w g ∧ HasUniformDerivBounds k S w fun i => fderiv ℝ (g i) := by
  have h : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at h
  exact (h (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.2.2.2.2.2.2 g

theorem hasUniformDerivBounds_of_le_order [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k k' : ℕ} {S : ι → Set E} {w : ι → ℝ} {g : ι → E → A}
    (hg : HasUniformDerivBounds k S w g) (hk : k' ≤ k) : HasUniformDerivBounds k' S w g := by
  have h : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at h
  exact (h (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.1 g k' S hg hk
    (fun _ => subset_rfl) ⟨1, zero_le_one, fun i _ => by simp⟩

theorem hasUniformDerivBounds_congr_of_eventuallyEq [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A}
    (hg : HasUniformDerivBounds k S w g) (he : ∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) : HasUniformDerivBounds k S w g' := by
  have h : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at h
  exact (h (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.1 g g' hg he

theorem hasUniformDerivBounds_add [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {k : ℕ} {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A}
    (hg : HasUniformDerivBounds k S w g) (hg' : HasUniformDerivBounds k S w g') : HasUniformDerivBounds k S w (fun i x => g i x + g' i x) := by
  have h : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at h
  exact ((h (ι := ι) (E := E) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.1 g g' hg hg').1

theorem hasUniformDerivBounds_bilinear_apply [hU : Fact UniformDerivBoundsClosedUnderAlgebra] {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {k : ℕ} {S : ι → Set E} {w w' : ι → ℝ} {g : ι → E → A} {h : ι → E → B}
    (L : A →L[ℝ] B →L[ℝ] D) (hg : HasUniformDerivBounds k S w g) (hh : HasUniformDerivBounds k S w' h) :
    HasUniformDerivBounds k S (fun i => w i * w' i) fun i x => L (g i x) (h i x) := by
  have H : UniformDerivBoundsClosedUnderAlgebra := hU.out; unfold UniformDerivBoundsClosedUnderAlgebra at H
  exact (H (ι := ι) (E := E) (A := A) (B := B) (D := D) k S w w').2.2.2.2.2.2.2.2.2.2.2.2.1 g h L hg hh

theorem hasUniformDerivBounds_congr_weight {k : ℕ} {S : ι → Set E} {w w' : ι → ℝ} {g : ι → E → A} (hg : HasUniformDerivBounds k S w g)
    (e : w = w') : HasUniformDerivBounds k S w' g := e ▸ hg

theorem isSmoothNear_comp {F : A → B} {h : E → A} {x : E} (hF : IsSmoothNear F (h x)) (hh : IsSmoothNear h x) :
    IsSmoothNear (F ∘ h) x := by
  have hc : ContinuousAt h x := hh.self_of_nhds.continuousAt
  filter_upwards [hc.eventually hF, hh] with y h1 h2
  exact h1.comp y h2

theorem fderiv_comp_eventuallyEq {F : A → B} {h : E → A} {x : E} (hF : IsSmoothNear F (h x)) (hh : IsSmoothNear h x) :
    fderiv ℝ (F ∘ h) =ᶠ[𝓝 x] fun y => ContinuousLinearMap.compL ℝ E A B (fderiv ℝ F (h y))
      (fderiv ℝ h y) := by
  have hc : ContinuousAt h x := hh.self_of_nhds.continuousAt
  filter_upwards [hc.eventually hF, hh] with y h1 h2
  rw [fderiv_comp y (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))]
  rfl

theorem hasUniformDerivBounds_zero_comp {S : ι → Set E} {w : ι → ℝ} {S' : ι → Set A} {F : ι → A → B} {h : ι → E → A}
    (hF : HasUniformDerivBounds 0 S' w F) (hm : ∀ i, MapsTo (h i) (S i) (S' i)) (hs : ∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x) :
    HasUniformDerivBounds 0 S w fun i => F i ∘ h i := by
  obtain ⟨hsm, C, hC0, hC⟩ := hF
  refine ⟨fun i x hx => isSmoothNear_comp (hsm i _ (hm i hx)) (hs i x hx), C, hC0, fun i x hx j hj => ?_⟩
  obtain rfl : j = 0 := Nat.le_zero.mp hj
  have := hC i (h i x) (hm i hx) 0 le_rfl
  simpa [norm_iteratedFDeriv_zero] using this

theorem hasUniformDerivBounds_succ_comp_of_fderiv_comp [Fact UniformDerivBoundsClosedUnderAlgebra] (k : ℕ) {S : ι → Set E} {w : ι → ℝ} {S' : ι → Set A}
    {F : ι → A → B} {h : ι → E → A}
    (hF : HasUniformDerivBounds (k + 1) S' w F) (hm : ∀ i, MapsTo (h i) (S i) (S' i)) (hs : ∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x)
    (hdh : HasUniformDerivBounds k S 1 fun i => fderiv ℝ (h i)) (hD : HasUniformDerivBounds k S w fun i => fderiv ℝ (F i) ∘ h i) :
    HasUniformDerivBounds (k + 1) S w fun i => F i ∘ h i := by
  have hF0 := ((hasUniformDerivBounds_succ_iff k S' w F).1 hF).1
  refine (hasUniformDerivBounds_succ_iff k S w _).2 ⟨hasUniformDerivBounds_zero_comp hF0 hm hs, ?_⟩
  have hB := hasUniformDerivBounds_congr_weight (hasUniformDerivBounds_bilinear_apply (ContinuousLinearMap.compL ℝ E A B) hD hdh)
    (w' := w) (funext fun i => by simp)
  refine hasUniformDerivBounds_congr_of_eventuallyEq hB fun i x hx => ?_
  exact fderiv_comp_eventuallyEq (hF.1 i _ (hm i hx)) (hs i x hx)

theorem hasUniformDerivBounds_succ_comp [Fact UniformDerivBoundsClosedUnderAlgebra] (S : ι → Set E) (k : ℕ) : ∀ {B : Type} [NormedAddCommGroup B]
    [NormedSpace ℝ B] (w : ι → ℝ) (S' : ι → Set A) (F : ι → A → B) (h : ι → E → A),
    HasUniformDerivBounds (k + 1) S' w F → (∀ i, MapsTo (h i) (S i) (S' i)) → (∀ i, ∀ x ∈ S i, IsSmoothNear (h i) x) →
    HasUniformDerivBounds k S 1 (fun i => fderiv ℝ (h i)) → HasUniformDerivBounds (k + 1) S w fun i => F i ∘ h i := by
  induction k with
  | zero =>
    intro B _ _ w S' F h hF hm hs hdh
    exact hasUniformDerivBounds_succ_comp_of_fderiv_comp 0 hF hm hs hdh (hasUniformDerivBounds_zero_comp ((hasUniformDerivBounds_succ_iff 0 S' w F).1 hF).2 hm hs)
  | succ m ih =>
    intro B _ _ w S' F h hF hm hs hdh
    exact hasUniformDerivBounds_succ_comp_of_fderiv_comp (m + 1) hF hm hs hdh
      (ih w S' (fun i => fderiv ℝ (F i)) h ((hasUniformDerivBounds_succ_iff (m + 1) S' w F).1 hF).2 hm hs
        (hasUniformDerivBounds_of_le_order hdh (Nat.le_succ m)))

end UniformDerivBoundsComposition
end MonopoleEquations
