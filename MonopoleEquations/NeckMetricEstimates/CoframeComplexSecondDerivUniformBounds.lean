import MonopoleEquations.NeckMetricEstimates.CoframeComplexSecondDerivCoordChange
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace CoframeComplexSecondDeriv
open ContinuousLinearMap

section
variable {ι : Type} {S : ι → Set (ℝ × RealFourSpace)}

theorem hasUniformDerivBounds_congr {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {k : ℕ} {w : ι → ℝ}
    {g g' : ι → ℝ × RealFourSpace → A} (h : HasUniformDerivBounds k S w g) (h' : ∀ i, ∀ x ∈ S i, g' i =ᶠ[𝓝 x] g i) :
    HasUniformDerivBounds k S w g' :=
  (uniformDerivBoundsClosedUnderAlgebra_holds (ι := ι) (E := ℝ × RealFourSpace) (A := A) (B := A) (D := A) k S w w).2.2.2.1 g g' h h'

theorem hasUniformDerivBounds_clm_comp {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {k : ℕ} {w : ι → ℝ} (g : ι → ℝ × RealFourSpace → A) (L : A →L[ℝ] B) (h : HasUniformDerivBounds k S w g) :
    HasUniformDerivBounds k S w fun i x => L (g i x) :=
  (uniformDerivBoundsClosedUnderAlgebra_holds (ι := ι) (E := ℝ × RealFourSpace) (A := A) (B := B) (D := B) k S w w).2.2.2.2.2.2.2.2.2.1 g L h

theorem hasUniformDerivBounds_bilinear {A B D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D] {k : ℕ} {w : ι → ℝ}
    (g : ι → ℝ × RealFourSpace → A) (h : ι → ℝ × RealFourSpace → B) (L : A →L[ℝ] B →L[ℝ] D) (hg : HasUniformDerivBounds k S w g)
    (hh : HasUniformDerivBounds k S 1 h) : HasUniformDerivBounds k S w fun i x => L (g i x) (h i x) := by
  have := (uniformDerivBoundsClosedUnderAlgebra_holds (ι := ι) (E := ℝ × RealFourSpace) (A := A) (B := B) (D := D) k S w 1).2.2.2.2.2.2.2.2.2.2.2.2.1
    g h L hg hh
  simpa only [Pi.one_apply, mul_one] using this

theorem hasUniformDerivBounds_fderiv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {k : ℕ} {w : ι → ℝ}
    (g : ι → ℝ × RealFourSpace → A) (h : HasUniformDerivBounds (k + 1) S w g) : HasUniformDerivBounds k S w fun i => fderiv ℝ (g i) :=
  (((uniformDerivBoundsClosedUnderAlgebra_holds (ι := ι) (E := ℝ × RealFourSpace) (A := A) (B := A) (D := A) k S w w).2.2.2.2.2.2.2.2.2.2.2.2.2 g).mp h).2

theorem hasUniformDerivBounds_of_succ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {k : ℕ} {w : ι → ℝ}
    (g : ι → ℝ × RealFourSpace → A) (h : HasUniformDerivBounds (k + 1) S w g) : HasUniformDerivBounds k S w g :=
  (uniformDerivBoundsClosedUnderAlgebra_holds (ι := ι) (E := ℝ × RealFourSpace) (A := A) (B := A) (D := A) (k + 1) S w w).2.2.1 g k S h (by omega)
    (fun _ => subset_rfl) ⟨1, zero_le_one, fun i _ => by simp⟩
end

theorem fderiv_partial_eq_comp_inr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ × RealFourSpace → F} {s : ℝ}
    {y : RealFourSpace} (h : DifferentiableAt ℝ g (s, y)) :
    fderiv ℝ (fun y' => g (s, y')) y = fderiv ℝ g (s, y) ∘L ContinuousLinearMap.inr ℝ ℝ RealFourSpace :=
  (h.hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)).fderiv

def complexLinearPartCLM : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] RealFourSpace) -
    (compL ℝ RealFourSpace RealFourSpace RealFourSpace complexStructureCLM).comp ((compL ℝ RealFourSpace RealFourSpace RealFourSpace).flip complexStructureCLM))

theorem complexLinearPartCLM_apply (H : RealFourSpace →L[ℝ] RealFourSpace) : complexLinearPartCLM H = (1 / 2 : ℝ) • (H - complexStructureCLM ∘L H ∘L complexStructureCLM) := rfl

theorem hasUniformDerivBounds_coframeComplexSecondDeriv_and_deriv {ι : Type} (k : ℕ) (S : ι → Set (ℝ × RealFourSpace)) (w : ι → ℝ)
    (θ : ι → ℝ × RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (u : ι → ℝ × RealFourSpace → ℝ) (c : ℝ) (hc : 0 < c)
    (hθ : HasUniformDerivBounds (k + 1) S 1 θ) (hlow : ∀ i, ∀ p ∈ S i, ∀ v, c * ‖v‖ ≤ ‖θ i p v‖) (hu : HasUniformDerivBounds (k + 2) S w u) :
    HasUniformDerivBounds k S w (fun i z => coframeComplexSecondDeriv (fun y => θ i (z.1, y)) (fun y => u i (z.1, y)) z.2) ∧
    HasUniformDerivBounds k S w fun i z => coframeDeriv (fun y => θ i (z.1, y)) (fun y => u i (z.1, y)) z.2 := by
  let Linr : ((ℝ × RealFourSpace) →L[ℝ] ℝ) →L[ℝ] (RealFourSpace →L[ℝ] ℝ) := (compL ℝ RealFourSpace (ℝ × RealFourSpace) ℝ).flip (inr ℝ ℝ RealFourSpace)
  let LinrE : ((ℝ × RealFourSpace) →L[ℝ] RealFourSpace) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) := (compL ℝ RealFourSpace (ℝ × RealFourSpace) RealFourSpace).flip (inr ℝ ℝ RealFourSpace)
  have hu1 : HasUniformDerivBounds (k + 1) S w (fun i => fderiv ℝ (u i)) := hasUniformDerivBounds_fderiv u hu
  have hpd : HasUniformDerivBounds (k + 1) S w (fun i z => Linr (fderiv ℝ (u i) z)) := hasUniformDerivBounds_clm_comp _ Linr hu1
  have hinv : HasUniformDerivBounds (k + 1) S 1 (fun i z => (θ i z).inverse) :=
    ((uniformBoundsInvLogDetInvSqrt (ι := ι) (E := ℝ × RealFourSpace) (k + 1) S (fun _ => 1) c θ θ hc hθ).1 hlow).1
  have hdd : HasUniformDerivBounds (k + 1) S w (fun i z => compL ℝ RealFourSpace RealFourSpace ℝ (Linr (fderiv ℝ (u i) z)) ((θ i z).inverse)) :=
    hasUniformDerivBounds_bilinear _ _ _ hpd hinv
  have hdC1 : HasUniformDerivBounds (k + 1) S w fun i z => coframeDeriv (fun y => θ i (z.1, y)) (fun y => u i (z.1, y)) z.2 := by
    refine hasUniformDerivBounds_congr hdd fun i z hz => ?_
    filter_upwards [hu.1 i z hz] with z' hz'
    have e1 : fderiv ℝ (fun y => u i (z'.1, y)) z'.2 = Linr (fderiv ℝ (u i) z') :=
      fderiv_partial_eq_comp_inr (SecondDerivComplexStructure.differentiableAt hz')
    simp only [coframeDeriv]
    rw [e1]; rfl
  refine ⟨?_, hasUniformDerivBounds_of_succ _ hdC1⟩
  have hG : HasUniformDerivBounds (k + 1) S w (fun i z => SecondDerivComplexStructure.dualEquiv
      (coframeDeriv (fun y => θ i (z.1, y)) (fun y => u i (z.1, y)) z.2)) :=
    hasUniformDerivBounds_clm_comp _ (SecondDerivComplexStructure.dualEquiv : (RealFourSpace →L[ℝ] ℝ) →L[ℝ] RealFourSpace) hdC1
  have hG' := hasUniformDerivBounds_fderiv _ hG
  have hpG := hasUniformDerivBounds_clm_comp _ LinrE hG'
  have hhes := hasUniformDerivBounds_bilinear _ _ (compL ℝ RealFourSpace RealFourSpace RealFourSpace) hpG (hasUniformDerivBounds_of_succ _ hinv)
  have hlev := hasUniformDerivBounds_clm_comp _ complexLinearPartCLM hhes
  refine hasUniformDerivBounds_congr hlev fun i z hz => ?_
  filter_upwards [hG.1 i z hz] with z' hz'
  have e1 : fderiv ℝ (fun y => (InnerProductSpace.toDual ℝ RealFourSpace).symm
      (coframeDeriv (fun y => θ i (z'.1, y)) (fun y => u i (z'.1, y)) y)) z'.2 =
      LinrE (fderiv ℝ (fun z => SecondDerivComplexStructure.dualEquiv
        (coframeDeriv (fun y => θ i (z.1, y)) (fun y => u i (z.1, y)) z.2)) z') :=
    fderiv_partial_eq_comp_inr (SecondDerivComplexStructure.differentiableAt hz')
  simp only [coframeComplexSecondDeriv, coframeSecondDeriv]
  rw [e1, complexLinearPartCLM_apply]; rfl

end CoframeComplexSecondDeriv
end MonopoleEquations
