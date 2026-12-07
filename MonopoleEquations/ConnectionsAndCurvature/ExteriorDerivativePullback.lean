import MonopoleEquations.ConnectionsAndCurvature.CoordinateExteriorDerivative
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CoordinateFormTransfer

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {x : RealFourSpace}

theorem fderiv_clm_apply_const_right {c : RealFourSpace → (F →L[ℝ] G)} (hc : DifferentiableAt ℝ c x) (w : F) (v : RealFourSpace) :
    fderiv ℝ (fun y => c y w) x v = fderiv ℝ c x v w := by
  rw [fderiv_clm_apply hc (differentiableAt_const w)]; simp

theorem fderiv_clm_apply_comp {ψ : RealFourSpace → RealFourSpace} {A : RealFourSpace → (F →L[ℝ] G)} {g : RealFourSpace → F}
    (hA : DifferentiableAt ℝ A (ψ x)) (hψ : DifferentiableAt ℝ ψ x) (hg : DifferentiableAt ℝ g x)
    (v : RealFourSpace) : fderiv ℝ (fun y => A (ψ y) (g y)) x v =
      fderiv ℝ A (ψ x) (fderiv ℝ ψ x v) (g x) + A (ψ x) (fderiv ℝ g x v) := by
  have hc : DifferentiableAt ℝ (fun y => A (ψ y)) x := hA.comp x hψ
  rw [fderiv_clm_apply hc hg]
  have h2 : fderiv ℝ (fun y => A (ψ y)) x = (fderiv ℝ A (ψ x)).comp (fderiv ℝ ψ x) :=
    fderiv_comp x hA hψ
  simp [h2, add_comm]

theorem differentiableAt_fderiv_isSymmSndFDerivAt_of_contDiffAt {ψ : RealFourSpace → RealFourSpace} (hψ : ContDiffAt ℝ ∞ ψ x) :
    DifferentiableAt ℝ ψ x ∧ DifferentiableAt ℝ (fderiv ℝ ψ) x ∧ IsSymmSndFDerivAt ℝ ψ x :=
  ⟨hψ.differentiableAt (by simp),
    (hψ.fderiv_right (m := ∞) FrameVectorFieldBracket.infty_add_one_le).differentiableAt (by simp),
    hψ.isSymmSndFDerivAt FrameVectorFieldBracket.minSmoothness_two_le_infty⟩

theorem fderiv_pullbackOneForm_apply {ψ : RealFourSpace → RealFourSpace} {A : RealFourSpace → OneFormSpace} (hψ : ContDiffAt ℝ ∞ ψ x)
    (hA : DifferentiableAt ℝ A (ψ x)) (a b : RealFourSpace) :
    fderiv ℝ (fun y => pullbackOneForm (fderiv ℝ ψ y) (A (ψ y))) x a b =
      fderiv ℝ A (ψ x) (fderiv ℝ ψ x a) (fderiv ℝ ψ x b) +
        A (ψ x) (fderiv ℝ (fderiv ℝ ψ) x a b) := by
  obtain ⟨h1, h2, -⟩ := differentiableAt_fderiv_isSymmSndFDerivAt_of_contDiffAt hψ
  have hd : DifferentiableAt ℝ (fun y => pullbackOneForm (fderiv ℝ ψ y) (A (ψ y))) x :=
    (hA.comp x h1).clm_comp h2
  rw [← fderiv_clm_apply_const_right hd]
  have hg : DifferentiableAt ℝ (fun y => fderiv ℝ ψ y b) x := h2.clm_apply (differentiableAt_const b)
  show fderiv ℝ (fun y => A (ψ y) (fderiv ℝ ψ y b)) x a = _
  rw [fderiv_clm_apply_comp hA h1 hg, fderiv_clm_apply_const_right h2]

theorem extDerivOneForm_pullbackOneForm {ψ : RealFourSpace → RealFourSpace} {A : RealFourSpace → OneFormSpace} (hψ : ContDiffAt ℝ ∞ ψ x)
    (hA : DifferentiableAt ℝ A (ψ x)) (v w : RealFourSpace) :
    extDerivOneForm (fun y => pullbackOneForm (fderiv ℝ ψ y) (A (ψ y))) x v w =
      extDerivOneForm A (ψ x) (fderiv ℝ ψ x v) (fderiv ℝ ψ x w) := by
  obtain ⟨-, -, hs⟩ := differentiableAt_fderiv_isSymmSndFDerivAt_of_contDiffAt hψ
  rw [extDerivOneForm_apply, extDerivOneForm_apply, fderiv_pullbackOneForm_apply hψ hA, fderiv_pullbackOneForm_apply hψ hA, hs w v]; ring

theorem fderiv_pullbackTwoForm_apply {ψ : RealFourSpace → RealFourSpace} {B : RealFourSpace → BilinearFormSpace} (hψ : ContDiffAt ℝ ∞ ψ x)
    (hB : DifferentiableAt ℝ B (ψ x)) (a b c : RealFourSpace) :
    fderiv ℝ (fun y => pullbackTwoForm (fderiv ℝ ψ y) (B (ψ y))) x a b c =
      fderiv ℝ B (ψ x) (fderiv ℝ ψ x a) (fderiv ℝ ψ x b) (fderiv ℝ ψ x c) +
        B (ψ x) (fderiv ℝ (fderiv ℝ ψ) x a b) (fderiv ℝ ψ x c) +
        B (ψ x) (fderiv ℝ ψ x b) (fderiv ℝ (fderiv ℝ ψ) x a c) := by
  obtain ⟨h1, h2, -⟩ := differentiableAt_fderiv_isSymmSndFDerivAt_of_contDiffAt hψ
  have hg : ∀ b, DifferentiableAt ℝ (fun y => fderiv ℝ ψ y b) x := fun b =>
    h2.clm_apply (differentiableAt_const b)
  have hd : DifferentiableAt ℝ (fun y => pullbackTwoForm (fderiv ℝ ψ y) (B (ψ y))) x :=
    (differentiableAt_const _).clm_apply h2 |>.clm_comp ((hB.comp x h1).clm_comp h2)
  have hdb : DifferentiableAt ℝ (fun y => pullbackTwoForm (fderiv ℝ ψ y) (B (ψ y)) b) x :=
    hd.clm_apply (differentiableAt_const b)
  have hBb : DifferentiableAt ℝ (fun y => B (ψ y) (fderiv ℝ ψ y b)) x :=
    (hB.comp x h1).clm_apply (hg b)
  rw [← fderiv_clm_apply_const_right hd, ← fderiv_clm_apply_const_right hdb]
  show fderiv ℝ (fun y => B (ψ y) (fderiv ℝ ψ y b) (fderiv ℝ ψ y c)) x a = _
  rw [fderiv_clm_apply hBb (hg c)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply]
  rw [fderiv_clm_apply_comp hB h1 (hg b), fderiv_clm_apply_const_right h2, fderiv_clm_apply_const_right h2]
  simp only [ContinuousLinearMap.add_apply]; ring

theorem extDerivTwoForm_pullbackTwoForm {ψ : RealFourSpace → RealFourSpace} {B : RealFourSpace → BilinearFormSpace} (hψ : ContDiffAt ℝ ∞ ψ x)
    (hB : DifferentiableAt ℝ B (ψ x)) (hsk : ∀ v w, B (ψ x) v w = -B (ψ x) w v) (u v w : RealFourSpace) :
    extDerivTwoForm (fun y => pullbackTwoForm (fderiv ℝ ψ y) (B (ψ y))) x u v w =
      extDerivTwoForm B (ψ x) (fderiv ℝ ψ x u) (fderiv ℝ ψ x v) (fderiv ℝ ψ x w) := by
  obtain ⟨-, -, hs⟩ := differentiableAt_fderiv_isSymmSndFDerivAt_of_contDiffAt hψ
  rw [extDerivTwoForm_apply, extDerivTwoForm_apply, fderiv_pullbackTwoForm_apply hψ hB, fderiv_pullbackTwoForm_apply hψ hB, fderiv_pullbackTwoForm_apply hψ hB, hs v u, hs w v,
    hs u w]
  linear_combination hsk (fderiv ℝ ψ x v) (fderiv ℝ (fderiv ℝ ψ) x w u) +
    hsk (fderiv ℝ ψ x w) (fderiv ℝ (fderiv ℝ ψ) x u v) +
    hsk (fderiv ℝ ψ x u) (fderiv ℝ (fderiv ℝ ψ) x v w)

end CoordinateFormTransfer
end MonopoleEquations
