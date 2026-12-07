import MonopoleEquations.BubbleTreeModels.SectionCoordsDistBoundOfDerivatives
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.SectionCoordsDistControl

theorem contDiff_det : ContDiff ℝ ∞ (fun M : RealFourSpace →L[ℝ] RealFourSpace => M.det) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have : (fun M : RealFourSpace →L[ℝ] RealFourSpace => M.det) = fun M => ∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (EuclideanSpace.proj (σ i) ∘L
        ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1)) M := by
    funext M
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
  rw [this]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ContinuousLinearMap.contDiff _)

theorem det_ne_zero_of_isInvertible {M : RealFourSpace →L[ℝ] RealFourSpace} (h : M.IsInvertible) : M.det ≠ 0 := by
  obtain ⟨A, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set RealFourSpace} {e : ℝ → Frame}

theorem contDiffOn_univ_prod_of_contDiffAt {F : ℝ × RealFourSpace → W} (h : ∀ z : ℝ × RealFourSpace, z.2 ∈ U → ContDiffAt ℝ ∞ F z) :
    ContDiffOn ℝ ∞ F ((univ : Set ℝ) ×ˢ U) :=
  fun z hz => (h z hz.2).contDiffWithinAt

theorem contDiffAt_of_contDiffOn_univ_prod (hU : IsOpen U) {F : ℝ × RealFourSpace → W} (hF : ContDiffOn ℝ ∞ F ((univ : Set ℝ) ×ˢ U)) {z : ℝ × RealFourSpace}
    (hz : z.2 ∈ U) : ContDiffAt ℝ ∞ F z :=
  hF.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hz⟩)

section
variable (hU : IsOpen U) (hE : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) ((univ : Set ℝ) ×ˢ U))
  (hinv : ∀ t, ∀ y ∈ U, (e t y).IsInvertible)
include hU hE

theorem contDiffOn_basisVector (i : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).basisVector i z.2) ((univ : Set ℝ) ×ˢ U) :=
  hE.clm_apply contDiffOn_const

theorem contDiffOn_fderiv_basisVector (j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => fderiv ℝ ((e z.1).basisVector j) z.2) ((univ : Set ℝ) ×ˢ U) := by
  refine contDiffOn_univ_prod_of_contDiffAt fun z hz => ?_
  have hV := contDiffAt_of_contDiffOn_univ_prod hU (contDiffOn_basisVector hU hE j) (z := (z.1, z.2)) hz
  have h1 : ContDiffAt ℝ ∞ (Function.uncurry fun (z : ℝ × RealFourSpace) (w : RealFourSpace) => (e z.1).basisVector j w) (z, z.2) :=
    hV.comp (f := fun p : (ℝ × RealFourSpace) × RealFourSpace => (p.1.1, p.2)) (z, z.2) (by fun_prop)
  exact ContDiffAt.fderiv h1 contDiffAt_snd (by simp)

include hinv in
theorem contDiffOn_coframe : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).coframe z.2) ((univ : Set ℝ) ×ˢ U) := by
  refine contDiffOn_univ_prod_of_contDiffAt fun z hz => ?_
  exact ((hinv z.1 z.2 hz).contDiffAt_map_inverse (n := ∞)).comp z (contDiffAt_of_contDiffOn_univ_prod hU hE hz)

include hinv in
theorem contDiffOn_bracketCoeff (i j k : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).structureCoeff i j k z.2) ((univ : Set ℝ) ×ˢ U) := by
  have e1 : (fun z : ℝ × RealFourSpace => (e z.1).structureCoeff i j k z.2) = fun z => EuclideanSpace.proj (𝕜 := ℝ) k
      ((e z.1).coframe z.2 (fderiv ℝ ((e z.1).basisVector j) z.2 ((e z.1).basisVector i z.2) -
        fderiv ℝ ((e z.1).basisVector i) z.2 ((e z.1).basisVector j z.2))) := by
    funext z; simp [Frame.structureCoeff, VectorField.lieBracket]
  rw [e1]
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn ((contDiffOn_coframe hU hE hinv).clm_apply
    (((contDiffOn_fderiv_basisVector hU hE j).clm_apply (contDiffOn_basisVector hU hE i)).sub ((contDiffOn_fderiv_basisVector hU hE i).clm_apply (contDiffOn_basisVector hU hE j))))

include hinv in
theorem contDiffOn_connectionCoeff (i j k : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).connectionCoeff i j k z.2) ((univ : Set ℝ) ×ˢ U) :=
  (((contDiffOn_bracketCoeff hU hE hinv i j k).sub (contDiffOn_bracketCoeff hU hE hinv i k j)).sub (contDiffOn_bracketCoeff hU hE hinv j k i)).div_const _

include hinv in
theorem contDiffOn_selfDualConnectionForm (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).selfDualConnectionForm z.2 i) ((univ : Set ℝ) ×ˢ U) :=
  ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    ((contDiffOn_connectionCoeff hU hE hinv i j k).div_const _).smul contDiffOn_const

include hinv in
theorem contDiffOn_volumeDensity : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).volumeDensity z.2) ((univ : Set ℝ) ×ˢ U) := by
  refine contDiffOn_univ_prod_of_contDiffAt fun z hz => ?_
  have hM : (e z.1 z.2).det ≠ 0 := det_ne_zero_of_isInvertible (hinv z.1 z.2 hz)
  have h1 : ContDiffAt ℝ ∞ (fun N : RealFourSpace →L[ℝ] RealFourSpace => |N.det|) (e z.1 z.2) :=
    (contDiffAt_abs (n := ⊤) hM).comp _ (contDiff_det.contDiffAt)
  have h2 : ContDiffAt ℝ ∞ (fun N : RealFourSpace →L[ℝ] RealFourSpace => |N.det|⁻¹) (e z.1 z.2) :=
    (contDiffAt_inv ℝ (abs_ne_zero.2 hM)).comp (e z.1 z.2) h1
  exact h2.comp (g := fun N : RealFourSpace →L[ℝ] RealFourSpace => |N.det|⁻¹) (f := fun z : ℝ × RealFourSpace => e z.1 z.2) z (contDiffAt_of_contDiffOn_univ_prod hU hE hz)
end

end MonopoleEquations.SectionCoordsDistControl
