import MonopoleEquations.NeckSplicingLimits.FrameBoundsNearFlat
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpFamily
variable {r s : ℕ}

theorem continuousOn_inverse_of_isSmoothOn {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) :
    ContinuousOn (fun x => (e x).inverse) U := by
  intro x hx
  obtain ⟨E, hE⟩ := he.isInvertible x hx
  have h1 : ContinuousAt (fun T : RealFourSpace →L[ℝ] RealFourSpace => T.inverse) (e x) := by
    rw [← hE]; exact (contDiffAt_map_inverse (n := 0) E).continuousAt
  exact h1.comp_continuousWithinAt (he.contDiffOn.continuousOn x hx)

theorem continuousOn_directionalDeriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    (he : e.IsSmoothOn U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) :
    ContinuousOn (e.directionalDeriv i f) U := by
  have h1 : ContinuousOn (fun x => fderiv ℝ f x) U :=
    hf.continuousOn_fderiv_of_isOpen he.isOpen (by simp)
  have h2 : ContinuousOn (fun x => e x (EuclideanSpace.single i 1)) U :=
    he.contDiffOn.continuousOn.clm_apply continuousOn_const
  exact h1.clm_apply h2

theorem contDiffOn_basisVector {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (e.basisVector i) U :=
  he.contDiffOn.clm_apply contDiffOn_const

theorem continuousOn_structureCoeff {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (i j k : Fin 4) :
    ContinuousOn (e.structureCoeff i j k) U := by
  have hL : ContinuousOn (fun x => VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x) U := by
    rw [VectorField.lieBracket_eq]
    exact ((contDiffOn_basisVector he j).continuousOn_fderiv_of_isOpen he.isOpen (by simp)).clm_apply
      (contDiffOn_basisVector he i).continuousOn |>.sub
      (((contDiffOn_basisVector he i).continuousOn_fderiv_of_isOpen he.isOpen (by simp)).clm_apply
      (contDiffOn_basisVector he j).continuousOn)
  have h2 : ContinuousOn (fun x => e.coframe x (VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x)) U :=
    (continuousOn_inverse_of_isSmoothOn he).clm_apply hL
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn h2

theorem continuousOn_fieldStrength {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) :
    ContinuousOn (fieldStrength e A) U := by
  have hAi : ∀ i, ContDiffOn ℝ ∞ (fun y => A y i) U := fun i =>
    (ContinuousLinearMap.contDiff (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s) i)).comp_contDiffOn hA
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun j => ?_)
  refine (((continuousOn_directionalDeriv he (hAi j) i).sub (continuousOn_directionalDeriv he (hAi i) j)).add ?_).sub ?_
  · exact (InfinitesimalGaugeAlgebra.bracket.continuous.comp_continuousOn (hAi i).continuousOn).clm_apply (hAi j).continuousOn
  · exact continuousOn_finset_sum _ fun k _ => (continuousOn_structureCoeff he i j k).smul (hAi k).continuousOn

theorem continuousOn_fieldStrengthNormSq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : LocalConfiguration r s V} {U : Set RealFourSpace}
    (he : D.frame.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ D.potential U) : ContinuousOn D.fieldStrengthNormSq U := by
  have : D.fieldStrengthNormSq = fun x => ‖fieldStrength D.frame D.potential x‖ ^ 2 := funext fun x => fieldStrengthNormSq_eq D x
  rw [this]
  exact ((continuousOn_fieldStrength he hA).norm).pow 2

end BlowUpFamily
end MonopoleEquations
