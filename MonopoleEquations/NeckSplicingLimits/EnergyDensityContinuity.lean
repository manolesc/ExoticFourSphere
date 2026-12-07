import MonopoleEquations.NeckSplicingLimits.BlowUpSequencesEnergyAtoms
import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyConcentrationBounds
variable {r s : ℕ}

theorem det_ne_zero_of_isInvertible {M : RealFourSpace →L[ℝ] RealFourSpace} (h : M.IsInvertible) : M.det ≠ 0 := by
  obtain ⟨u, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' u.toLinearEquiv).ne_zero

theorem continuousOn_volumeDensity {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContinuousOn e.volumeDensity U := by
  unfold Frame.volumeDensity
  have hd : ContinuousOn (fun x => (e x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn he.contDiffOn.continuousOn
  refine (hd.abs).inv₀ fun x hx => ?_
  simpa using det_ne_zero_of_isInvertible (he.isInvertible x hx)

theorem continuousOn_coframe {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContinuousOn e.coframe U := by
  intro x hx
  obtain ⟨u, hu⟩ := he.isInvertible x hx
  have h1 : ContinuousAt ContinuousLinearMap.inverse (e x) := by
    rw [← hu]; exact (contDiffAt_map_inverse u (n := 0)).continuousAt
  exact h1.comp_continuousWithinAt (he.contDiffOn.continuousOn x hx)

theorem contDiffOn_basisVector {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (e.basisVector i) U :=
  (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn he.contDiffOn

theorem continuousOn_directionalDeriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    (he : e.IsSmoothOn U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) :
    ContinuousOn (e.directionalDeriv i f) U := by
  unfold Frame.directionalDeriv
  exact (hf.continuousOn_fderiv_of_isOpen he.isOpen (by simp)).clm_apply
    (contDiffOn_basisVector he i).continuousOn

theorem continuousOn_structureCoeff {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (i j k : Fin 4) :
    ContinuousOn (e.structureCoeff i j k) U := by
  unfold Frame.structureCoeff
  have hb : ContinuousOn (VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j)) U := by
    have h := fun m => (contDiffOn_basisVector he m).continuousOn_fderiv_of_isOpen he.isOpen (by simp)
    show ContinuousOn (fun x => fderiv ℝ (e.basisVector j) x (e.basisVector i x) - fderiv ℝ (e.basisVector i) x (e.basisVector j x)) U
    exact ((h j).clm_apply (contDiffOn_basisVector he i).continuousOn).sub
      ((h i).clm_apply (contDiffOn_basisVector he j).continuousOn)
  have := (continuousOn_coframe he).clm_apply hb
  exact (PiLp.continuous_apply 2 _ k).comp_continuousOn this

theorem continuousOn_fieldStrength {e : Frame} {A : GaugePotential r s} {U : Set RealFourSpace} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContinuousOn (fieldStrength e A) U := by
  have hAj : ∀ j, ContDiffOn ℝ ∞ (fun y => A y j) U := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp_contDiffOn hA
  have hAc : ∀ j, ContinuousOn (fun y => A y j) U := fun j => (hAj j).continuousOn
  unfold fieldStrength
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun j => ?_)
  refine (((continuousOn_directionalDeriv he (hAj j) i).sub (continuousOn_directionalDeriv he (hAj i) j)).add ?_).sub ?_
  · exact (InfinitesimalGaugeAlgebra.bracket.continuous.comp_continuousOn (hAc i)).clm_apply (hAc j)
  · exact continuousOn_finsetSum _ fun k _ => (continuousOn_structureCoeff he i j k).smul (hAc k)

theorem continuousOn_antiSelfDualEnergyDensity {e : Frame} {A : GaugePotential r s} {U : Set RealFourSpace} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContinuousOn (antiSelfDualEnergyDensity e A) U := by
  unfold antiSelfDualEnergyDensity antiSelfDualFieldStrength
  exact ((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp_continuousOn (continuousOn_fieldStrength he hA)).norm.pow 2

theorem continuousOn_antiSelfDualEnergyCoordDensity {e : Frame} {A : GaugePotential r s} {U : Set RealFourSpace} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContinuousOn (antiSelfDualEnergyCoordDensity e A) U :=
  (continuousOn_antiSelfDualEnergyDensity he hA).mul (continuousOn_volumeDensity he)

theorem volumeDensity_nonneg (e : Frame) (x : RealFourSpace) : 0 ≤ e.volumeDensity x := inv_nonneg.2 (abs_nonneg _)
theorem antiSelfDualEnergyDensity_nonneg (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : 0 ≤ antiSelfDualEnergyDensity e A x := by unfold antiSelfDualEnergyDensity; positivity
theorem antiSelfDualEnergyCoordDensity_nonneg (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : 0 ≤ antiSelfDualEnergyCoordDensity e A x :=
  mul_nonneg (antiSelfDualEnergyDensity_nonneg e A x) (volumeDensity_nonneg e x)

theorem iteratedCovariantDerivNormSq_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    (u : RealFourSpace → W) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 0 u x = ‖u x‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]

theorem norm_fieldStrength_sq (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    ‖fieldStrength e A x‖ ^ 2 = ∑ a, ∑ b, ‖fieldStrength e A x a b‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun a _ => PiLp.norm_sq_eq_of_L2 _ _

theorem exists_bounds_of_jetDensityControl [Fact CoordinatePotentialComparison] (r s : ℕ) (K : ℕ → ℝ) : ∃ Cv : ℝ, 0 < Cv ∧
    ∀ (C : ℕ → ℝ → ℝ) (e : Frame) (A : GaugePotential r s) (U : Set RealFourSpace) (j : ℕ → RealFourSpace → ℝ), JetDensityControl C K e A U j →
    ∀ x ∈ U, antiSelfDualEnergyDensity e A x ≤ j 0 x ∧ Cv⁻¹ ≤ e.volumeDensity x ∧ e.volumeDensity x ≤ Cv ∧
      antiSelfDualEnergyDensity e A x ≤ Cv * antiSelfDualEnergyCoordDensity e A x ∧ antiSelfDualEnergyCoordDensity e A x ≤ Cv * j 0 x := by
  obtain ⟨Cv, hCv, h⟩ := (Fact.out : CoordinatePotentialComparison).1 r s (K 0)
  refine ⟨Cv, hCv, fun C e A U j hc x hx => ?_⟩
  obtain ⟨-, h2⟩ := h e U A (hc.jetDensityInequalities 0).frame_isSmoothOn (hc.frameBoundedOn 0) hc.contDiffOn
  obtain ⟨-, hfM, hv1, hv2, -⟩ := h2 x hx
  have hdom := hc.iteratedDerivNormSq_fieldStrength_le 0 x hx
  simp only [iteratedCovariantDerivNormSq_zero] at hdom
  have hen : antiSelfDualEnergyDensity e A x ≤ j 0 x := by
    unfold antiSelfDualEnergyDensity
    calc ‖antiSelfDualFieldStrength e A x‖ ^ 2 ≤ ‖fieldStrength e A x‖ ^ 2 := by gcongr
      _ = _ := norm_fieldStrength_sq e A x
      _ ≤ j 0 x := hdom
  have hvpos : 0 < e.volumeDensity x := lt_of_lt_of_le (inv_pos.2 hCv) hv1
  have h0 := antiSelfDualEnergyDensity_nonneg e A x
  refine ⟨hen, hv1, hv2, ?_, ?_⟩
  · unfold antiSelfDualEnergyCoordDensity
    have : 1 ≤ Cv * e.volumeDensity x := by
      have := mul_le_mul_of_nonneg_left hv1 hCv.le
      rwa [mul_inv_cancel₀ hCv.ne'] at this
    nlinarith
  · unfold antiSelfDualEnergyCoordDensity
    calc antiSelfDualEnergyDensity e A x * e.volumeDensity x ≤ j 0 x * Cv := mul_le_mul hen hv2 hvpos.le (h0.trans hen)
      _ = _ := mul_comm _ _

end EnergyConcentrationBounds
end MonopoleEquations
