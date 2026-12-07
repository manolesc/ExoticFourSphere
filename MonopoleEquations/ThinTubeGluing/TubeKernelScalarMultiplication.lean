import MonopoleEquations.ThinTubeGluing.PeriodicTubeKernelCompactness
open scoped Topology RealInnerProductSpace ContDiff
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicTubeKernelCompactness

theorem symbolFrameOperator_smul {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W') (f : RealFourSpace → W)
    (x : RealFourSpace) (hf : DifferentiableAt ℝ f x) (s : ℝ) :
    symbolFrameOperator e γ b (fun y => s • f y) x = s • symbolFrameOperator e γ b f x := by
  have hd : fderiv ℝ (fun y => s • f y) x = s • fderiv ℝ f x := (hf.hasFDerivAt.const_smul s).fderiv
  simp only [symbolFrameOperator, Frame.directionalDeriv, hd, ContinuousLinearMap.coe_smul', Pi.smul_apply, map_smul, smul_add,
    Finset.smul_sum]

theorem isDeckEquivariantField_smul {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {v : RealFourSpace → FieldSpace} (hv : IsDeckEquivariantField L ρ h v) (s : ℝ) :
    IsDeckEquivariantField L ρ h (fun y => s • v y) := fun x hx => by
  refine ⟨?_, ?_⟩
  · simp only [map_smul, ← (hv x hx).1]
  · simp only [← (hv x hx).2]

theorem norm_smul_sq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (s : ℝ) (v : W) :
    ‖s • v‖ ^ 2 = s ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

end PeriodicTubeKernelCompactness
end MonopoleEquations
