import MonopoleEquations.RoundFourSphere.ZeroRepresentationQuaternionicUnitary
import MonopoleEquations.RoundFourSphere.ModuliChartStatements
import MonopoleEquations.RoundFourSphere.ZeroSetCompletedLevel
open scoped Topology ContDiff Manifold RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace AntiSelfDualZeroSet

variable {r s : ℕ}

theorem roundConformalFactor_pos (y : RealFourSpace) : 0 < roundConformalFactor y := by unfold roundConformalFactor; positivity

theorem contDiff_roundConformalFactor : ContDiff ℝ ∞ roundConformalFactor := by
  unfold roundConformalFactor; exact (contDiff_const.add (contDiff_norm_sq ℝ)).div_const _

theorem stereographicSphere_eq_conf_flat : Frame.stereographicSphere = Frame.flat.conformalRescale roundConformalFactor := rfl

theorem flat_smoothOn_univ : Frame.flat.IsSmoothOn univ :=
  ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem flat_connectionCoeff_eq_zero (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  have h : ∀ i, Frame.flat.basisVector i = fun _ => EuclideanSpace.single i (1 : ℝ) := fun i => rfl
  simp [Frame.structureCoeff, h, VectorField.lieBracket]

theorem continuous_selfDualFieldStrength_flat (A : GaugePotential r s) (hA : ContDiff ℝ ∞ A) : Continuous (selfDualFieldStrength Frame.flat A) := by
  have hc : ∀ j, Continuous fun x => A x j := fun j => (piLpProj (InfinitesimalGaugeAlgebra r s) j).continuous.comp hA.continuous
  have hd : ∀ i j, Continuous fun x => Frame.flat.directionalDeriv i (fun y => A y j) x := by
    intro i j
    have hj : ContDiff ℝ ∞ (fun y => A y j) := (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp hA
    simp only [Frame.directionalDeriv, Frame.basisVector, Frame.flat]
    exact (hj.continuous_fderiv (by simp)).clm_apply continuous_const
  unfold selfDualFieldStrength fieldStrength
  refine (selfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp ?_
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => (PiLp.continuous_toLp _ _).comp
    (continuous_pi fun j => ?_))
  simp only [flat_connectionCoeff_eq_zero, zero_smul, Finset.sum_const_zero, sub_zero]
  exact ((hd i j).sub (hd j i)).add ((InfinitesimalGaugeAlgebra.bracket.continuous.comp (hc i)).clm_apply (hc j))

theorem apply_zero_of_continuous_of_eq_zero_of_ne_zero {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : RealFourSpace → W) (hf : Continuous f)
    (h : ∀ y, y ≠ 0 → f y = 0) : f 0 = 0 := by
  have : f = fun _ => 0 := hf.ext_on (dense_compl_singleton 0) continuous_const fun y hy => h y hy
  exact congrFun this 0

theorem selfDualFieldStrength_stereographicSphere_smul [Fact GaugeConformalChange] (A : GaugePotential r s) (hA : ContDiff ℝ ∞ A) (y : RealFourSpace) :
    selfDualFieldStrength Frame.stereographicSphere (fun y => roundConformalFactor y • A y) y = roundConformalFactor y ^ 2 • selfDualFieldStrength Frame.flat A y := by
  unfold selfDualFieldStrength
  rw [stereographicSphere_eq_conf_flat, (Fact.out : GaugeConformalChange).fieldStrength_conformalRescale flat_smoothOn_univ contDiff_roundConformalFactor.contDiffOn (fun x _ => roundConformalFactor_pos x) y
    trivial (hA.differentiable (by simp) y), map_smul]

end AntiSelfDualZeroSet
end MonopoleEquations
