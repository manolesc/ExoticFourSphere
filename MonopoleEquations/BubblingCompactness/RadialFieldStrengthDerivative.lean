import MonopoleEquations.BubblingCompactness.CoordinatePotential
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeUniformBounds
variable {r s : ℕ}

theorem fderiv_radial_add_eq_sum_fieldStrength {U : Set RealFourSpace} {q : RealFourSpace} {a : GaugePotential r s} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U)
    (hrad : ∀ x ∈ U, ∑ m, (x - q) m • a x m = 0) {x : RealFourSpace} (hx : x ∈ U) :
    fderiv ℝ a x (x - q) + (1:ℝ) • a x =
      WithLp.toLp 2 (fun i => ∑ m, (x - q) m • fieldStrength Frame.flat a x m i) := by
  have hda : DifferentiableAt ℝ a x :=
    (ha.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hd : ∀ m, HasFDerivAt (fun y => a y m) ((piLpProj (InfinitesimalGaugeAlgebra r s) m).comp (fderiv ℝ a x)) x :=
    fun m => (piLpProj (InfinitesimalGaugeAlgebra r s) m).hasFDerivAt.comp x hda.hasFDerivAt
  have hc : ∀ m, HasFDerivAt (fun y : RealFourSpace => (y - q) m)
      ((EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).comp (ContinuousLinearMap.id ℝ RealFourSpace)) x :=
    fun m => (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const q)
  have hφ := HasFDerivAt.sum (u := Finset.univ) (fun m _ => (hc m).smul (hd m))
  have h0 : HasFDerivAt (fun y => ∑ m ∈ Finset.univ, (y - q) m • a y m) (0 : RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s) x := by
    apply (hasFDerivAt_const (0 : InfinitesimalGaugeAlgebra r s) x).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hrad y hy
  have hu := hφ.unique h0
  have hdi : ∀ m v, fderiv ℝ (fun y => a y m) x v = fderiv ℝ a x v m := fun m v => by
    rw [(hd m).fderiv]; rfl
  have key : ∀ i, a x i + ∑ m, (x - q) m • fderiv ℝ a x (EuclideanSpace.single i 1) m = 0 := by
    intro i
    have := congrArg (fun L : RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s => L (EuclideanSpace.single i 1)) hu
    simp [Finset.sum_add_distrib] at this
    simpa [add_comm] using this
  have hexp : fderiv ℝ a x (x - q) = ∑ m, (x - q) m • fderiv ℝ a x (EuclideanSpace.single m 1) := by
    conv_lhs => rw [eq_sum_smul_single (x - q)]
    simp [map_sum, map_smul]
  have hbr : ∀ i, ∑ m, (x - q) m • InfinitesimalGaugeAlgebra.bracket (a x m) (a x i) = 0 := by
    intro i
    have : InfinitesimalGaugeAlgebra.bracket (∑ m, (x - q) m • a x m) (a x i) = 0 := by rw [hrad x hx]; simp
    simpa [map_sum, map_smul] using this
  ext i : 1
  have hf : ∀ m, fieldStrength Frame.flat a x m i = fderiv ℝ a x (EuclideanSpace.single m 1) i -
      fderiv ℝ a x (EuclideanSpace.single i 1) m + InfinitesimalGaugeAlgebra.bracket (a x m) (a x i) := by
    intro m
    simp only [fieldStrength, PiLp.toLp_apply, structureCoeff_flat, zero_smul, Finset.sum_const_zero, sub_zero, Frame.directionalDeriv, hdi]
    rfl
  have hS : ∑ m, (x - q) m • fderiv ℝ a x (EuclideanSpace.single i 1) m = -(a x i) :=
    eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans (key i))
  simp only [hf, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hbr, add_zero, hS,
    PiLp.add_apply, one_smul, hexp, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, sub_neg_eq_add]

theorem contDiffOn_fieldStrength {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hc : ∀ i j k, ContDiffOn ℝ ∞ (e.structureCoeff i j k) U) (hA : ContDiffOn ℝ ∞ A U) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => fieldStrength e A y i j) U := by
  have hAj : ∀ j, ContDiffOn ℝ ∞ (fun y => A y j) U := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp_contDiffOn hA
  have hd : ∀ i j, ContDiffOn ℝ ∞ (fun y => e.directionalDeriv i (fun z => A z j) y) U := fun i j =>
    ((hAj j).fderiv_of_isOpen he.isOpen (by simp)).clm_apply (he.contDiffOn.clm_apply contDiffOn_const)
  simp only [fieldStrength, PiLp.toLp_apply]
  refine (((hd i j).sub (hd j i)).add ?_).sub ?_
  · exact (InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (hAj i)).clm_apply (hAj j)
  · exact ContDiffOn.sum fun k _ => (hc i j k).smul (hAj k)

end RadialGaugeUniformBounds
end MonopoleEquations
