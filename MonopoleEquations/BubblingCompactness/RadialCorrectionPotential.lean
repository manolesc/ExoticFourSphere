import MonopoleEquations.BubblingCompactness.AntisymmetricCovariantDerivative
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeCorrection
variable {r s : ℕ}

theorem contDiff_potential_apply {b' : GaugePotential r s} (hb' : ContDiff ℝ ∞ b') (j : Fin 4) :
    ContDiff ℝ ∞ fun z => b' z j := (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp hb'

theorem sum_smul_antisymmetricCovariantDeriv_eq_of_radial {A' b' : GaugePotential r s} (hb' : ContDiff ℝ ∞ b') (hrad : ∀ y, contract y (A' y) = 0)
    (hctr : ∀ z ∈ ball (0:RealFourSpace) 1, contract z (b' z) = 0) {y : RealFourSpace} (hy : y ∈ ball (0:RealFourSpace) 1) (m : Fin 4) :
    ∑ i, y i • antisymmetricCovariantDeriv (adjointConnection A') b' y i m = fderiv ℝ (fun z => b' z m) y y + b' y m := by
  have hd : ∀ j, DifferentiableAt ℝ (fun z => b' z j) y := fun j =>
    ((contDiff_potential_apply hb' j).differentiable (by simp)) y
  have hS3 : ∑ i, y i • fderiv ℝ (fun z => b' z i) y (EuclideanSpace.single m 1) = -b' y m := by
    have hφ : HasFDerivAt (fun z => ∑ i ∈ Finset.univ, z i • b' z i)
        (∑ i ∈ Finset.univ, (y i • fderiv ℝ (fun z => b' z i) y +
          (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ).smulRight (b' y i))) y :=
      HasFDerivAt.fun_sum fun i _ => (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ).hasFDerivAt.smul (hd i).hasFDerivAt
    have h0 : (fun z => ∑ i ∈ Finset.univ, z i • b' z i) =ᶠ[𝓝 y] fun _ => (0 : InfinitesimalGaugeAlgebra r s) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact hctr z hz
    have h1 := hφ.fderiv
    rw [h0.fderiv_eq, fderiv_const_apply] at h1
    have h2 := congrArg (fun L : RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s => L (EuclideanSpace.single m 1)) h1
    simp only [Pi.zero_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, Finset.sum_add_distrib] at h2
    have hs : ∑ i, (EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ) (EuclideanSpace.single m 1) • b' y i = b' y m := by
      simp [EuclideanSpace.single_apply]
    rw [hs] at h2
    exact eq_neg_of_add_eq_zero_left h2.symm
  have e1 : ∑ i, y i • fderiv ℝ (fun z => b' z m) y (EuclideanSpace.single i 1) =
      fderiv ℝ (fun z => b' z m) y y := by
    have h1 := congrArg (fderiv ℝ (fun z => b' z m) y) (sum_smul_single y)
    rw [← h1]; simp [map_sum, map_smul]
  have e2 : ∑ i, y i • InfinitesimalGaugeAlgebra.bracket (A' y i) (b' y m) = 0 := by
    calc ∑ i, y i • InfinitesimalGaugeAlgebra.bracket (A' y i) (b' y m) = InfinitesimalGaugeAlgebra.bracket (contract y (A' y)) (b' y m) := by
          simp [contract, map_sum, map_smul]
      _ = 0 := by rw [hrad y]; simp
  have e4 : ∑ i, y i • InfinitesimalGaugeAlgebra.bracket (A' y m) (b' y i) = 0 := by
    calc ∑ i, y i • InfinitesimalGaugeAlgebra.bracket (A' y m) (b' y i) = InfinitesimalGaugeAlgebra.bracket (A' y m) (contract y (b' y)) := by
          simp [contract, map_sum, map_smul]
      _ = 0 := by rw [hctr y hy, map_zero]
  simp only [antisymmetricCovariantDeriv_apply, covariantDerivAlong_flat, adjointConnection, smul_sub, smul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [e1, e2, hS3, e4]
  abel

theorem contDiff_covariantDerivAlong {A' : GaugePotential r s} (hA' : ContDiff ℝ ∞ A') {u : RealFourSpace → InfinitesimalGaugeAlgebra r s} (hu : ContDiff ℝ ∞ u)
    (i : Fin 4) : ContDiff ℝ ∞ fun x => covariantDerivAlong Frame.flat (adjointConnection A') i u x := by
  simp only [covariantDerivAlong_flat, adjointConnection]
  exact ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).add
    ((InfinitesimalGaugeAlgebra.bracket.contDiff.comp ((piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp hA')).clm_apply hu)

theorem contDiff_antisymmetricCovariantDeriv {A' b' : GaugePotential r s} (hA' : ContDiff ℝ ∞ A') (hb' : ContDiff ℝ ∞ b') :
    ContDiff ℝ ∞ (antisymmetricCovariantDeriv (adjointConnection A') b') := by
  rw [contDiff_piLp]; intro i; rw [contDiff_piLp]; intro j
  exact (contDiff_covariantDerivAlong hA' (contDiff_potential_apply hb' j) i).sub (contDiff_covariantDerivAlong hA' (contDiff_potential_apply hb' i) j)

def radialCorrectionIntegrand (A' b' : GaugePotential r s) (y : RealFourSpace) (a : Fin 3) (t : ℝ) : InfinitesimalGaugeAlgebra r s :=
  ((1/2 : ℝ) * t) • antiSelfDualComponents (InfinitesimalGaugeAlgebra r s) (antisymmetricCovariantDeriv (adjointConnection A') b' (t • y)) a

def radialCorrectionPotential (A' b' : GaugePotential r s) (y : RealFourSpace) : CotangentTensor (InfinitesimalGaugeAlgebra r s) := WithLp.toLp 2 fun n =>
  Fin.cases (motive := fun _ => InfinitesimalGaugeAlgebra r s) 0 (fun a => ∫ t in (0:ℝ)..1, radialCorrectionIntegrand A' b' y a t) n

theorem contDiff_radialCorrectionIntegrand {A' b' : GaugePotential r s} (hA' : ContDiff ℝ ∞ A') (hb' : ContDiff ℝ ∞ b') (a : Fin 3) :
    ContDiff ℝ ∞ fun p : ℝ × RealFourSpace => radialCorrectionIntegrand A' b' p.2 a p.1 := by
  have hS : ContDiff ℝ ∞ fun p : ℝ × RealFourSpace => antiSelfDualComponents (InfinitesimalGaugeAlgebra r s) (antisymmetricCovariantDeriv (adjointConnection A') b' (p.1 • p.2)) a :=
    ((piLpProj (InfinitesimalGaugeAlgebra r s) a).comp (antiSelfDualComponents (InfinitesimalGaugeAlgebra r s))).contDiff.comp
      ((contDiff_antisymmetricCovariantDeriv hA' hb').comp (contDiff_fst.smul contDiff_snd))
  exact (contDiff_const.mul contDiff_fst).smul hS

theorem contDiff_radialCorrectionPotential {A' b' : GaugePotential r s} (hA' : ContDiff ℝ ∞ A') (hb' : ContDiff ℝ ∞ b') :
    ContDiff ℝ ∞ (radialCorrectionPotential A' b') := by
  rw [contDiff_piLp]; intro n
  rcases Fin.eq_zero_or_eq_succ n with rfl | ⟨a, rfl⟩
  · simp only [radialCorrectionPotential, PiLp.toLp_apply, Fin.cases_zero]; exact contDiff_const
  · simp only [radialCorrectionPotential, PiLp.toLp_apply, Fin.cases_succ]
    exact contDiffOn_univ.1 (RadialHomotopyIntegral.contDiffOn_integral_unitInterval isOpen_univ isOpen_univ
      (contDiff_radialCorrectionIntegrand hA' hb' a).contDiffOn (subset_univ _))

end RadialGaugeCorrection
end MonopoleEquations
