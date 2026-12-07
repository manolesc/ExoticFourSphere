import MonopoleEquations.ConnectionsAndCurvature.ParallelComplexStructureCriterion
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ParallelComplexStructureCurvature


theorem hasParallelComplexStructureOn_of_isTransition [Fact ConnectionTransitionCovariance] {r s : ℕ} {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {k : RealFourSpace → SpinGaugeMonoid r s} (hT : IsTransition e U e' U' ψ k)
    (hc : ∀ x ∈ U, ((k x).1.imJ = 0 ∧ (k x).1.imK = 0) ∨ ((k x).1.re = 0 ∧ (k x).1.imI = 0))
    (hK' : e'.HasParallelComplexStructureOn U') : e.HasParallelComplexStructureOn U := by
  intro x hx i
  have hU := hT.isLocalIsometry.source_smoothOn.isOpen
  have hpc : ContDiffOn ℝ ∞ (fun y => (k y).1) U := hT.contDiffOn.fst
  have hpd : DifferentiableAt ℝ (fun y => (k y).1) x := hT.isLocalIsometry.source_smoothOn.differentiableAt hpc hx
  have hcont : ContinuousAt (fun y => (k y).1) x := hpd.continuousAt
  have hunit : star (k x).1 * (k x).1 = 1 := by
    have h2 := (Unitary.mem_iff.1 (hT.mem_unitary x hx)).1
    have h3 := congrArg Prod.fst h2
    simpa using h3
  have hnorm : (k x).1.re ^ 2 + (k x).1.imI ^ 2 + (k x).1.imJ ^ 2 + (k x).1.imK ^ 2 = 1 := by
    have h := congrArg (fun q : ℍ => q.re) hunit
    simp [Quaternion.re_mul] at h
    nlinarith [h]
  have hspin := ((Fact.out : ConnectionTransitionCovariance).connectionForm_eq_of_isTransition hT x hx i).1
  have hy := hT.isLocalIsometry.mapsTo hx
  have hS : (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j • e'.selfDualConnectionForm (ψ x) j).imJ = 0 ∧
      (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j • e'.selfDualConnectionForm (ψ x) j).imK = 0 := by
    simp [Fin.sum_univ_four, (hK' _ hy 0).1, (hK' _ hy 0).2, (hK' _ hy 1).1, (hK' _ hy 1).2,
      (hK' _ hy 2).1, (hK' _ hy 2).2, (hK' _ hy 3).1, (hK' _ hy 3).2]
  rw [hspin]
  obtain ⟨hS1, hS2⟩ := hS
  rcases hc x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hev : ∀ᶠ y in 𝓝 x, (k y).1.imJ = 0 ∧ (k y).1.imK = 0 := by
      have g : ContinuousAt (fun y => (k y).1.re ^ 2 + (k y).1.imI ^ 2) x :=
        ((Quaternion.continuous_re.continuousAt.comp hcont).pow 2).add
          ((Quaternion.continuous_imI.continuousAt.comp hcont).pow 2)
      have hgx : (k x).1.re ^ 2 + (k x).1.imI ^ 2 = 1 := by
        rw [h1, h2] at hnorm; linarith
      have hlt := g.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < (k x).1.re ^ 2 + (k x).1.imI ^ 2 by
        rw [hgx]; norm_num))
      filter_upwards [hlt, hU.mem_nhds hx] with y hy hyU
      rcases hc y hyU with h | ⟨h3, h4⟩
      · exact h
      · exfalso; rw [h3, h4] at hy; norm_num at hy
    have hdJ : (e.directionalDeriv i (fun y => (k y).1) x).imJ = 0 := by
      rw [← ParallelComplexStructureCurvature.imJCLM_apply, ← Frame.directionalDeriv_continuousLinearMap ParallelComplexStructureCurvature.imJCLM hpd,
        Frame.directionalDeriv_congr (g := fun _ => (0 : ℝ)) (hev.mono fun y hy => by simp [hy.1])]
      simp
    have hdK : (e.directionalDeriv i (fun y => (k y).1) x).imK = 0 := by
      rw [← ParallelComplexStructureCurvature.imKCLM_apply, ← Frame.directionalDeriv_continuousLinearMap ParallelComplexStructureCurvature.imKCLM hpd,
        Frame.directionalDeriv_congr (g := fun _ => (0 : ℝ)) (hev.mono fun y hy => by simp [hy.2])]
      simp
    constructor <;> simp [Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_mul,
      Quaternion.imI_mul, h1, h2, hS1, hS2, hdJ, hdK]
  · have hev : ∀ᶠ y in 𝓝 x, (k y).1.re = 0 ∧ (k y).1.imI = 0 := by
      have g : ContinuousAt (fun y => (k y).1.imJ ^ 2 + (k y).1.imK ^ 2) x :=
        ((Quaternion.continuous_imJ.continuousAt.comp hcont).pow 2).add
          ((Quaternion.continuous_imK.continuousAt.comp hcont).pow 2)
      have hgx : (k x).1.imJ ^ 2 + (k x).1.imK ^ 2 = 1 := by
        rw [h1, h2] at hnorm; linarith
      have hlt := g.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < (k x).1.imJ ^ 2 + (k x).1.imK ^ 2 by
        rw [hgx]; norm_num))
      filter_upwards [hlt, hU.mem_nhds hx] with y hy hyU
      rcases hc y hyU with ⟨h3, h4⟩ | h
      · exfalso; rw [h3, h4] at hy; norm_num at hy
      · exact h
    have hd0 : (e.directionalDeriv i (fun y => (k y).1) x).re = 0 := by
      rw [← ParallelComplexStructureCurvature.reCLM_apply, ← Frame.directionalDeriv_continuousLinearMap ParallelComplexStructureCurvature.reCLM hpd,
        Frame.directionalDeriv_congr (g := fun _ => (0 : ℝ)) (hev.mono fun y hy => by simp [hy.1])]
      simp
    have hdI : (e.directionalDeriv i (fun y => (k y).1) x).imI = 0 := by
      rw [← ParallelComplexStructureCurvature.imICLM_apply, ← Frame.directionalDeriv_continuousLinearMap ParallelComplexStructureCurvature.imICLM hpd,
        Frame.directionalDeriv_congr (g := fun _ => (0 : ℝ)) (hev.mono fun y hy => by simp [hy.2])]
      simp
    constructor <;> simp [Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_mul,
      Quaternion.imI_mul, h1, h2, hS1, hS2, hd0, hdI]

end ParallelComplexStructureCurvature
end MonopoleEquations
