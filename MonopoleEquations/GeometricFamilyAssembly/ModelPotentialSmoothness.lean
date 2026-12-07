import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
open scoped ContDiff Topology
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace LogNormSmoothness
open BubbleGluing

theorem contDiff_realFourSpaceToComplexPair [Fact OrthogonalComplexStructureFacts] : ContDiff ℝ ∞ realFourSpaceToComplexPair := by
  obtain ⟨L, -, hLs⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← hLs]
  exact L.symm.contDiff

theorem contDiffAt_logNorm {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ logNorm z := by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
  have h2 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  exact (Real.contDiffAt_log.2 h2).comp z h1

theorem contDiffAt_logNorm_fst_realFourSpaceToComplexPair [Fact OrthogonalComplexStructureFacts] {x : RealFourSpace} (h : (realFourSpaceToComplexPair x).1 ≠ 0) : ContDiffAt ℝ ∞ (fun y => logNorm (realFourSpaceToComplexPair y).1) x :=
  ContDiffAt.comp (g := logNorm) (f := fun y : RealFourSpace => (realFourSpaceToComplexPair y).1) x (contDiffAt_logNorm h)
    (contDiff_fst.comp contDiff_realFourSpaceToComplexPair).contDiffAt

theorem contDiffAt_logNorm_snd_realFourSpaceToComplexPair [Fact OrthogonalComplexStructureFacts] {x : RealFourSpace} (h : (realFourSpaceToComplexPair x).2 ≠ 0) : ContDiffAt ℝ ∞ (fun y => logNorm (realFourSpaceToComplexPair y).2) x :=
  ContDiffAt.comp (g := logNorm) (f := fun y : RealFourSpace => (realFourSpaceToComplexPair y).2) x (contDiffAt_logNorm h)
    (contDiff_snd.comp contDiff_realFourSpaceToComplexPair).contDiffAt

theorem bounds_of_mem_endDomain {g : GluingData} (hL : 0 < g.depth) {κ : ComplexTwoSpace} (h : κ ∈ g.endDomain) :
    |logNorm κ.1| < g.depth / 25 ∧ |logNorm κ.2| < g.depth / 25 := by
  obtain ⟨-, -, hk⟩ := h
  have hr : 0 < g.heightUnit := by unfold GluingData.heightUnit; positivity
  have hm : max |g.scaledLogNorm κ.1| |g.scaledLogNorm κ.2| < 40 := by
    have := hk; unfold GluingData.scaledLogNormRadius at this; rwa [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at this
  have e1 : |g.scaledLogNorm κ.1| < 40 := lt_of_le_of_lt (le_max_left _ _) hm
  have e2 : |g.scaledLogNorm κ.2| < 40 := lt_of_le_of_lt (le_max_right _ _) hm
  unfold GluingData.scaledLogNorm at e1 e2
  rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr] at e1 e2
  unfold GluingData.heightUnit at e1 e2
  constructor <;> linarith

theorem inv_two_mul_add_mul_add_lt_one {A L l : ℝ} (hA : 1 ≤ A) (hL : 0 < L) (hl : A + l < 2 * L + 2 * A) :
    (2 * L + 2 * A)⁻¹ * (A + l) < 1 := by
  rw [inv_mul_lt_iff₀ (by linarith)]; linarith

end LogNormSmoothness

open BubbleGluing LogNormSmoothness in
theorem eventuallyCellPotentialSmooth [Fact ProfileFunctionProperties] [Fact DepthFunctionProperties] [Fact OrthogonalComplexStructureFacts] : EventuallyCellPotentialSmooth := by
  have hP : ProfileFunctionProperties := Fact.out
  filter_upwards [(Fact.out : DepthFunctionProperties)] with c hc
  have hA : 1 ≤ c.lengthOffset := hc.2.2.1
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL g hgL
  subst hgL
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  have hx' := hx
  obtain ⟨h1, h2, -⟩ := hx'
  obtain ⟨b1, b2⟩ := bounds_of_mem_endDomain hL hx
  have ht0 : 0 ≤ scaleParameter c g.depth := by unfold scaleParameter; exact inv_nonneg.2 (by linarith)
  have hA0 : 0 < c.lengthOffset := by linarith
  set a := logNorm (realFourSpaceToComplexPair x).1
  set b := logNorm (realFourSpaceToComplexPair x).2
  rw [abs_lt] at b1 b2
  have c0 : cellDepths g (realFourSpaceToComplexPair x) 0 = 2 * g.depth / 3 - b := rfl
  have c1 : cellDepths g (realFourSpaceToComplexPair x) 1 = 2 * g.depth / 3 - 2 * a + b := rfl
  have hc0 : ContDiffAt ℝ ∞ (fun y => cellDepths g (realFourSpaceToComplexPair y) 0) x := by
    show ContDiffAt ℝ ∞ (fun y => 2 * g.depth / 3 - logNorm (realFourSpaceToComplexPair y).2) x
    exact contDiffAt_const.sub (contDiffAt_logNorm_snd_realFourSpaceToComplexPair h2)
  have hc1 : ContDiffAt ℝ ∞ (fun y => cellDepths g (realFourSpaceToComplexPair y) 1) x := by
    show ContDiffAt ℝ ∞ (fun y => 2 * g.depth / 3 - 2 * logNorm (realFourSpaceToComplexPair y).1 + logNorm (realFourSpaceToComplexPair y).2) x
    exact (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_logNorm_fst_realFourSpaceToComplexPair h1))).add (contDiffAt_logNorm_snd_realFourSpaceToComplexPair h2)
  have G0 : ContDiffAt ℝ ∞ (selfInteractionTerm c.lengthOffset (scaleParameter c g.depth)) (cellDepths g (realFourSpaceToComplexPair x) 0) :=
    (hP.inv_sq_le_deriv_deriv_ownTerm c.lengthOffset (scaleParameter c g.depth) _ hA0 ht0 (by rw [c0]; linarith)
      (by unfold scaleParameter; apply inv_two_mul_add_mul_add_lt_one hA hL; rw [c0]; linarith)).1.self_of_nhds
  have G1 : ContDiffAt ℝ ∞ (selfInteractionTerm c.lengthOffset (scaleParameter c g.depth)) (cellDepths g (realFourSpaceToComplexPair x) 1) :=
    (hP.inv_sq_le_deriv_deriv_ownTerm c.lengthOffset (scaleParameter c g.depth) _ hA0 ht0 (by rw [c1]; linarith)
      (by unfold scaleParameter; apply inv_two_mul_add_mul_add_lt_one hA hL; rw [c1]; linarith)).1.self_of_nhds
  have F01 : ContDiffAt ℝ ∞ (farInteractionTerm c.lengthOffset (scaleParameter c g.depth)) (cellDepths g (realFourSpaceToComplexPair x) 0 + cellDepths g (realFourSpaceToComplexPair x) 1) :=
    (hP.deriv_deriv_farTerm_nonneg c.lengthOffset (scaleParameter c g.depth) _ ht0 (by rw [c0, c1]; linarith)
      (by unfold scaleParameter; apply inv_two_mul_add_mul_add_lt_one hA hL; rw [c0, c1]; linarith)).1.self_of_nhds
  show ContDiffAt ℝ ∞ (fun y => -2 * logNorm (realFourSpaceToComplexPair y).1 - 2 * logNorm (realFourSpaceToComplexPair y).2 +
    selfInteractionTerm c.lengthOffset (scaleParameter c g.depth) (cellDepths g (realFourSpaceToComplexPair y) 0) + selfInteractionTerm c.lengthOffset (scaleParameter c g.depth) (cellDepths g (realFourSpaceToComplexPair y) 1) +
    farInteractionTerm c.lengthOffset (scaleParameter c g.depth) (cellDepths g (realFourSpaceToComplexPair y) 0 + cellDepths g (realFourSpaceToComplexPair y) 1)) x
  exact ((((contDiffAt_const.mul (contDiffAt_logNorm_fst_realFourSpaceToComplexPair h1)).sub (contDiffAt_const.mul (contDiffAt_logNorm_snd_realFourSpaceToComplexPair h2))).add
    (G0.comp x hc0)).add (G1.comp x hc1)).add (F01.comp x (hc0.add hc1))

instance instFactModelPotentialSmooth [Fact BubbleGluing.ProfileFunctionProperties] [Fact BubbleGluing.DepthFunctionProperties]
    [Fact OrthogonalComplexStructureFacts] : Fact BubbleGluing.EventuallyCellPotentialSmooth := ⟨eventuallyCellPotentialSmooth⟩

end MonopoleEquations
