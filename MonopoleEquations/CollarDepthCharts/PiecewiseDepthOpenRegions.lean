import MonopoleEquations.CollarDepthCharts.PiecewiseDepthSheetAgreement
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient Complex MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.PiecewiseDepth

theorem piecewiseDepth_eq_of_mem_sheetRegion {c : ConstantChoice} {g : GluingData} (H : DepthConditions c g) {z : ℂ} {j : ℤ} (hz : z ∈ g.sheetRegion j) :
    piecewiseDepth c g z = horizontalPosDepth c g (exp (z - j * g.depth)) := by
  have hex : ∃ j : ℤ, z ∈ g.sheetRegion j := ⟨j, hz⟩
  unfold piecewiseDepth; rw [dif_pos hex]; exact horizontalPosDepth_exp_sub_eq_of_mem_sheetRegion H hex.choose_spec hz

theorem piecewiseDepth_eq_of_mem_latticeDiskRegion {c : ConstantChoice} {g : GluingData} (H : DepthConditions c g) {z : ℂ} {j k : ℤ} (hz : z ∈ g.latticeDiskRegion j k) :
    piecewiseDepth c g z = horizontalNegDepth c g (z - g.torusLattice j k) := by
  have hL := H.cutoffProfileProperties.depth_ge
  unfold piecewiseDepth
  split_ifs with h1 h2
  · exact (horizontalPosDepth_eq_horizontalNegDepth_of_mem H h1.choose_spec hz).2
  · obtain ⟨e1, e2⟩ := eq_of_mem_latticeDiskRegion (by linarith) h2.choose_spec hz
    rw [e1, e2]
  · exact absurd ⟨(j, k), hz⟩ h2

theorem isOpen_neg_lt_logNorm_localCoordAtOne {a : ℝ} (ha : 0 < a) : IsOpen {w : ℂ | -a < logNorm (localCoordAtOne w) ∧ w ≠ 1} := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨h1, h2⟩
  by_cases hw : w + 1 = 0
  · have : w = -1 := by linear_combination hw
    subst this
    apply Filter.mem_of_superset (ball_mem_nhds (-1 : ℂ) one_pos)
    intro y hy
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hy
    constructor
    · rcases eq_or_ne (y + 1) 0 with h0 | h0
      · simp [localCoordAtOne, h0, logNorm]; linarith
      · have hy1 : 1 < ‖y - 1‖ := by
          have : ‖(2 : ℂ)‖ ≤ ‖y + 1‖ + ‖y - 1‖ := by
            calc ‖(2 : ℂ)‖ = ‖(y + 1) - (y - 1)‖ := by congr 1; ring
              _ ≤ ‖y + 1‖ + ‖y - 1‖ := norm_sub_le _ _
          norm_num at this; linarith
        have hp : 0 < ‖y + 1‖ := norm_pos_iff.2 h0
        have : 2 < ‖localCoordAtOne y‖ := by
          unfold localCoordAtOne; rw [norm_div, norm_mul, lt_div_iff₀ hp]; norm_num; nlinarith
        have : 0 < logNorm (localCoordAtOne y) := Real.log_pos (by linarith)
        linarith
    · rintro rfl; norm_num at hy
  · have hX0 : localCoordAtOne w ≠ 0 := localCoordAtOne_ne_zero h2 hw
    have hc : ContinuousAt (fun w => logNorm (localCoordAtOne w)) w :=
      (contDiffAt_logNorm hX0).continuousAt.comp (contDiffAt_localCoordAtOne hw).continuousAt
    exact (hc.eventually (lt_mem_nhds h1)).and (eventually_ne_nhds h2)

theorem isOpen_sheetRegion (g : GluingData) (hL : 0 < g.depth) (j : ℤ) : IsOpen (g.sheetRegion j) := by
  have e : g.sheetRegion j = {z : ℂ | |z.re - j * g.depth| < 3 / 5 * g.depth} ∩
      (fun z => exp (z - j * g.depth)) ⁻¹' {w | -(6 / 5 * g.depth) < logNorm (localCoordAtOne w) ∧ w ≠ 1} := by
    ext z; exact Iff.rfl
  rw [e]
  exact IsOpen.inter (isOpen_lt ((continuous_re.sub continuous_const).abs) continuous_const)
    ((isOpen_neg_lt_logNorm_localCoordAtOne (by linarith)).preimage (Complex.continuous_exp.comp (continuous_id.sub continuous_const)))

theorem isOpen_latticeDiskRegion (g : GluingData) (hL : 0 < g.depth) (hZB : IsOpen g.cuspComplement) (j k : ℤ) : IsOpen (g.latticeDiskRegion j k) := by
  have e : g.latticeDiskRegion j k = (g.cuspComplement ∩ ball (g.torusLattice j k) 1) ∩
      (fun z => g.normalizedBaseCoord (z - g.torusLattice j k)) ⁻¹' {w | -(6 / 5 * g.depth) < logNorm (localCoordAtOne w) ∧ w ≠ 1} := by
    ext z; simp only [GluingData.latticeDiskRegion, mem_inter_iff, mem_ball, dist_eq_norm, mem_preimage, mem_ofPred_eq]; tauto
  rw [e]
  have hc : ContinuousOn (fun z => g.normalizedBaseCoord (z - g.torusLattice j k)) (g.cuspComplement ∩ ball (g.torusLattice j k) 1) := by
    intro z hz
    have hu : ‖z - g.torusLattice j k‖ < 1 := by rw [← dist_eq_norm]; exact hz.2
    have h1 : ContinuousAt (fun z : ℂ => z - g.torusLattice j k) z := (continuous_sub_right _).continuousAt
    have h2 : ContinuousAt (fun z => g.normalizedBaseCoord (z - g.torusLattice j k)) z :=
      ContinuousAt.comp (g := g.normalizedBaseCoord) (f := fun z : ℂ => z - g.torusLattice j k) (ne_zero_of_mem_cuspComplement_of_norm_sub_lt hL hz.1 hu).2.2.2.continuousAt h1
    exact h2.continuousWithinAt
  exact hc.isOpen_inter_preimage (hZB.inter isOpen_ball) (isOpen_neg_lt_logNorm_localCoordAtOne (by linarith))

end MonopoleEquations.PiecewiseDepth
