import MonopoleEquations.NeckMetricEstimates.SmoothNearCalculus
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.PotentialFrameSmoothness
open BubbleGluing

theorem isOpen_setOf_logNorm_localCoordAtOne_gt_and_ne_one {L : ℝ} (hL : 0 < L) : IsOpen {w : ℂ | -(6 / 5 * L) < logNorm (localCoordAtOne w) ∧ w ≠ 1} := by
  rw [isOpen_iff_mem_nhds]
  rintro w0 ⟨h1, h2⟩
  by_cases hw : w0 = -1
  · subst hw
    apply Filter.mem_of_superset (ball_mem_nhds (-1 : ℂ) one_pos)
    intro w hw'
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hw'
    have h2' : ‖(2 : ℂ)‖ ≤ ‖w + 1‖ + ‖w - 1‖ := by
      have := norm_sub_le (w + 1) (w - 1)
      have e : w + 1 - (w - 1) = 2 := by ring
      rwa [e] at this
    have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
    refine ⟨?_, ?_⟩
    · have : 0 ≤ logNorm (localCoordAtOne w) := by
        by_cases he : w + 1 = 0
        · simp [localCoordAtOne, logNorm, he]
        · unfold logNorm localCoordAtOne
          apply Real.log_nonneg
          rw [norm_div, le_div_iff₀ (norm_pos_iff.2 he), norm_mul, hn2]
          linarith
      linarith
    · rintro rfl; norm_num at hw'
  · have hden : w0 + 1 ≠ 0 := fun h => hw (by linear_combination h)
    have hX : ContinuousAt (fun w : ℂ => 2 * (w - 1) / (w + 1)) w0 :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt).div
        (continuous_id.add continuous_const).continuousAt hden
    have hc : ContinuousAt (fun w => logNorm (localCoordAtOne w)) w0 := by
      unfold logNorm localCoordAtOne
      exact hX.norm.log (by simp [hden, sub_eq_zero, h2])
    exact (hc.eventually (lt_mem_nhds h1)).and (isOpen_ne.mem_nhds h2)

theorem isOpen_sheetRegion (g : GluingData) (hL : 0 < g.depth) (j : ℤ) : IsOpen (g.sheetRegion j) := by
  have h1 : IsOpen {z : ℂ | |z.re - j * g.depth| < 3 / 5 * g.depth} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen ((fun z : ℂ => Complex.exp (z - j * g.depth)) ⁻¹'
      {w : ℂ | -(6 / 5 * g.depth) < logNorm (localCoordAtOne w) ∧ w ≠ 1}) := (isOpen_setOf_logNorm_localCoordAtOne_gt_and_ne_one hL).preimage (by fun_prop)
  have := h1.inter h2
  convert this using 1
  ext z; simp only [GluingData.sheetRegion, mem_setOf_eq, mem_inter_iff, mem_preimage]

theorem carriesFrameFunctionAtPoint_id_comp {e e' e'' : Frame} {f f' f'' : RealFourSpace → ℝ} {φ : RealFourSpace → RealFourSpace} {s : ℝ} {x : RealFourSpace}
    (h1 : CarriesFrameFunctionAtPoint e e' f f' id 1 x) (hi : (e' x).IsInvertible) (h2 : CarriesFrameFunctionAtPoint e' e'' f' f'' φ s x) :
    CarriesFrameFunctionAtPoint e e'' f f'' φ s x := by
  have hh : ∀ w, e' x ((e' x).inverse w) = w := fun w => by
    simpa using congrArg (fun L => L w) hi.self_comp_inverse
  have hc : frameChangeDerivative e e'' φ x = frameChangeDerivative e' e'' φ x ∘L frameChangeDerivative e e' id x := by
    ext v : 1
    simp [frameChangeDerivative, Frame.coframe, hh]
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]; exact orthogonalComplexStructureFacts_holds.isOrientedOrthogonalNormalizingIf_comp h2.1 h1.1
  · rw [hc, orthogonalComplexStructureFacts_holds.complexStructureSign_comp h2.1 h1.1, h2.2.1, h1.2.1, mul_one]
  · rw [h1.2.2]; exact h2.2.2

end MonopoleEquations.PotentialFrameSmoothness
