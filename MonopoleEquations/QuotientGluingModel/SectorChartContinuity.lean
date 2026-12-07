import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SectorContinuity
open MonopoleEquations.BubbleGluing

theorem exists_continuousAt_localInverse_of_isSmoothLocalDiffeomorphAt {φ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} {S : Set ComplexTwoSpace} (hφ : IsSmoothLocalDiffeomorphAt φ p) (hS : IsOpen S) (hp : p ∈ S) :
    ∃ g : ComplexTwoSpace → ComplexTwoSpace, ContinuousAt g (φ p) ∧ g (φ p) = p ∧
      ∀ᶠ v in 𝓝 (φ p), g v ∈ S ∧ φ (g v) = v := by
  obtain ⟨Φ, hps, heq⟩ := hφ
  have hφp : φ p = Φ.toPartialEquiv p := heq hps
  have hmt : Φ.toPartialEquiv p ∈ Φ.target := Φ.toPartialEquiv.map_source hps
  have hcont : ContinuousOn Φ.invFun Φ.target := Φ.contMDiffOn_invFun.continuousOn
  have hca : ContinuousAt Φ.invFun (φ p) := by
    rw [hφp]; exact hcont.continuousAt (Φ.open_target.mem_nhds hmt)
  have hleft : Φ.invFun (φ p) = p := by rw [hφp]; exact Φ.toPartialEquiv.left_inv hps
  refine ⟨Φ.invFun, hca, hleft, ?_⟩
  have h1 : ∀ᶠ v in 𝓝 (φ p), v ∈ Φ.target := by rw [hφp]; exact Φ.open_target.mem_nhds hmt
  have h2 : ∀ᶠ v in 𝓝 (φ p), Φ.invFun v ∈ S :=
    hca.preimage_mem_nhds (by rw [hleft]; exact hS.mem_nhds hp)
  filter_upwards [h1, h2] with v hv1 hv2
  refine ⟨hv2, ?_⟩
  have hs : Φ.invFun v ∈ Φ.source := Φ.toPartialEquiv.map_target hv1
  rw [heq hs]; exact Φ.toPartialEquiv.right_inv hv1

theorem continuousAt_logNorm {z : ℂ} (h : z ≠ 0) : ContinuousAt logNorm z := by
  show ContinuousAt (fun z : ℂ => Real.log ‖z‖) z
  exact (Real.continuousAt_log (norm_ne_zero_iff.mpr h)).comp continuous_norm.continuousAt

theorem continuousAt_scaledLogNormRadius (g : GluingData) {κ : ComplexTwoSpace} (h1 : κ.1 ≠ 0) (h2 : κ.2 ≠ 0) : ContinuousAt g.scaledLogNormRadius κ := by
  show ContinuousAt (fun κ : ComplexTwoSpace => ‖((logNorm κ.1 / g.heightUnit, logNorm κ.2 / g.heightUnit) : ℝ × ℝ)‖) κ
  exact continuous_norm.continuousAt.comp
    ((((continuousAt_logNorm h1).comp continuousAt_fst).div_const _).prodMk (((continuousAt_logNorm h2).comp continuousAt_snd).div_const _))

theorem continuousAt_localCoordAtOne {w : ℂ} (h : localCoordAtOne w ≠ 0) : ContinuousAt localCoordAtOne w := by
  have b : w + 1 ≠ 0 := by intro hb; apply h; simp [localCoordAtOne, hb]
  show ContinuousAt (fun w : ℂ => 2 * (w - 1) / (w + 1)) w
  exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
    (continuousAt_id.add continuousAt_const) b

theorem continuousAt_transitionAtZero {w : ℂ} (h : transitionAtZero w ≠ 0) : ContinuousAt transitionAtZero w := by
  have b : 2 - w ≠ 0 := by intro hb; apply h; simp [transitionAtZero, hb]
  show ContinuousAt (fun w : ℂ => 2 * w / (2 - w)) w
  exact (continuousAt_const.mul continuousAt_id).div (continuousAt_const.sub continuousAt_id) b

theorem continuousAt_transitionAtInfinity {w : ℂ} (h : transitionAtInfinity w ≠ 0) : ContinuousAt transitionAtInfinity w := by
  have b : 2 * w - 1 ≠ 0 := by intro hb; apply h; simp [transitionAtInfinity, hb]
  show ContinuousAt (fun w : ℂ => 2 / (2 * w - 1)) w
  exact continuousAt_const.div ((continuousAt_const.mul continuousAt_id).sub continuousAt_const) b

theorem continuousAt_sectors_chart (g : GluingData) (i : Fin 6) {p : ComplexTwoSpace} (h1 : p.1 ≠ 0) (h2 : ((g.sectors i).chart p).2 ≠ 0) :
    ContinuousAt (g.sectors i).chart p := by
  have hQ : ((g.expNegTwoThirdsDepth : ℝ) : ℂ) ≠ 0 := by
    have : (0:ℝ) < g.expNegTwoThirdsDepth := Real.exp_pos _
    exact_mod_cast this.ne'
  have hc1 : ContinuousAt (fun p : ComplexTwoSpace => p.1) p := continuousAt_fst
  have hc2 : ContinuousAt (fun p : ComplexTwoSpace => p.2) p := continuousAt_snd
  fin_cases i
  · change localCoordAtOne p.2 / (g.expNegTwoThirdsDepth : ℂ) ≠ 0 at h2
    have hX := continuousAt_localCoordAtOne (div_ne_zero_iff.mp h2).1
    show ContinuousAt (fun p : ComplexTwoSpace => (p.1 / (g.expNegTwoThirdsDepth : ℂ), localCoordAtOne p.2 / (g.expNegTwoThirdsDepth : ℂ))) p
    exact (hc1.div_const _).prodMk ((hX.comp hc2).div_const _)
  · change (g.expNegDepth : ℂ) ^ 2 / ((g.expNegTwoThirdsDepth : ℂ) * p.1 ^ 2 * transitionAtZero p.2) ≠ 0 at h2
    have hd := (div_ne_zero_iff.mp h2).2
    have hv := continuousAt_transitionAtZero (mul_ne_zero_iff.mp hd).2
    show ContinuousAt (fun p : ComplexTwoSpace => (-(g.expNegDepth : ℂ) / ((g.expNegTwoThirdsDepth : ℂ) * p.1), (g.expNegDepth : ℂ) ^ 2 / ((g.expNegTwoThirdsDepth : ℂ) * p.1 ^ 2 * transitionAtZero p.2))) p
    exact (continuousAt_const.div (continuousAt_const.mul hc1) (mul_ne_zero hQ h1)).prodMk
      (continuousAt_const.div ((continuousAt_const.mul (hc1.pow 2)).mul (hv.comp hc2)) hd)
  · change -conj (transitionAtZero p.2) / (g.expNegTwoThirdsDepth : ℂ) ≠ 0 at h2
    have hv := continuousAt_transitionAtZero (by simpa using (div_ne_zero_iff.mp h2).1)
    show ContinuousAt (fun p : ComplexTwoSpace => (-(g.expNegDepth : ℂ) / ((g.expNegTwoThirdsDepth : ℂ) * conj p.1), -conj (transitionAtZero p.2) / (g.expNegTwoThirdsDepth : ℂ))) p
    exact (continuousAt_const.div (continuousAt_const.mul (Complex.continuous_conj.continuousAt.comp hc1))
      (mul_ne_zero hQ (by simpa using h1))).prodMk
      (((Complex.continuous_conj.continuousAt.comp (hv.comp hc2)).neg).div_const _)
  · change localCoordAtOne p.2 / (g.expNegTwoThirdsDepth : ℂ) ≠ 0 at h2
    have hX := continuousAt_localCoordAtOne (div_ne_zero_iff.mp h2).1
    show ContinuousAt (fun p : ComplexTwoSpace => (p.1 / (g.expNegTwoThirdsDepth : ℂ), localCoordAtOne p.2 / (g.expNegTwoThirdsDepth : ℂ))) p
    exact (hc1.div_const _).prodMk ((hX.comp hc2).div_const _)
  · change -(g.expNegDepth : ℂ) ^ 2 / ((g.expNegTwoThirdsDepth : ℂ) * conj p.1 ^ 2 * conj (transitionAtZero p.2)) ≠ 0 at h2
    have hd := (div_ne_zero_iff.mp h2).2
    have hv := continuousAt_transitionAtZero (by simpa using (mul_ne_zero_iff.mp hd).2)
    show ContinuousAt (fun p : ComplexTwoSpace => (-(g.expNegDepth : ℂ) / ((g.expNegTwoThirdsDepth : ℂ) * conj p.1),
      -(g.expNegDepth : ℂ) ^ 2 / ((g.expNegTwoThirdsDepth : ℂ) * conj p.1 ^ 2 * conj (transitionAtZero p.2)))) p
    have hcj := Complex.continuous_conj.continuousAt.comp hc1
    exact (continuousAt_const.div (continuousAt_const.mul hcj) (mul_ne_zero hQ (by simpa using h1))).prodMk
      (continuousAt_const.div ((continuousAt_const.mul (hcj.pow 2)).mul
        (Complex.continuous_conj.continuousAt.comp (hv.comp hc2))) hd)
  · change -transitionAtInfinity p.2 / (g.expNegTwoThirdsDepth : ℂ) ≠ 0 at h2
    have hv := continuousAt_transitionAtInfinity (by simpa using (div_ne_zero_iff.mp h2).1)
    show ContinuousAt (fun p : ComplexTwoSpace => (-(g.expNegDepth : ℂ) / ((g.expNegTwoThirdsDepth : ℂ) * p.1), -transitionAtInfinity p.2 / (g.expNegTwoThirdsDepth : ℂ))) p
    exact (continuousAt_const.div (continuousAt_const.mul hc1) (mul_ne_zero hQ h1)).prodMk
      (((hv.comp hc2).neg).div_const _)

end MonopoleEquations.SectorContinuity
