import MonopoleEquations.ControlledCharts.TubeAndCornerChartProperties
open scoped ContDiff Topology Real Manifold
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.PotentialSmoothness

lemma smoothStep_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h

lemma contDiff_smoothStep : ContDiff ℝ ∞ smoothStep := Real.smoothTransition.contDiff (n := ⊤)

lemma smoothRamp_of_le {a s : ℝ} (h : s ≤ a) : smoothRamp a s = 0 := by
  simp [smoothRamp, smoothStep_of_nonpos (by linarith : s - a ≤ 0)]

lemma smoothRamp_nonneg {a s : ℝ} (ha : 0 ≤ a) : 0 ≤ smoothRamp a s := by
  by_cases h : s ≤ a
  · rw [smoothRamp_of_le h]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

lemma lt_of_smoothRamp_ne_zero {a s : ℝ} (h : smoothRamp a s ≠ 0) : a < s := by
  by_contra h'; exact h (smoothRamp_of_le (not_lt.1 h'))

lemma contDiffAt_logNorm {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ logNorm z := by
  show ContDiffAt ℝ ∞ (fun z : ℂ => Real.log ‖z‖) z
  exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz)).comp z (contDiffAt_norm ℝ hz)

lemma continuousAt_of_isSmoothLocalDiffeomorphAt {f : ComplexTwoSpace → ComplexTwoSpace} {x : ComplexTwoSpace} (hf : IsSmoothLocalDiffeomorphAt f x) : ContinuousAt f x := by
  obtain ⟨Φ, hx, heq⟩ := hf
  have h1 : ContMDiffAt modelComplexTwoSpace modelComplexTwoSpace ∞ Φ x := Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hx)
  have h2 : f =ᶠ[𝓝 x] Φ := Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx) heq
  exact h1.continuousAt.congr h2.symm

lemma exists_extendByZero_eventuallyEq_comp_inverse {k : Parameters} (hk : TubeAtlas k) (D : TubeFace) {p : ComplexTwoSpace} (hp : p ∈ tubeDomain k D) :
    ∃ ψ : ComplexTwoSpace → ComplexTwoSpace, ContDiffAt ℝ ∞ ψ (tubeChart k D p) ∧ ψ (tubeChart k D p) = p ∧
      ∀ g : ComplexTwoSpace → ℝ, ∀ᶠ v in 𝓝 (tubeChart k D p), extendByZero k D g v = g (ψ v) := by
  obtain ⟨hop, -, hinj, hloc⟩ := hk.tubesAreOpenCharts D
  have hf : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ (tubeChart k D) p := hloc p hp
  have hl : hf.localInverse (tubeChart k D p) = p := hf.localInverse_left_inv hf.localInverse_mem_target
  refine ⟨hf.localInverse, contMDiffAt_iff_contDiffAt.1 hf.localInverse_contMDiffAt, hl, ?_⟩
  intro g
  have hc : ContinuousAt hf.localInverse (tubeChart k D p) := hf.localInverse_contMDiffAt.continuousAt
  have h1 : ∀ᶠ v in 𝓝 (tubeChart k D p), hf.localInverse v ∈ tubeDomain k D := by
    apply hc.preimage_mem_nhds; rw [hl]; exact hop.mem_nhds hp
  filter_upwards [h1, hf.localInverse_eventuallyEq_right] with v hv hv'
  have hv2 : tubeChart k D (hf.localInverse v) = v := hv'
  have hex : ∃ q ∈ tubeDomain k D, tubeChart k D q = v := ⟨_, hv, hv2⟩
  simp only [BubbleGluing.extendByZero, dif_pos hex]
  congr 1
  exact hinj hex.choose_spec.1 hv (hex.choose_spec.2.trans hv2.symm)

lemma contDiffAt_extendByZero_tubeChart {k : Parameters} (hk : TubeAtlas k) (D : TubeFace) {p : ComplexTwoSpace} (hp : p ∈ tubeDomain k D) {g : ComplexTwoSpace → ℝ}
    (hg : ContDiffAt ℝ ∞ g p) : ContDiffAt ℝ ∞ (extendByZero k D g) (tubeChart k D p) := by
  obtain ⟨ψ, hψ, hψp, he⟩ := exists_extendByZero_eventuallyEq_comp_inverse hk D hp
  have hg' : ContDiffAt ℝ ∞ g (ψ (tubeChart k D p)) := by rwa [hψp]
  exact (hg'.comp _ hψ).congr_of_eventuallyEq (he g)

lemma hasDerivAt_linearFractional (a b c d : ℂ) {w : ℂ} (h : c * w + d ≠ 0) :
    HasDerivAt (fun w => (a * w + b) / (c * w + d)) ((a * d - b * c) / (c * w + d) ^ 2) w := by
  have h1 : HasDerivAt (fun w => a * w + b) a w := by
    simpa using ((hasDerivAt_id w).const_mul a).add_const b
  have h2 : HasDerivAt (fun w => c * w + d) c w := by
    simpa using ((hasDerivAt_id w).const_mul c).add_const d
  rw [show (a * d - b * c) / (c * w + d) ^ 2 = (a * (c * w + d) - (a * w + b) * c) / (c * w + d) ^ 2 by ring]
  exact h1.div h2 h

lemma exists_endCoordinate_eq_linearFractional (D : TubeFace) (j : Fin 3) : ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
    ∀ w, endCoordinate D j w = (a * w + b) / (c * w + d) := by
  unfold endCoordinate
  split_ifs
  · fin_cases j
    · exact ⟨2, 0, -1, 2, by norm_num, fun w => by simp [transitionAtZero]; ring⟩
    · exact ⟨0, 2, 2, -1, by norm_num, fun w => by simp [transitionAtInfinity]; ring⟩
    · exact ⟨2, -2, 1, 1, by norm_num, fun w => by simp [localCoordAtOne]; ring⟩
  · fin_cases j
    · exact ⟨1, 0, 0, 1, by norm_num, fun w => by simp⟩
    · exact ⟨0, 1, 1, 0, by norm_num, fun w => by simp⟩
    · exact ⟨2, -2, 1, 1, by norm_num, fun w => by simp [localCoordAtOne]; ring⟩

lemma endDepth_eq_zero_of_endCoordinate_eq_zero {D : TubeFace} {j : Fin 3} {w : ℂ} (h : endCoordinate D j w = 0) : endDepth D j w = 0 := by
  unfold endCoordinate at h; unfold endDepth
  split_ifs at h ⊢ <;> fin_cases j <;> simp_all [logNorm]

lemma endCoordinate_ne_zero_of_endDepth_ne_zero {D : TubeFace} {j : Fin 3} {w : ℂ} (h : endDepth D j w ≠ 0) : endCoordinate D j w ≠ 0 :=
  fun h' => h (endDepth_eq_zero_of_endCoordinate_eq_zero h')

lemma contDiffAt_pantsEndLogDensity_of_endCoordinate_ne_zero {D : TubeFace} {j : Fin 3} {w : ℂ} (hU : ContDiffAt ℝ ∞ pantsLogDensity w) (hb : endCoordinate D j w ≠ 0) :
    ContDiffAt ℝ ∞ (pantsEndLogDensity D j) w := by
  obtain ⟨a, b, c, d, hdet, hbz⟩ := exists_endCoordinate_eq_linearFractional D j
  have hcd : c * w + d ≠ 0 := by intro h; apply hb; rw [hbz, h, div_zero]
  have hab : a * w + b ≠ 0 := by intro h; apply hb; rw [hbz, h, zero_div]
  have hbz' : endCoordinate D j = fun w => (a * w + b) / (c * w + d) := funext hbz
  have hne : ∀ᶠ z in 𝓝 w, c * z + d ≠ 0 :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually_ne hcd
  have hder : deriv (endCoordinate D j) =ᶠ[𝓝 w] fun z => (a * d - b * c) / (c * z + d) ^ 2 := by
    filter_upwards [hne] with z hz
    rw [hbz']; exact (hasDerivAt_linearFractional a b c d hz).deriv
  have heq : pantsEndLogDensity D j =ᶠ[𝓝 w] fun z => pantsLogDensity z - 2 * logNorm ((a * d - b * c) / (c * z + d) ^ 2 / ((a * z + b) / (c * z + d))) := by
    filter_upwards [hder] with z hz
    rw [pantsEndLogDensity, hz, hbz]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  refine hU.sub (contDiffAt_const.mul ?_)
  have hq : ContDiffAt ℂ ∞ (fun z : ℂ => (a * d - b * c) / (c * z + d) ^ 2 / ((a * z + b) / (c * z + d))) w := by
    apply ContDiffAt.div
    · exact contDiffAt_const.div (((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).pow 2) (pow_ne_zero 2 hcd)
    · exact ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).div
        ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const) hcd
    · exact div_ne_zero hab hcd
  have := (contDiffAt_logNorm (div_ne_zero (div_ne_zero hdet (pow_ne_zero 2 hcd)) (div_ne_zero hab hcd))).comp w (hq.restrict_scalars ℝ)
  exact this

lemma contDiffAt_selfInteractionTerm_and_farInteractionTerm_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hP : ProfileFunctionProperties) {A t : ℝ} {h : E → ℝ} {x : E}
    (hh : ContDiffAt ℝ ∞ h x) (hA : 0 < A) (h0 : 0 < A + h x) (h1 : |t * A| < 1) (h2 : |t * (A + h x)| < 1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => selfInteractionTerm A z.1 (h z.2)) (t, x) ∧
      ContDiffAt ℝ ∞ (fun z : ℝ × E => farInteractionTerm A z.1 (h z.2)) (t, x) := by
  obtain ⟨hg, hf⟩ := hP.isSmoothNear_jointly A hA (t, h x) h0 h1 h2
  have hk : ContDiffAt ℝ ∞ (fun z : ℝ × E => (z.1, h z.2)) (t, x) :=
    ContDiffAt.prodMk contDiffAt_fst (hh.comp _ contDiffAt_snd)
  have hg' : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => selfInteractionTerm A z.1 z.2) (t, h x) := hg.self_of_nhds
  have hf' : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => farInteractionTerm A z.1 z.2) (t, h x) := hf.self_of_nhds
  exact ⟨by have := hg'.comp (t, x) hk; exact this, by have := hf'.comp (t, x) hk; exact this⟩

end MonopoleEquations.PotentialSmoothness
