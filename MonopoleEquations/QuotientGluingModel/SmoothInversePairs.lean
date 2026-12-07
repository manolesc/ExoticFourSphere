import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
import FourManifoldQuotient.EtaleQuotientGluing.LocalDiffeomorphCriterion
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient Filter
noncomputable section
namespace MonopoleEquations.FaceFoldingNormalization
open MonopoleEquations.BubbleGluing

def complZeroOne : Set ℂ := {w | w ≠ 0 ∧ w ≠ 1}

theorem isOpen_complZeroOne : IsOpen complZeroOne := (isOpen_ne (x := (0:ℂ))).inter (isOpen_ne (x := (1:ℂ)))

def mk (a b : ℂ → ℂ) (p : ComplexTwoSpace) : ComplexTwoSpace := (p.1 * a p.2, b p.2)

structure IsSmoothWithInversePair (a b c : ℂ → ℂ) : Prop where
  contDiffAt_ne_zero_leftInverse : ∀ w ∈ complZeroOne, ContDiffAt ℝ ∞ a w ∧ a w ≠ 0 ∧ ContDiffAt ℝ ∞ b w ∧ b w ∈ complZeroOne ∧ c (b w) = w
  contDiffAt_mapsTo_rightInverse : ∀ w ∈ complZeroOne, ContDiffAt ℝ ∞ c w ∧ c w ∈ complZeroOne ∧ b (c w) = w

theorem bijOn_mk_of_isSmoothWithInversePair {a b c : ℂ → ℂ} (h : IsSmoothWithInversePair a b c) :
    BijOn (mk a b) {p : ComplexTwoSpace | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} {p : ComplexTwoSpace | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨h0, h1, h2⟩
    obtain ⟨-, ha, -, hb, -⟩ := h.contDiffAt_ne_zero_leftInverse p.2 ⟨h1, h2⟩
    exact ⟨mul_ne_zero h0 ha, hb.1, hb.2⟩
  · rintro p ⟨h0, h1, h2⟩ p' ⟨h0', h1', h2'⟩ he
    obtain ⟨-, ha, -, -, hc⟩ := h.contDiffAt_ne_zero_leftInverse p.2 ⟨h1, h2⟩
    obtain ⟨-, -, -, -, hc'⟩ := h.contDiffAt_ne_zero_leftInverse p'.2 ⟨h1', h2'⟩
    simp only [mk, Prod.mk.injEq] at he
    have e2 : p.2 = p'.2 := by rw [← hc, ← hc', he.2]
    rw [e2] at he ha
    have e1 : p.1 = p'.1 := mul_right_cancel₀ ha he.1
    exact Prod.ext e1 e2
  · rintro q ⟨h0, h1, h2⟩
    obtain ⟨-, hcW, hbc⟩ := h.contDiffAt_mapsTo_rightInverse q.2 ⟨h1, h2⟩
    obtain ⟨-, ha, -, -, -⟩ := h.contDiffAt_ne_zero_leftInverse _ hcW
    refine ⟨(q.1 / a (c q.2), c q.2), ⟨div_ne_zero h0 ha, hcW.1, hcW.2⟩, ?_⟩
    simp only [mk, hbc, div_mul_cancel₀ _ ha]

theorem isSmoothLocalDiffeomorphAt_mk {a b c : ℂ → ℂ} (h : IsSmoothWithInversePair a b c) (p : ComplexTwoSpace) (hp : p.2 ∈ complZeroOne) : IsSmoothLocalDiffeomorphAt (mk a b) p := by
  apply FourManifoldQuotient.LocalDiffeomorphCriterion.isSmoothLocalDiffeomorphAt_of_leftInverse (mk a b) (fun q => (q.1 * (a (c q.2))⁻¹, c q.2)) p
  · have hn : {v : ComplexTwoSpace | v.2 ∈ complZeroOne} ∈ 𝓝 p :=
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_complZeroOne.mem_nhds hp)
    filter_upwards [hn] with v hv
    obtain ⟨ha, ha0, hb, -, hc⟩ := h.contDiffAt_ne_zero_leftInverse v.2 hv
    refine ⟨?_, ?_⟩
    · exact (contDiffAt_fst.mul (ha.comp v contDiffAt_snd)).prodMk (hb.comp v contDiffAt_snd)
    · simp only [mk, hc, mul_inv_cancel_right₀ ha0]
  · have hb := (h.contDiffAt_ne_zero_leftInverse p.2 hp).2.2.2.1
    have hn : {v : ComplexTwoSpace | v.2 ∈ complZeroOne} ∈ 𝓝 (mk a b p) :=
      continuous_snd.continuousAt.preimage_mem_nhds (isOpen_complZeroOne.mem_nhds hb)
    filter_upwards [hn] with v hv
    obtain ⟨hc, hcW, -⟩ := h.contDiffAt_mapsTo_rightInverse v.2 hv
    obtain ⟨ha, ha0, -⟩ := h.contDiffAt_ne_zero_leftInverse _ hcW
    have hac : ContDiffAt ℝ ∞ (fun q : ComplexTwoSpace => a (c q.2)) v :=
      ha.comp v (hc.comp v contDiffAt_snd)
    exact (contDiffAt_fst.mul (hac.inv ha0)).prodMk (hc.comp v contDiffAt_snd)

theorem localCoordAtOne_one_sub_conj (f : ℂ) : localCoordAtOne (1 - conj f) = -conj (transitionAtZero f) := by
  simp only [localCoordAtOne, transitionAtZero, map_div₀, map_mul, map_sub, map_ofNat]
  rw [show (1 : ℂ) - conj f - 1 = -conj f by ring, show (1 : ℂ) - conj f + 1 = 2 - conj f by ring]
  ring

theorem transitionAtZero_one_sub_conj (f : ℂ) : transitionAtZero (1 - conj f) = -conj (localCoordAtOne f) := by
  simp only [localCoordAtOne, transitionAtZero, map_div₀, map_mul, map_sub, map_add, map_one, map_ofNat]
  rw [show (2 : ℂ) - (1 - conj f) = conj f + 1 by ring]
  ring

theorem localCoordAtOne_one_sub_inv (g : ℂ) (hg : g ≠ 0) : localCoordAtOne (1 - g⁻¹) = -transitionAtInfinity g := by
  simp only [localCoordAtOne, transitionAtInfinity]
  have hi : g⁻¹ ≠ 0 := inv_ne_zero hg
  rw [show (1 : ℂ) - g⁻¹ - 1 = (-1) * g⁻¹ by ring, show (1 : ℂ) - g⁻¹ + 1 = (2 * g - 1) * g⁻¹ by
    field_simp; ring, ← mul_assoc, mul_div_mul_right _ _ hi]
  ring

theorem transitionAtZero_one_sub_inv (g : ℂ) (hg : g ≠ 0) : transitionAtZero (1 - g⁻¹) = localCoordAtOne g := by
  simp only [localCoordAtOne, transitionAtZero]
  have hi : g⁻¹ ≠ 0 := inv_ne_zero hg
  rw [show (1 : ℂ) - g⁻¹ = (g - 1) * g⁻¹ by field_simp, show (2 : ℂ) - (g - 1) * g⁻¹ = (g + 1) * g⁻¹ by
    field_simp; ring, ← mul_assoc, mul_div_mul_right _ _ hi]

theorem localCoordAtOne_inv (w : ℂ) (hw : w ≠ 0) : localCoordAtOne w⁻¹ = -localCoordAtOne w := by
  simp only [localCoordAtOne]
  have hi : w⁻¹ ≠ 0 := inv_ne_zero hw
  rw [show w⁻¹ - 1 = (1 - w) * w⁻¹ by field_simp, show w⁻¹ + 1 = (w + 1) * w⁻¹ by field_simp; ring,
    ← mul_assoc, mul_div_mul_right _ _ hi]
  ring

theorem logNorm_neg (z : ℂ) : logNorm (-z) = logNorm z := by simp [logNorm]
theorem logNorm_conj (z : ℂ) : logNorm (conj z) = logNorm z := by simp [logNorm]

theorem neckProfileAtZero_one_sub_conj (f : ℂ) : neckProfileAtZero (1 - conj f) = -neckProfileAtZero f := by
  simp only [neckProfileAtZero, localCoordAtOne_one_sub_conj, transitionAtZero_one_sub_conj, logNorm_neg, logNorm_conj]; ring

theorem neckProfileAtZero_one_sub_inv (g : ℂ) (hg : g ≠ 0) : neckProfileAtZero (1 - g⁻¹) = -neckProfileAtInfinity g := by
  simp only [neckProfileAtZero, neckProfileAtInfinity, localCoordAtOne_one_sub_inv g hg, transitionAtZero_one_sub_inv g hg, logNorm_neg]; ring

end MonopoleEquations.FaceFoldingNormalization
