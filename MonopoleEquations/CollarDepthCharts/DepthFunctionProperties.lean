import MonopoleEquations.CollarDepthCharts.HorizontalTubeLogWeight
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.DepthFunction
open MonopoleEquations.BubbleGluing

def DepthFunctionProperties (c : ConstantChoice) : Prop := ∀ D : TubeFace,
  (∀ u ∈ genericLocus, IsSmoothNear (c.depth D) u ∧ 0 ≤ c.depth D u ∧ (2 * c.initialDepth + 3 ≤ c.depth D u → ∃ p ∈ c.deepLocus D, tubeChart c.parameters D p = u) ∧
    (c.depth D u ≠ 0 → ∃ p ∈ tubeDomain c.parameters D, tubeChart c.parameters D p = u ∧ c.initialDepth < tubeLogWeight (depthThreshold c.parameters) D p)) ∧
  (∀ p ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p ∧
    (∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D p) = c.neighbourDepth D j p.2) ∧
    ∀ E, E ≠ D → (∀ j, E ≠ neighborFace D j) → c.depth E (tubeChart c.parameters D p) = 0) ∧
  ∀ S : ℝ, IsCompact {u ∈ genericLocus | ∀ D, c.depth D u ≤ S}

theorem tubeDepthProperties_iff_eventually : TubeDepthProperties ↔ ∀ᶠ c in constantChoiceFilter, DepthFunctionProperties c := Iff.rfl

theorem localCoordAtOne_horizontalNegBaseCoord (g : GluingData) (ζ : ℂ) (hζ : ζ ≠ 0) (hd : 2 * conj ζ + (g.expNegDepth : ℂ) ^ 2 ≠ 0) :
    localCoordAtOne (g.horizontalNegBaseCoord ζ) = -(g.expNegDepth : ℂ) ^ 2 / conj ζ := by
  have hq : (g.expNegDepth : ℂ) ≠ 0 := by simp [GluingData.expNegDepth, Complex.exp_ne_zero]
  have hc : conj ζ ≠ 0 := by simpa using hζ
  unfold localCoordAtOne GluingData.horizontalNegBaseCoord
  rw [div_sub_one hd, div_add_one hd, mul_div_assoc, div_div_div_cancel_right₀ hd]
  have : 2 * conj ζ - (g.expNegDepth : ℂ) ^ 2 + (2 * conj ζ + (g.expNegDepth : ℂ) ^ 2) = 4 * conj ζ := by ring
  rw [this]
  field_simp
  ring

theorem logNorm_le_of_scaledLogNorm_add_le_neg_one (g : GluingData) (hL : 0 < g.depth) (t : ℂ) (c : ℝ) (h : g.scaledLogNorm t + c ≤ -1) :
    logNorm t ≤ -(c + 1) * (g.depth / 1000) := by
  have hr : 0 < g.depth / 1000 := by positivity
  have h2 : logNorm t / (g.depth / 1000) ≤ -(c + 1) := by simp only [GluingData.scaledLogNorm, GluingData.heightUnit] at h; linarith
  rwa [div_le_iff₀ hr] at h2

theorem mem_latticeDiskRegion_of_neighborOffset_le_neg_one (g : GluingData) (hL : 0 < g.depth) (z : ℂ) (j k : ℤ) (hz : z ∈ g.cuspComplement) (hn : ‖z - g.torusLattice j k‖ < 1)
    (hor : g.neighborOffset .horizontalDeck 2 (exp (z - g.torusLattice j k)) ≤ -1 ∨ z = g.torusLattice j k) : z ∈ g.latticeDiskRegion j k := by
  obtain ⟨h1, h2, -⟩ := hz j k hn
  set ζ := localCoordAtOne (exp (z - g.torusLattice j k)) with hζdef
  have hq : (g.expNegDepth : ℂ) ≠ 0 := by simp [GluingData.expNegDepth, Complex.exp_ne_zero]
  have hd : 2 * conj ζ + (g.expNegDepth : ℂ) ^ 2 ≠ 0 := by
    intro h; apply h2
    have := congrArg conj h
    simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_conj, map_ofNat, map_zero] at this
    linear_combination this
  have hwN : g.normalizedBaseCoord (z - g.torusLattice j k) = g.horizontalNegBaseCoord ζ := rfl
  refine ⟨hz, hn, ?_, ?_⟩
  · rw [hwN]
    by_cases hζ : ζ = 0
    · have : g.horizontalNegBaseCoord ζ = -1 := by
        simp only [GluingData.horizontalNegBaseCoord, hζ, map_zero, mul_zero, zero_sub, zero_add]; field_simp
      rw [this]; simp [localCoordAtOne, logNorm]; linarith
    · have hlq : logNorm (-(g.expNegDepth : ℂ) ^ 2) = -2 * g.depth := by
        rw [show logNorm (-(g.expNegDepth : ℂ) ^ 2) = logNorm ((g.expNegDepth : ℂ) ^ 2) by simp [logNorm], logNorm_pow, logNorm_expNegDepth]; push_cast; ring
      rw [localCoordAtOne_horizontalNegBaseCoord g ζ hζ hd, logNorm_div (by simpa using pow_ne_zero 2 hq) (by simpa using hζ), hlq]
      have hlc : logNorm (conj ζ) = logNorm ζ := by simp [logNorm]
      rw [hlc]
      rcases hor with h | h
      · simp only [GluingData.neighborOffset, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
        have := logNorm_le_of_scaledLogNorm_add_le_neg_one g hL _ _ h
        rw [← hζdef] at this
        push_cast; nlinarith
      · exfalso; apply hζ; rw [hζdef, h]; simp [localCoordAtOne]
  · rw [hwN]; intro h
    unfold GluingData.horizontalNegBaseCoord at h
    rw [div_eq_one_iff_eq hd] at h
    have : (g.expNegDepth : ℂ) ^ 2 = 0 := by linear_combination -h / 2
    exact hq (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)

theorem tubeChart_horizontalNeg_ne_horizontalDeck (k : Parameters) (hPc : TubeAtlas k) : ∀ p ∈ tubeDomain k .horizontalNeg, ∀ P ∈ tubeDomain k .horizontalDeck, tubeChart k .horizontalNeg p ≠ tubeChart k .horizontalDeck P := by
  intro p hp P hP h
  rcases (hPc.tubeOverlapsAtCorners .horizontalNeg .horizontalDeck (by decide) p hp P hP).mp h with h' | h' <;> exact h'.elim

theorem mem_deepLocus_and_depth_eq_zero_of_lt (c : ConstantChoice) (hs : 0 ≤ c.initialDepth) (hPc : TubeAtlas c.parameters)
    (hdom : ∀ (D : TubeFace) (p : ComplexTwoSpace), p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → c.initialDepth - 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p → p ∈ tubeDomain c.parameters D)
    (hLam : DepthFunctionProperties c) (D D' : TubeFace) (hD : isVertical D = false)
    (hcor : ∀ p ∈ tubeDomain c.parameters D', ∀ P ∈ tubeDomain c.parameters D, tubeChart c.parameters D' p ≠ tubeChart c.parameters D P)
    (P : ComplexTwoSpace) (hP : P ∈ tubeDomain c.parameters D) (hP1 : P.1 ≠ 0) (hsnd_ne : P.2 ≠ 0) (hP3 : P.2 ≠ 1) (hMp : tubeChart c.parameters D P ∈ genericLocus)
    (K : ℝ) (hK1 : 3 * (c.initialDepth + 1) / 2 + 1 ≤ K) (hK2 : 2 * (2 * c.initialDepth + 3) ≤ K)
    (h : K < tubeLogWeight c.initialDepth D P ∨ K < c.depth D (tubeChart c.parameters D P) + c.depth D' (tubeChart c.parameters D P)) :
    P ∈ c.deepLocus D ∧ c.depth D' (tubeChart c.parameters D P) = 0 := by
  have h0' : c.depth D' (tubeChart c.parameters D P) = 0 := by
    by_contra hne
    obtain ⟨p', hp', he, -⟩ := ((hLam D').1 _ hMp).2.2.2 hne
    exact hcor p' hp' P hP he
  refine ⟨?_, h0'⟩
  rcases h with h | h
  · refine ⟨hP1, hsnd_ne, hP3, ?_⟩
    have := tubeLogWeight_le_add D hD P (depthThreshold c.parameters) c.initialDepth hs
    linarith
  · rw [h0', add_zero] at h
    obtain ⟨p', hp', he⟩ := ((hLam D).1 _ hMp).2.2.1 (by linarith)
    have hp'd := hdom D p' hp'.1 hp'.2.1 hp'.2.2.1 (by linarith [hp'.2.2.2])
    have := (hPc.tubesAreOpenCharts D).2.2.1 hp'd hP he
    rw [← this]; exact hp'

end MonopoleEquations.DepthFunction
