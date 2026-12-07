import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FaceTubeGluing
open MonopoleEquations.BubbleGluing

lemma logNorm_neg (z : ℂ) : logNorm (-z) = logNorm z := by simp [logNorm]
lemma logNorm_conj (z : ℂ) : logNorm (conj z) = logNorm z := by simp [logNorm]

lemma transitionAtInfinity_one_sub (f : ℂ) : transitionAtInfinity (1 - f) = -transitionAtInfinity f := by
  unfold transitionAtInfinity
  rw [show 2 * (1 - f) - 1 = -(2 * f - 1) by ring, div_neg]
lemma transitionAtInfinity_conj (f : ℂ) : transitionAtInfinity (conj f) = conj (transitionAtInfinity f) := by simp [transitionAtInfinity, map_ofNat]
lemma transitionAtInfinity_one_sub_conj (f : ℂ) : transitionAtInfinity (1 - conj f) = -conj (transitionAtInfinity f) := by rw [transitionAtInfinity_one_sub, transitionAtInfinity_conj]

lemma eq_of_transitionAtInfinity_eq {a b : ℂ} (h : transitionAtInfinity a = transitionAtInfinity b) : a = b := by
  unfold transitionAtInfinity at h
  by_cases ha : 2 * a - 1 = 0
  · by_cases hb : 2 * b - 1 = 0
    · linear_combination (ha - hb) / 2
    · rw [ha, div_zero] at h
      exact absurd h.symm (div_ne_zero two_ne_zero hb)
  · by_cases hb : 2 * b - 1 = 0
    · rw [hb, div_zero] at h
      exact absurd h (div_ne_zero two_ne_zero ha)
    · rw [div_eq_div_iff ha hb] at h
      linear_combination (-h) / 4

lemma localCoordAtOne_conj (w : ℂ) : localCoordAtOne (conj w) = conj (localCoordAtOne w) := by simp [localCoordAtOne, map_ofNat]

lemma localCoordAtOne_inv_conj {w : ℂ} (h : w ≠ 0) : localCoordAtOne (conj w)⁻¹ = -conj (localCoordAtOne w) := by
  have h1 : conj w ≠ 0 := by simpa using h
  simp only [localCoordAtOne, map_div₀, map_mul, map_sub, map_add, map_one, map_ofNat]
  generalize conj w = g at h1
  by_cases h2 : g + 1 = 0
  · have : g = -1 := by linear_combination h2
    subst this; simp
  · have h3 : 1 + g ≠ 0 := by rwa [add_comm]
    field_simp
    ring

lemma eq_of_localCoordAtOne_eq {a b : ℂ} (h0 : localCoordAtOne a ≠ 0) (h : localCoordAtOne a = localCoordAtOne b) : a = b := by
  unfold localCoordAtOne at h h0
  have ha : a + 1 ≠ 0 := by intro e; apply h0; rw [e, div_zero]
  have hb : b + 1 ≠ 0 := by intro e; apply h0; rw [h, e, div_zero]
  rw [div_eq_div_iff ha hb] at h
  linear_combination h / 4

lemma norm_sub_one_lt_of_norm_localCoordAtOne_lt {w : ℂ} (h0 : localCoordAtOne w ≠ 0) (h : ‖localCoordAtOne w‖ < 1 / 400) : ‖w - 1‖ < 1 / 4 := by
  have h2 : w + 1 ≠ 0 := by intro h2; apply h0; simp [localCoordAtOne, h2]
  have e : 2 * (w - 1) = localCoordAtOne w * ((w - 1) + 2) := by unfold localCoordAtOne; field_simp; ring
  have e1 := congrArg norm e
  rw [norm_mul, norm_mul] at e1
  have e2 : ‖(w - 1) + 2‖ ≤ ‖w - 1‖ + 2 := by simpa using norm_add_le (w - 1) 2
  have e3 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [e3] at e1
  have := norm_nonneg (localCoordAtOne w)
  have := norm_nonneg (w - 1)
  nlinarith

variable {g : GluingData}

lemma heightUnit_pos (P : g.CutoffProfileProperties) : 0 < g.heightUnit := by
  unfold GluingData.heightUnit; linarith [P.depth_ge]

lemma scaledLogNorm_neg (z : ℂ) : g.scaledLogNorm (-z) = g.scaledLogNorm z := by simp [GluingData.scaledLogNorm, logNorm_neg]
lemma scaledLogNorm_conj (z : ℂ) : g.scaledLogNorm (conj z) = g.scaledLogNorm z := by simp [GluingData.scaledLogNorm, logNorm_conj]

lemma scaledLogNorm_expNegDepth_mul (P : g.CutoffProfileProperties) {w : ℂ} (hw : w ≠ 0) : g.scaledLogNorm ((g.expNegDepth : ℂ) * w) = g.scaledLogNorm w - 1000 := by
  have hL : 0 < g.depth := by linarith [P.depth_ge]
  unfold GluingData.scaledLogNorm logNorm GluingData.expNegDepth GluingData.heightUnit
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 hw), Real.log_exp]
  field_simp
  ring

lemma ne_zero_and_norm_lt_of_scaledLogNorm_lt (P : g.CutoffProfileProperties) {z : ℂ} (h : g.scaledLogNorm z < -999) : z ≠ 0 ∧ ‖z‖ < 1 / 400 := by
  have r0 := heightUnit_pos P
  have hL := P.depth_ge
  have h1 : logNorm z < -999 * g.heightUnit := by unfold GluingData.scaledLogNorm at h; rwa [div_lt_iff₀ r0] at h
  have h2 : g.heightUnit ≥ 100 := by unfold GluingData.heightUnit; linarith
  have hz : z ≠ 0 := by
    rintro rfl; simp [logNorm] at h1; nlinarith
  refine ⟨hz, ?_⟩
  have h3 : logNorm z < -400 := by nlinarith
  have h4 : ‖z‖ = Real.exp (logNorm z) := (Real.exp_log (norm_pos_iff.2 hz)).symm
  rw [h4]
  have h5 : Real.exp (logNorm z) < Real.exp (-400) := Real.exp_lt_exp.2 h3
  have h6 : 401 ≤ Real.exp 400 := by linarith [Real.add_one_le_exp (400 : ℝ)]
  rw [Real.exp_neg] at h5
  have h7 : (Real.exp 400)⁻¹ ≤ 1 / 401 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h6
  linarith

lemma mem_tubeStrip_of_scaledLogNorm_lt {D : TubeFace} {m m' : ℝ} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D m) (h : g.scaledLogNorm p.1 < m') :
    p ∈ g.tubeStrip D m' := ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, h, hp.2.2.2.2.2⟩

lemma mem_tubeStrip_one_of_mem_middleDomain (M : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hM : g.normalizedTubeChart D p ∈ g.middleDomain)
    (h : g.scaledLogNorm p.1 < 1) : p ∈ g.tubeStrip D 1 :=
  mem_tubeStrip_of_scaledLogNorm_lt ((M.mem_middleDomain_iff_mem_tubeStrip D p (by linarith)).1 ⟨hp, hM⟩) h

lemma mem_normalizedTubeDomain_and_middleDomain_of_mem_tubeStrip (M : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain :=
  (M.mem_middleDomain_iff_mem_tubeStrip D p (by linarith [hp.2.2.2.2.1])).2 (mem_tubeStrip_of_scaledLogNorm_lt hp (by linarith [hp.2.2.2.2.1]))

lemma mem_normalizedTubeDomain_of_mem_tubeStrip (M : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) : p ∈ g.normalizedTubeDomain D :=
  (mem_normalizedTubeDomain_and_middleDomain_of_mem_tubeStrip M hp).1
lemma normalizedTubeChart_mem_middleDomain_of_mem_tubeStrip (M : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) : g.normalizedTubeChart D p ∈ g.middleDomain :=
  (mem_normalizedTubeDomain_and_middleDomain_of_mem_tubeStrip M hp).2

lemma tubeGluing_of_mem_tubeStrip (M : g.MiddleDomainProperties) {D D' : TubeFace} (fl : Bool) {W : ComplexTwoSpace → ComplexTwoSpace → Prop} (l : Bool) {p p' : ComplexTwoSpace}
    (hp : p ∈ g.tubeStrip D 1) (hp' : p' ∈ g.tubeStrip D' 1) (hW : W p p') :
    g.TubeGluing D D' fl W ((.middle, l), g.normalizedTubeChart D p) ((.middle, xor l fl), g.normalizedTubeChart D' p') :=
  ⟨rfl, rfl, rfl, normalizedTubeChart_mem_middleDomain_of_mem_tubeStrip M hp, normalizedTubeChart_mem_middleDomain_of_mem_tubeStrip M hp', p, mem_normalizedTubeDomain_of_mem_tubeStrip M hp, p', mem_normalizedTubeDomain_of_mem_tubeStrip M hp', rfl, rfl,
    hp.2.2.2.2.1, hW⟩

lemma exists_mem_tubeStrip_of_tubeGluing (M : g.MiddleDomainProperties) {D D' : TubeFace} {fl : Bool} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} {a b : LabeledPiece × ComplexTwoSpace}
    (hW : ∀ p ∈ g.tubeStrip D 1, ∀ p', W p p' → g.scaledLogNorm p'.1 = -g.scaledLogNorm p.1) (h : g.TubeGluing D D' fl W a b) :
    ∃ l, ∃ p ∈ g.tubeStrip D 1, ∃ p' ∈ g.tubeStrip D' 1, W p p' ∧ a = ((.middle, l), g.normalizedTubeChart D p) ∧
      b = ((.middle, xor l fl), g.normalizedTubeChart D' p') := by
  obtain ⟨⟨a1, l⟩, u⟩ := a
  obtain ⟨⟨b1, l'⟩, v⟩ := b
  obtain ⟨h1, h2, h3, h4, h5, p, hp, p', hp', h6, h7, h8, h9⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7
  subst h1 h2 h3 h6 h7
  have s1 := mem_tubeStrip_one_of_mem_middleDomain M hp h4 h8
  have e := hW p s1 p' h9
  have := s1.2.2.2.1
  exact ⟨l, p, s1, p', mem_tubeStrip_one_of_mem_middleDomain M hp' h5 (by linarith), h9, rfl, rfl⟩

lemma relAfterWalls_symm {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) : g.RelAfterWalls b a := by
  rcases h with ⟨h1, rfl⟩ | ⟨a', b', ⟨h1, rfl⟩, h2, ⟨h3, rfl⟩⟩
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr ⟨_, _, ⟨h3, rfl⟩, h2.symm, ⟨h1, rfl⟩⟩

lemma relAfterWalls_of_tubeGluing_of_pairGluing {D D' : TubeFace} {fl : Bool} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} {a b : LabeledPiece × ComplexTwoSpace}
    (h : g.TubeGluing D D' fl W a b) (h' : g.PairGluing a b) : g.RelAfterWalls a b := by
  obtain ⟨⟨a1, l⟩, u⟩ := a
  obtain ⟨⟨b1, l'⟩, v⟩ := b
  obtain ⟨h1, h2, -, h4, h5, -⟩ := h
  simp only at h1 h2
  subst h1 h2
  exact Or.inr ⟨_, _, ⟨h4, rfl⟩, Or.inl h', ⟨h5, rfl⟩⟩

lemma relAfterWalls_horizontalGluingMap (M : g.MiddleDomainProperties) (l : Bool) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontal 1)
    (hp' : horizontalGluingMap p ∈ g.tubeStrip .horizontalNegDeck 1) :
    g.RelAfterWalls ((.middle, l), g.normalizedTubeChart .horizontal p) ((.middle, xor l true), g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p)) :=
  have := tubeGluing_of_mem_tubeStrip M true (W := fun p p' => p' = horizontalGluingMap p) l hp hp' rfl
  relAfterWalls_of_tubeGluing_of_pairGluing this (Or.inl this)

lemma relAfterWalls_verticalGluingMap (M : g.MiddleDomainProperties) (l : Bool) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .verticalInvDeck 1)
    (hp' : verticalGluingMap p ∈ g.tubeStrip .vertical 1) :
    g.RelAfterWalls ((.middle, l), g.normalizedTubeChart .verticalInvDeck p) ((.middle, l), g.normalizedTubeChart .vertical (verticalGluingMap p)) := by
  have := tubeGluing_of_mem_tubeStrip M false (W := fun p p' => p' = verticalGluingMap p) l hp hp' rfl
  rw [Bool.xor_false] at this
  exact relAfterWalls_of_tubeGluing_of_pairGluing this (Or.inr this)

lemma relAfterWalls_refl (M : g.MiddleDomainProperties) (l : Bool) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    g.RelAfterWalls ((.middle, l), g.normalizedTubeChart D p) ((.middle, l), g.normalizedTubeChart D p) := Or.inl ⟨normalizedTubeChart_mem_middleDomain_of_mem_tubeStrip M hp, rfl⟩

end MonopoleEquations.FaceTubeGluing
