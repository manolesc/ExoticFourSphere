import MonopoleEquations.CollarDepthCharts.DepthAndGeometricChartDefs

open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section

namespace MonopoleEquations.DeckTranslationRelation
open MonopoleEquations.BubbleGluing

lemma apply_add_int_mul_of_apply_add_eq_add_one (f : ℝ → ℝ) (P : ℝ) (h : ∀ s, f (s + P) = f s + 1) (j : ℤ) (s : ℝ) :
    f (s + j * P) = f s + j := by
  have hn : ∀ n : ℕ, ∀ s, f (s + n * P) = f s + n := by
    intro n; induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [show s + ((n + 1 : ℕ) : ℝ) * P = (s + n * P) + P by push_cast; ring, h, ih]; push_cast; ring
  rcases j with n | n
  · simpa using hn n s
  · have := hn (n + 1) (s + (Int.negSucc n : ℝ) * P)
    rw [show s + (Int.negSucc n : ℝ) * P + ((n + 1 : ℕ) : ℝ) * P = s by
      rw [Int.cast_negSucc]; push_cast; ring] at this
    rw [Int.cast_negSucc] at this ⊢; push_cast at this ⊢; linarith

variable (g : GluingData)

lemma areaCoord_strictMono : StrictMono g.areaCoord := strictMono_of_deriv_pos g.deriv_areaCoord_pos

lemma areaCoord_add_int_mul_depth (j : ℤ) (s : ℝ) : g.areaCoord (s + j * g.depth) = g.areaCoord s + j := apply_add_int_mul_of_apply_add_eq_add_one g.areaCoord g.depth g.areaCoord_add_depth j s

lemma angularTwist_add_int_mul_two_pi (k : ℤ) (θ : ℝ) : g.twists.angularTwist (θ + k * (2 * π)) = g.twists.angularTwist θ + k :=
  apply_add_int_mul_of_apply_add_eq_add_one g.twists.angularTwist (2 * π) g.twists.angularTwist_add_two_pi k θ

lemma torusLattice_re (j k : ℤ) : (g.torusLattice j k).re = j * g.depth := by simp [GluingData.torusLattice]
lemma torusLattice_im (j k : ℤ) : (g.torusLattice j k).im = k * (2 * π) := by simp [GluingData.torusLattice]

variable {g}

lemma isReflection_add_torusLattice {z z' : ℂ} (h : g.IsReflection z z') (j k : ℤ) :
    g.IsReflection (z + g.torusLattice j k) (z' + g.torusLattice (-j - k) k) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp only [add_im, h1, torusLattice_im], ?_⟩
  simp only [add_re, add_im, torusLattice_re, torusLattice_im]
  rw [areaCoord_add_int_mul_depth, areaCoord_add_int_mul_depth, angularTwist_add_int_mul_two_pi, h2]; push_cast; ring

lemma isReflection_symm {z z' : ℂ} (h : g.IsReflection z z') : g.IsReflection z' z := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.symm, ?_⟩
  rw [h1, h2]; ring

lemma isReflection_unique {z z1 z2 : ℂ} (h1 : g.IsReflection z z1) (h2 : g.IsReflection z z2) : z1 = z2 :=
  Complex.ext ((areaCoord_strictMono g).injective (h1.2.trans h2.2.symm)) (h1.1.trans h2.1.symm)

lemma realFourSpaceToComplexPair_complexPairToRealFourSpace (p : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace p) = p := by
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

lemma realFourSpaceToComplexPair_injective {x y : RealFourSpace} (h : realFourSpaceToComplexPair x = realFourSpaceToComplexPair y) : x = y := by
  simp only [realFourSpaceToComplexPair, Prod.mk.injEq, Complex.mk.injEq] at h
  ext i; fin_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2.1
  · exact h.2.2

lemma isDeckRelated_iff {x x' : RealFourSpace} : IsDeckRelated g x x' ↔ ∃ j k m : ℤ,
    (realFourSpaceToComplexPair x').1 = (realFourSpaceToComplexPair x).1 + m * (2 * π * I) ∧ (realFourSpaceToComplexPair x').2 = (realFourSpaceToComplexPair x).2 + g.torusLattice j k := by
  simp only [IsDeckRelated, Prod.ext_iff]

variable (g) in
def IsFoldDeckRelated (x x' : RealFourSpace) : Prop := ∃ j k m : ℤ,
  (realFourSpaceToComplexPair x').1 = -conj (realFourSpaceToComplexPair x).1 + m * (2 * π * I) ∧ g.IsReflection (realFourSpaceToComplexPair x).2 ((realFourSpaceToComplexPair x').2 - g.torusLattice j k)

lemma exists_isFoldRelated_isDeckRelated_iff {x x' : RealFourSpace} : (∃ x'', IsFoldRelated g x x'' ∧ IsDeckRelated g x'' x') ↔ IsFoldDeckRelated g x x' := by
  constructor
  · rintro ⟨x'', ⟨hf1, hf2⟩, hd⟩
    obtain ⟨j, k, m, h1, h2⟩ := isDeckRelated_iff.1 hd
    refine ⟨j, k, m, by rw [h1, hf1], ?_⟩
    rw [h2, add_sub_cancel_right]; exact hf2
  · rintro ⟨j, k, m, h1, h2⟩
    refine ⟨complexPairToRealFourSpace (-conj (realFourSpaceToComplexPair x).1, (realFourSpaceToComplexPair x').2 - g.torusLattice j k), ⟨by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace], by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact h2⟩, ?_⟩
    exact isDeckRelated_iff.2 ⟨j, k, m, by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace, h1], by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; ring⟩

lemma isDeckOrFoldRelated_iff {x x' : RealFourSpace} : IsDeckOrFoldRelated g x x' ↔ IsDeckRelated g x x' ∨ IsFoldDeckRelated g x x' := by
  rw [IsDeckOrFoldRelated, exists_isFoldRelated_isDeckRelated_iff]

lemma isDeckRelated_refl (x : RealFourSpace) : IsDeckRelated g x x := isDeckRelated_iff.2 ⟨0, 0, 0, by simp, by simp [GluingData.torusLattice]⟩

lemma isDeckRelated_symm {x x' : RealFourSpace} (h : IsDeckRelated g x x') : IsDeckRelated g x' x := by
  obtain ⟨j, k, m, h1, h2⟩ := isDeckRelated_iff.1 h
  exact isDeckRelated_iff.2 ⟨-j, -k, -m, by rw [h1]; push_cast; ring,
    by rw [h2]; simp only [GluingData.torusLattice]; push_cast; ring⟩

lemma isDeckRelated_trans {x y w : RealFourSpace} (h : IsDeckRelated g x y) (h' : IsDeckRelated g y w) : IsDeckRelated g x w := by
  obtain ⟨j, k, m, h1, h2⟩ := isDeckRelated_iff.1 h
  obtain ⟨j', k', m', h1', h2'⟩ := isDeckRelated_iff.1 h'
  exact isDeckRelated_iff.2 ⟨j + j', k + k', m + m', by rw [h1', h1]; push_cast; ring,
    by rw [h2', h2]; simp only [GluingData.torusLattice]; push_cast; ring⟩

lemma isReflection_congr {a b a' b' : ℂ} (h : g.IsReflection a b) (ha : a = a') (hb : b = b') : g.IsReflection a' b' := by
  subst ha hb; exact h

lemma isFoldDeckRelated_symm {x x' : RealFourSpace} (h : IsFoldDeckRelated g x x') : IsFoldDeckRelated g x' x := by
  obtain ⟨j, k, m, h1, h2⟩ := h
  refine ⟨j + k, -k, -m, ?_, ?_⟩
  · rw [h1]; apply Complex.ext <;> simp <;> ring
  · have := isReflection_add_torusLattice (isReflection_symm h2) j k
    refine isReflection_congr this (by ring) ?_
    simp only [GluingData.torusLattice]; push_cast; ring

lemma isDeckRelated_trans_isFoldDeckRelated {x y w : RealFourSpace} (h : IsDeckRelated g x y) (h' : IsFoldDeckRelated g y w) : IsFoldDeckRelated g x w := by
  obtain ⟨j, k, m, h1, h2⟩ := isDeckRelated_iff.1 h
  obtain ⟨j', k', m', h1', h2'⟩ := h'
  refine ⟨j' - j - k, k' + k, m + m', ?_, ?_⟩
  · rw [h1', h1]; apply Complex.ext <;> simp <;> ring
  · rw [h2] at h2'
    have := isReflection_add_torusLattice h2' (-j) (-k)
    refine isReflection_congr this ?_ ?_ <;> simp only [GluingData.torusLattice] <;> push_cast <;> ring

lemma isFoldDeckRelated_trans_isDeckRelated {x y w : RealFourSpace} (h : IsFoldDeckRelated g x y) (h' : IsDeckRelated g y w) : IsFoldDeckRelated g x w := by
  obtain ⟨j, k, m, h1, h2⟩ := h
  obtain ⟨j', k', m', h1', h2'⟩ := isDeckRelated_iff.1 h'
  refine ⟨j + j', k + k', m + m', ?_, ?_⟩
  · rw [h1', h1]; push_cast; ring
  · refine isReflection_congr h2 rfl ?_
    rw [h2']; simp only [GluingData.torusLattice]; push_cast; ring

lemma isDeckRelated_of_isFoldDeckRelated_of_isFoldDeckRelated {x y w : RealFourSpace} (h : IsFoldDeckRelated g x y) (h' : IsFoldDeckRelated g y w) : IsDeckRelated g x w := by
  obtain ⟨j, k, m, h1, h2⟩ := h
  obtain ⟨j', k', m', h1', h2'⟩ := h'
  have e1 := isReflection_add_torusLattice (isReflection_symm h2) j k
  rw [sub_add_cancel] at e1
  have e2 := isReflection_unique h2' e1
  refine isDeckRelated_iff.2 ⟨j' - j - k, k' + k, m + m', ?_, ?_⟩
  · rw [h1', h1]; apply Complex.ext <;> simp <;> ring
  · rw [sub_eq_iff_eq_add.1 e2]; simp only [GluingData.torusLattice]; push_cast; ring

lemma isDeckOrFoldRelated_refl (x : RealFourSpace) : IsDeckOrFoldRelated g x x := Or.inl (isDeckRelated_refl x)

lemma isDeckOrFoldRelated_symm {x x' : RealFourSpace} (h : IsDeckOrFoldRelated g x x') : IsDeckOrFoldRelated g x' x := by
  rcases isDeckOrFoldRelated_iff.1 h with h | h
  · exact isDeckOrFoldRelated_iff.2 (Or.inl (isDeckRelated_symm h))
  · exact isDeckOrFoldRelated_iff.2 (Or.inr (isFoldDeckRelated_symm h))

lemma isDeckOrFoldRelated_trans {x y w : RealFourSpace} (h : IsDeckOrFoldRelated g x y) (h' : IsDeckOrFoldRelated g y w) : IsDeckOrFoldRelated g x w := by
  rcases isDeckOrFoldRelated_iff.1 h with h | h <;> rcases isDeckOrFoldRelated_iff.1 h' with h' | h'
  · exact Or.inl (isDeckRelated_trans h h')
  · exact isDeckOrFoldRelated_iff.2 (Or.inr (isDeckRelated_trans_isFoldDeckRelated h h'))
  · exact isDeckOrFoldRelated_iff.2 (Or.inr (isFoldDeckRelated_trans_isDeckRelated h h'))
  · exact Or.inl (isDeckRelated_of_isFoldDeckRelated_of_isFoldDeckRelated h h')

lemma add_torusLattice_mem_cuspComplementBoundedLog {z : ℂ} {j k : ℤ} (hz : z ∈ g.cuspComplementBoundedLog) (hz' : z + g.torusLattice j k ∈ g.cuspComplement) : z + g.torusLattice j k ∈ g.cuspComplementBoundedLog := by
  refine ⟨hz', fun j' k' h => ?_⟩
  have e : z + g.torusLattice j k - g.torusLattice j' k' = z - g.torusLattice (j' - j) (k' - k) := by
    simp only [GluingData.torusLattice]; push_cast; ring
  rw [e] at h ⊢; exact hz.2 _ _ h

lemma localCoordAtOne_inv_conj_cexp (w : ℂ) : localCoordAtOne (conj (cexp w))⁻¹ = -conj (localCoordAtOne (cexp w)) := by
  have e0 : conj (cexp w) ≠ 0 := by simp [Complex.exp_ne_zero]
  simp only [localCoordAtOne, map_div₀, map_mul, map_sub, map_add, map_one, map_ofNat]
  set f := conj (cexp w)
  by_cases h1 : f + 1 = 0
  · have : f = -1 := by linear_combination h1
    rw [this]; norm_num
  · have h2 : f⁻¹ + 1 ≠ 0 := by
      intro h; apply h1; field_simp at h; linear_combination h
    have h3 : 1 + f ≠ 0 := by rwa [add_comm]
    field_simp; ring

lemma normalizedBaseCoord_neg_conj (w : ℂ) : g.normalizedBaseCoord (-conj w) = (conj (g.normalizedBaseCoord w))⁻¹ := by
  have he : cexp (-conj w) = (conj (cexp w))⁻¹ := by rw [Complex.exp_neg, ← Complex.exp_conj]
  simp only [GluingData.normalizedBaseCoord, he, localCoordAtOne_inv_conj_cexp, GluingData.horizontalNegBaseCoord]
  set ζ := localCoordAtOne (cexp w)
  simp only [map_div₀, map_sub, map_add, map_mul, map_ofNat, map_pow, Complex.conj_ofReal,
    Complex.conj_conj, map_neg, inv_div]
  rw [show 2 * -ζ - (g.expNegDepth : ℂ) ^ 2 = -(2 * ζ + (g.expNegDepth : ℂ) ^ 2) by ring,
    show 2 * -ζ + (g.expNegDepth : ℂ) ^ 2 = -(2 * ζ - (g.expNegDepth : ℂ) ^ 2) by ring, neg_div_neg_eq]

lemma scaledLogNorm_inv_conj (u : ℂ) : g.scaledLogNorm (conj u)⁻¹ = -g.scaledLogNorm u := by
  simp [GluingData.scaledLogNorm, logNorm, Real.log_inv, neg_div]

lemma sub_torusLattice_eq_neg_conj_of_isReflection {z z' : ℂ} (h : g.IsReflection z z') {j k : ℤ} (hw : ‖z' - g.torusLattice j k‖ < 1) :
    z - g.torusLattice (-j - k) k = -conj (z' - g.torusLattice j k) := by
  obtain ⟨h1, h2⟩ := h
  set w := z' - g.torusLattice j k with hw'
  have hre : |w.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm w) hw
  have him : |w.im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm w) hw
  have ez' : z' = w + g.torusLattice j k := by rw [hw']; ring
  have hg : g.twists.angularTwist z.im = k := by
    rw [← h1, ez', add_im, torusLattice_im, angularTwist_add_int_mul_two_pi, g.twists.angularTwist_eq_zero]
    · simp
    · have := Real.pi_gt_three; linarith [(abs_lt.1 him).1]
    · linarith [(abs_lt.1 him).2]
  have hS : g.areaCoord z.re = g.areaCoord (-w.re + ((-j - k : ℤ) : ℝ) * g.depth) := by
    rw [areaCoord_add_int_mul_depth, g.areaCoord_neg]
    have := h2; rw [ez', add_re, torusLattice_re, areaCoord_add_int_mul_depth, hg] at this; push_cast; linarith
  have hz : z.re = -w.re + ((-j - k : ℤ) : ℝ) * g.depth := (areaCoord_strictMono g).injective hS
  apply Complex.ext
  · simp only [sub_re, neg_re, conj_re, torusLattice_re, hz]; ring
  · simp only [sub_im, neg_im, conj_im, torusLattice_im, neg_neg]; rw [← h1, ez', add_im, torusLattice_im]; ring

lemma mem_cuspComplementBoundedLog_of_isReflection {z z' : ℂ} (hz : z ∈ g.cuspComplementBoundedLog) (h : g.IsReflection z z') (hz' : z' ∈ g.cuspComplement) : z' ∈ g.cuspComplementBoundedLog := by
  refine ⟨hz', fun j k hw => ?_⟩
  have e := sub_torusLattice_eq_neg_conj_of_isReflection h hw
  have hn : ‖z - g.torusLattice (-j - k) k‖ < 1 := by rw [e, norm_neg, Complex.norm_conj]; exact hw
  have := hz.2 _ _ hn
  rwa [e, normalizedBaseCoord_neg_conj, scaledLogNorm_inv_conj, abs_neg] at this

lemma exists_torusLattice_of_isDeckOrFoldRelated {x x' : RealFourSpace} (h : IsDeckOrFoldRelated g x x') : ∃ j k : ℤ,
    (secondComplexCoordinate x' = secondComplexCoordinate x + g.torusLattice j k ∧ x' 0 = x 0) ∨ (g.IsReflection (secondComplexCoordinate x) (secondComplexCoordinate x' - g.torusLattice j k) ∧ x' 0 = -x 0) := by
  rcases isDeckOrFoldRelated_iff.1 h with h | ⟨j, k, m, h1, h2⟩
  · obtain ⟨j, k, m, h1, h2⟩ := isDeckRelated_iff.1 h
    refine ⟨j, k, Or.inl ⟨h2, ?_⟩⟩
    have := congrArg Complex.re h1; simpa [realFourSpaceToComplexPair] using this
  · refine ⟨j, k, Or.inr ⟨h2, ?_⟩⟩
    have := congrArg Complex.re h1; simpa [realFourSpaceToComplexPair] using this

theorem isDeckOrFoldRelated_invariants_of_isAdmissibleBaseDepth {c : ConstantChoice} {be : ℂ → ℝ} (hbe : IsAdmissibleBaseDepth c g be) : ∀ x ∈ chartCuspComplement g, ∀ x', IsDeckOrFoldRelated g x x' →
    x' ∈ chartCuspComplement g ∧ IsDeckOrFoldRelated g x' x ∧ |x' 0| = |x 0| ∧ be (secondComplexCoordinate x') = be (secondComplexCoordinate x) ∧
      (secondComplexCoordinate x ∈ g.cuspComplementBoundedLog → secondComplexCoordinate x' ∈ g.cuspComplementBoundedLog) ∧ ∀ x'', IsDeckOrFoldRelated g x' x'' → IsDeckOrFoldRelated g x x'' := by
  intro x hx x' h
  have hx' : secondComplexCoordinate x ∈ g.cuspComplement := hx
  obtain ⟨j, k, (⟨e, e0⟩ | ⟨hR, e0⟩)⟩ := exists_torusLattice_of_isDeckOrFoldRelated h
  · obtain ⟨m1, m2⟩ := hbe.add_torusLattice j k _ hx'
    refine ⟨show secondComplexCoordinate x' ∈ g.cuspComplement by rw [e]; exact m1, isDeckOrFoldRelated_symm h, by rw [e0], by rw [e, m2],
      fun h' => by rw [e]; exact add_torusLattice_mem_cuspComplementBoundedLog h' m1, fun x'' h' => isDeckOrFoldRelated_trans h h'⟩
  · obtain ⟨r1, r2⟩ := hbe.reflection_invariant _ hx' _ hR
    obtain ⟨m1, m2⟩ := hbe.add_torusLattice j k _ r1
    rw [sub_add_cancel] at m1 m2
    refine ⟨show secondComplexCoordinate x' ∈ g.cuspComplement from m1, isDeckOrFoldRelated_symm h, by rw [e0, abs_neg], by rw [m2, r2],
      fun h' => ?_, fun x'' h' => isDeckOrFoldRelated_trans h h'⟩
    have := add_torusLattice_mem_cuspComplementBoundedLog (j := j) (k := k) (mem_cuspComplementBoundedLog_of_isReflection h' hR r1) (by rw [sub_add_cancel]; exact m1)
    rwa [sub_add_cancel] at this

end MonopoleEquations.DeckTranslationRelation
