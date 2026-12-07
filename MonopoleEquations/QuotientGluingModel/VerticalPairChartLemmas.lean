import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.VerticalPairFamilies
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma continuousAt_of_isSmoothLocalDiffeomorphAt {φ : ComplexTwoSpace → ComplexTwoSpace} {u : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt φ u) : ContinuousAt φ u :=
  IsLocalDiffeomorphAt.contMDiffAt h |>.continuousAt

lemma relAfterSectors_of_pairGluingSymm {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) (ha : a.2 ∈ g.pieceDomain a.1) (hb : b.2 ∈ g.pieceDomain b.1) :
    g.RelAfterSectors a b :=
  Or.inl (Or.inl (Or.inr ⟨a, b, ⟨ha, rfl⟩, h, ⟨hb, rfl⟩⟩))

lemma relAfterSectors_of_foldGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) (ha : a.2 ∈ g.pieceDomain a.1) (hb : b.2 ∈ g.pieceDomain b.1) :
    g.RelAfterSectors a b :=
  Or.inl (Or.inr ⟨a, b, Or.inl ⟨ha, rfl⟩, h, Or.inl ⟨hb, rfl⟩⟩)

lemma closedPieceMap_eq_pieceMap_of_mem_middleDomain (M : QuotientModel g C X) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) : M.closedPieceMap u = M.pieceMap (.middle, true) u := by
  unfold QuotientModel.closedPieceMap; rw [if_pos hu]

lemma sameQuotient_of_relAfterSectors_middle (M : QuotientModel g C X) {u u' : ComplexTwoSpace} (hu : u ∈ g.middleDomain) (hu' : u' ∈ g.middleDomain) (β : Bool)
    (h : g.RelAfterSectors ((.middle, true), u) ((.middle, β), u')) : M.SameQuotient u u' := by
  have he := (M.isQuotientPresentation.eq_iff_rel (.middle, true) (.middle, β) u hu u' hu').mpr h
  unfold QuotientModel.SameQuotient SameQuotientImage
  rw [closedPieceMap_eq_pieceMap_of_mem_middleDomain M hu, closedPieceMap_eq_pieceMap_of_mem_middleDomain M hu']
  cases β with
  | true => exact Or.inl he.symm
  | false =>
    right
    have h2 := M.involution_pieceMap (.middle, false) u' hu'
    simp only [swapLabel, Bool.not_false] at h2
    rw [← h2, he]

lemma middlePieceAwayFromCorners_subset_setOfLogRadiusGe_zero : g.middlePieceAwayFromCorners ⊆ g.setOfLogRadiusGe 0 := fun _ h => h.1

lemma offFixedPieceAwayFromCorners_subset (M : QuotientModel g C X) : M.offFixedPieceAwayFromCorners ⊆ M.offFixedPiece := fun _ h => ⟨middlePieceAwayFromCorners_subset_setOfLogRadiusGe_zero h.1, h.2⟩

lemma norm_coe_circle (z : Circle) : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2

def toCircle (z : ℂ) (h : ‖z‖ = 1) : Circle := ⟨z, by simp [Submonoid.unitSphere, h]⟩

lemma scaledLogNorm_eq_zero_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : g.scaledLogNorm z = 0 := by simp [GluingData.scaledLogNorm, logNorm, h]

lemma scaledLogNorm_neg (z : ℂ) : g.scaledLogNorm (-z) = g.scaledLogNorm z := by simp [GluingData.scaledLogNorm, logNorm]

lemma scaledLogNorm_conj (z : ℂ) : g.scaledLogNorm (conj z) = g.scaledLogNorm z := by simp [GluingData.scaledLogNorm, logNorm]

lemma coe_phase_of_ne_zero {z : ℂ} (hz : z ≠ 0) : (phase z : ℂ) = z / (‖z‖ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  rw [phase, Circle.coe_exp, eq_div_iff hn, mul_comm]; exact h

lemma coe_phase_mul_ofReal_of_pos {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) : (phase (u * r) : ℂ) = u := by
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hz : u * (r : ℂ) ≠ 0 := mul_ne_zero hu0 (by exact_mod_cast hr.ne')
  rw [coe_phase_of_ne_zero hz]
  have hn : ‖u * (r : ℂ)‖ = r := by
    rw [norm_mul, hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, one_mul]
  rw [hn]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

lemma coe_phase_inv_mul_ofReal_of_pos {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) :
    (phase ((u * r)⁻¹) : ℂ) = u⁻¹ := by
  have h : (u * (r : ℂ))⁻¹ = u⁻¹ * ((r⁻¹ : ℝ) : ℂ) := by rw [mul_inv, Complex.ofReal_inv]
  rw [h]
  exact coe_phase_mul_ofReal_of_pos (by rw [norm_inv, hu, inv_one]) (inv_pos.mpr hr)

lemma inv_conj_of_norm_eq_one {N : ℂ} (hN : ‖N‖ = 1) : (conj N)⁻¹ = N := by
  have h : N * conj N = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hN]; simp
  exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact h)

lemma circle_eq_of_coe_eq {a b : Circle} (h : (a : ℂ) = b) : a = b := Subtype.ext h

lemma forall_fin_three_of {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ j, P j := by
  intro j; fin_cases j
  exacts [h0, h1, h2]

lemma normalizedTubeChart_vertical_fst (p : ComplexTwoSpace) : (g.normalizedTubeChart .vertical p).1 = p.1 * (Real.exp (-g.depth / 2 - neckProfileAtZero p.2) : ℝ) := rfl
lemma normalizedTubeChart_verticalDeck_fst (p : ComplexTwoSpace) : (g.normalizedTubeChart .verticalDeck p).1 = p.1 * (Real.exp (-g.depth / 2 - neckProfileAtZero p.2) : ℝ) := rfl
lemma normalizedTubeChart_verticalInvDeck_fst (p : ComplexTwoSpace) : (g.normalizedTubeChart .verticalInvDeck p).1 = (-(p.1 * (Real.exp (-g.depth / 2 - neckProfileAtInfinity p.2) : ℝ)))⁻¹ := rfl
lemma normalizedTubeChart_verticalInv_fst (p : ComplexTwoSpace) : (g.normalizedTubeChart .verticalInv p).1 = (-(p.1 * (Real.exp (-g.depth / 2 - neckProfileAtZero p.2) : ℝ)))⁻¹ := rfl

def IsVertical (D : TubeFace) : Prop := D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv ∨ D = .verticalInvDeck

lemma neighborLogRadius_zero_nonneg {D : TubeFace} (hD : IsVertical D) (j : Fin 3) {e : ℝ} (he : 0 ≤ e) : 0 ≤ neighborLogRadius D j 0 e := by
  rcases hD with rfl | rfl | rfl | rfl <;> fin_cases j <;> simp [neighborLogRadius] <;> linarith

lemma neighborLogRadius_zero_pos {D : TubeFace} (hD : IsVertical D) (j : Fin 3) {e : ℝ} (he : 0 < e) : 0 < neighborLogRadius D j 0 e := by
  rcases hD with rfl | rfl | rfl | rfl <;> fin_cases j <;> simp [neighborLogRadius] <;> linarith

lemma cutLevel_nonneg {D : TubeFace} (hD : IsVertical D) (j : Fin 3) : 0 ≤ cutLevel D j := by
  rcases hD with rfl | rfl | rfl | rfl <;> fin_cases j <;> simp [cutLevel]

lemma transitionAtZero_one_sub_inv {w : ℂ} (hw : w ≠ 0) : transitionAtZero (1 - w⁻¹) = localCoordAtOne w := by
  unfold transitionAtZero localCoordAtOne
  by_cases h : w + 1 = 0
  · have : w = -1 := by linear_combination h
    subst this; norm_num
  · have h2 : (2 : ℂ) - (1 - w⁻¹) = (w + 1) / w := by field_simp; ring
    rw [h2]; field_simp; try ring

lemma localCoordAtOne_one_sub_inv {w : ℂ} (hw : w ≠ 0) : localCoordAtOne (1 - w⁻¹) = -transitionAtInfinity w := by
  unfold transitionAtInfinity localCoordAtOne
  by_cases h : 2 * w - 1 = 0
  · have : w = 1 / 2 := by linear_combination h / 2
    subst this; norm_num
  · have h2 : (1 - w⁻¹) + 1 = (2 * w - 1) / w := by field_simp; ring
    rw [h2]; field_simp; try ring

lemma transitionAtInfinity_one_sub_inv {w : ℂ} (hw : w ≠ 0) : transitionAtInfinity (1 - w⁻¹) = -transitionAtZero w := by
  unfold transitionAtInfinity transitionAtZero
  by_cases h : 2 - w = 0
  · have : w = 2 := by linear_combination -h
    subst this; norm_num
  · have h2 : 2 * (1 - w⁻¹) - 1 = (w - 2) / w := by field_simp; ring
    have h3 : w - 2 ≠ 0 := fun h' => h (by linear_combination -h')
    rw [h2]; field_simp; try ring

lemma transitionAtZero_one_sub_conj (w : ℂ) : transitionAtZero (1 - conj w) = -conj (localCoordAtOne w) := by
  unfold transitionAtZero localCoordAtOne
  simp only [map_div₀, map_mul, map_sub, map_ofNat, map_add, map_one]
  by_cases h : conj w + 1 = 0
  · have h2 : (2 : ℂ) - (1 - conj w) = 0 := by linear_combination h
    rw [h2, h]; simp
  · have h2 : (2 : ℂ) - (1 - conj w) = conj w + 1 := by ring
    rw [h2]; field_simp; try ring

lemma localCoordAtOne_one_sub_conj (w : ℂ) : localCoordAtOne (1 - conj w) = -conj (transitionAtZero w) := by
  unfold transitionAtZero localCoordAtOne
  simp only [map_div₀, map_mul, map_sub, map_ofNat, map_add, map_one]
  by_cases h : 2 - conj w = 0
  · have h2 : (1 - conj w) + 1 = 0 := by linear_combination h
    rw [h2, h]; simp
  · have h2 : (1 - conj w) + 1 = 2 - conj w := by ring
    rw [h2]; field_simp; try ring

lemma transitionAtInfinity_one_sub_conj (w : ℂ) : transitionAtInfinity (1 - conj w) = -conj (transitionAtInfinity w) := by
  unfold transitionAtInfinity
  simp only [map_div₀, map_mul, map_sub, map_ofNat, map_one]
  by_cases h : 2 * conj w - 1 = 0
  · have h2 : 2 * (1 - conj w) - 1 = 0 - (2 * conj w - 1) := by ring
    rw [h2, h]; simp
  · have h2 : 2 * (1 - conj w) - 1 = -(2 * conj w - 1) := by ring
    rw [h2]; field_simp; try ring

lemma neighborOffset_vertical_one_sub_inv_nonneg {w : ℂ} (hw : w ≠ 0) (h : ∀ j, 0 ≤ g.neighborOffset .verticalInvDeck j w) : ∀ j, 0 ≤ g.neighborOffset .vertical j (1 - w⁻¹) := by
  have h0 : 0 ≤ g.scaledLogNorm (transitionAtZero w) + 3000 := h 0
  have h1 : 0 ≤ g.scaledLogNorm (transitionAtInfinity w) + 2000 / 3 := h 1
  have h2 : 0 ≤ g.scaledLogNorm (localCoordAtOne w) + 2000 / 3 := h 2
  refine forall_fin_three_of ?_ ?_ ?_
  · show 0 ≤ g.scaledLogNorm (transitionAtZero (1 - w⁻¹)) + 2000 / 3
    rw [transitionAtZero_one_sub_inv hw]; exact h2
  · show 0 ≤ g.scaledLogNorm (transitionAtInfinity (1 - w⁻¹)) + 3000
    rw [transitionAtInfinity_one_sub_inv hw, scaledLogNorm_neg]; exact h0
  · show 0 ≤ g.scaledLogNorm (localCoordAtOne (1 - w⁻¹)) + 2000 / 3
    rw [localCoordAtOne_one_sub_inv hw, scaledLogNorm_neg]; exact h1

lemma neighborOffset_one_sub_conj_nonneg {D : TubeFace} (hD : D = .verticalDeck ∨ D = .verticalInv) (w : ℂ) (h : ∀ j, 0 ≤ g.neighborOffset D j w) :
    ∀ j, 0 ≤ g.neighborOffset D j (1 - conj w) := by
  rcases hD with rfl | rfl
  · have h0 : 0 ≤ g.scaledLogNorm (transitionAtZero w) + 2000 / 3 := h 0
    have h1 : 0 ≤ g.scaledLogNorm (transitionAtInfinity w) + 1000 := h 1
    have h2 : 0 ≤ g.scaledLogNorm (localCoordAtOne w) + 2000 / 3 := h 2
    refine forall_fin_three_of ?_ ?_ ?_
    · show 0 ≤ g.scaledLogNorm (transitionAtZero (1 - conj w)) + 2000 / 3
      rw [transitionAtZero_one_sub_conj, scaledLogNorm_neg, scaledLogNorm_conj]; exact h2
    · show 0 ≤ g.scaledLogNorm (transitionAtInfinity (1 - conj w)) + 1000
      rw [transitionAtInfinity_one_sub_conj, scaledLogNorm_neg, scaledLogNorm_conj]; exact h1
    · show 0 ≤ g.scaledLogNorm (localCoordAtOne (1 - conj w)) + 2000 / 3
      rw [localCoordAtOne_one_sub_conj, scaledLogNorm_neg, scaledLogNorm_conj]; exact h0
  · have h0 : 0 ≤ g.scaledLogNorm (transitionAtZero w) + 2000 / 3 := h 0
    have h1 : 0 ≤ g.scaledLogNorm (transitionAtInfinity w) + 1000 := h 1
    have h2 : 0 ≤ g.scaledLogNorm (localCoordAtOne w) + 2000 / 3 := h 2
    refine forall_fin_three_of ?_ ?_ ?_
    · show 0 ≤ g.scaledLogNorm (transitionAtZero (1 - conj w)) + 2000 / 3
      rw [transitionAtZero_one_sub_conj, scaledLogNorm_neg, scaledLogNorm_conj]; exact h2
    · show 0 ≤ g.scaledLogNorm (transitionAtInfinity (1 - conj w)) + 1000
      rw [transitionAtInfinity_one_sub_conj, scaledLogNorm_neg, scaledLogNorm_conj]; exact h1
    · show 0 ≤ g.scaledLogNorm (localCoordAtOne (1 - conj w)) + 2000 / 3
      rw [localCoordAtOne_one_sub_conj, scaledLogNorm_neg, scaledLogNorm_conj]; exact h0

end MonopoleEquations.VerticalPairFamilies
