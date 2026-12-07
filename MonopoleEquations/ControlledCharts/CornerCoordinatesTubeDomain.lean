import MonopoleEquations.ControlledCharts.NeighborCornerSwap
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerCoordinateChanges
open MonopoleEquations MonopoleEquations.BubbleGluing

def identityCornerChange (z : ComplexTwoSpace) : ComplexTwoSpace := (z.1, z.2)
def productInvCornerChange (z : ComplexTwoSpace) : ComplexTwoSpace := (z.1 * z.2, z.2⁻¹)
theorem cornerCoordinates_zero_eq_identityCornerChange_of_not_isVertical (D : TubeFace) (h : isVertical D = false) : cornerCoordinates D 0 = identityCornerChange := by funext z; simp [cornerCoordinates, h, identityCornerChange]
theorem cornerCoordinates_one_eq_productInvCornerChange_of_not_isVertical (D : TubeFace) (h : isVertical D = false) : cornerCoordinates D 1 = productInvCornerChange := by funext z; simp [cornerCoordinates, h, productInvCornerChange]

theorem tubeRadius_pos (k : Parameters) : 0 < tubeRadius k := Real.exp_pos _

theorem eventually_norm_fst_lt_and_norm_snd_lt (a : ℝ) (ha : 0 < a) : ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), ‖z.1‖ < a ∧ ‖z.2‖ < a := by
  have h1 : ContinuousAt (fun z : ComplexTwoSpace => ‖z.1‖) 0 := continuous_fst.norm.continuousAt
  have h2 : ContinuousAt (fun z : ComplexTwoSpace => ‖z.2‖) 0 := continuous_snd.norm.continuousAt
  exact (h1.eventually (gt_mem_nhds (by simpa using ha))).and (h2.eventually (gt_mem_nhds (by simpa using ha)))

theorem localCoordAtOne_quadraticCoordChange_snd (z : ComplexTwoSpace) (h3 : 2 + z.2 ^ 2 ≠ 0) : localCoordAtOne (quadraticCoordChange z).2 = -z.2 ^ 2 := by
  simp only [localCoordAtOne, quadraticCoordChange]
  have : (2 - z.2 ^ 2) / (2 + z.2 ^ 2) + 1 = 4 / (2 + z.2 ^ 2) := by field_simp; ring
  rw [this]; field_simp; ring

theorem localCoordAtOne_fractionalLinearCoordChange_snd (z : ComplexTwoSpace) (h2 : 2 - z.2 ≠ 0) : localCoordAtOne (fractionalLinearCoordChange z).2 = z.2 := by
  simp only [localCoordAtOne, fractionalLinearCoordChange]
  have : (2 + z.2) / (2 - z.2) + 1 = 4 / (2 - z.2) := by field_simp; ring
  rw [this]; field_simp; ring

theorem eventually_vertical_cornerCoordinates_mem_tubeDomain (k : Parameters) (hc : 0 < k.cutoffRadius) (hc' : k.cutoffRadius < 1 / 4) (j : Fin 3) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 → cornerCoordinates .vertical j z ∈ tubeDomain k .vertical := by
  have hd := tubeRadius_pos k
  have es := eventually_norm_fst_lt_and_norm_snd_lt (min (1 / 2) (tubeRadius k * Real.sqrt k.cutoffRadius)) (lt_min (by norm_num) (by positivity))
  have e3 := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => 2 + z.2) (by fun_prop) (by simp)
  have e4 := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => 2 + z.2 ^ 2) (by fun_prop) (by simp)
  have ef : ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), 1 / 2 < ‖(mobiusCoordChange z).2 - 1‖ := by
    apply eventually_lt_norm_sub_one (f := fun z => (mobiusCoordChange z).2)
    · exact (continuousAt_const.mul continuous_snd.continuousAt).div
        (continuousAt_const.add continuous_snd.continuousAt) (by norm_num)
    · simp [mobiusCoordChange]; norm_num
  have hc2 : ContinuousAt (fun z : ComplexTwoSpace => (quadraticCoordChange z).2) 0 := by
    simp only [quadraticCoordChange]; fun_prop (disch := norm_num)
  have en := eventually_norm_sub_one_lt hc2 (a := k.cutoffRadius) (by simpa [quadraticCoordChange] using hc)
  have es2 := eventually_norm_fst_lt_and_norm_snd_lt (tubeRadius k) hd
  filter_upwards [es, e3, e4, ef, en, es2] with z hs h3 h4 hf hn hs2 hz1 hz2
  have hz2' : ‖z.2‖ < 1 / 2 := lt_of_lt_of_le hs.2 (min_le_left _ _)
  have hz1' : ‖z.1‖ < tubeRadius k * Real.sqrt k.cutoffRadius := lt_of_lt_of_le hs.1 (min_le_right _ _)
  fin_cases j
  · show cornerCoordinates .vertical 0 z ∈ tubeDomain k .vertical
    rw [cornerCoordinates_zero_of_isVertical _ rfl]
    have hw : (mobiusCoordChange z).2 ≠ 0 := by simp only [mobiusCoordChange]; exact div_ne_zero (mul_ne_zero two_ne_zero hz2) h3
    have hchi := cutoffNearOne_eq_zero k hc hc' _ hf
    refine ⟨hz1, ?_, hw, ?_⟩
    · simp only [Parameters.interpolatedNorm, hchi]; simpa [mobiusCoordChange] using hz1'
    · intro e; rw [e] at hf; norm_num at hf
  · show cornerCoordinates .vertical 1 z ∈ tubeDomain k .vertical
    rw [cornerCoordinates_one_of_isVertical _ rfl]
    have hfar := half_lt_norm_inv_add_half_sub_one z.2 hz2' hz2
    have hchi := cutoffNearOne_eq_zero k hc hc' _ hfar
    have hw : (invShiftCoordChange z).2 ≠ 0 := by
      simp only [invShiftCoordChange]; intro e; rw [add_eq_zero_iff_eq_neg] at e
      have : z.2 = -2 := by rw [← inv_inv z.2, e]; norm_num
      rw [this] at hz2'; norm_num at hz2'
    refine ⟨hz1, ?_, hw, ?_⟩
    · simp only [invShiftCoordChange] at hchi ⊢; simp only [Parameters.interpolatedNorm, hchi]; simpa using hz1'
    · intro e; simp only [invShiftCoordChange] at hfar e; rw [e] at hfar; norm_num at hfar
  · show cornerCoordinates .vertical 2 z ∈ tubeDomain k .vertical
    rw [cornerCoordinates_two_of_isVertical _ rfl]
    have hchi := cutoffNearOne_eq_one k hc _ hn
    have hw1 : (quadraticCoordChange z).2 ≠ 1 := by
      simp only [quadraticCoordChange]; rw [Ne, div_eq_one_iff_eq h4]; intro e
      have : z.2 ^ 2 = 0 := by linear_combination (-1/2 : ℂ) * e
      exact hz2 (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
    have hw0 : (quadraticCoordChange z).2 ≠ 0 := by
      intro e; rw [e] at hn; simp at hn; linarith
    refine ⟨mul_ne_zero hz1 hz2, ?_, hw0, hw1⟩
    simp only [Parameters.interpolatedNorm, hchi, localCoordAtOne_quadraticCoordChange_snd z h4]
    simp only [one_mul, sub_self, zero_mul, add_zero, norm_neg, norm_pow, Real.sqrt_sq (norm_nonneg _)]
    simp only [quadraticCoordChange, norm_mul]
    exact mul_lt_mul_of_pos_right hs2.1 (norm_pos_iff.mpr hz2)

theorem eventually_cornerCoordinates_mem_tubeDomain_horizontal (k : Parameters) (hc : 0 < k.cutoffRadius) (hc' : k.cutoffRadius < 1 / 4) (j : Fin 3) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 → cornerCoordinates .horizontal j z ∈ tubeDomain k .horizontal := by
  have hd := tubeRadius_pos k
  have es := eventually_norm_fst_lt_and_norm_snd_lt (min (1 / 2) (tubeRadius k / 2)) (lt_min (by norm_num) (by positivity))
  have hc2 : ContinuousAt (fun z : ComplexTwoSpace => (fractionalLinearCoordChange z).2) 0 := by
    simp only [fractionalLinearCoordChange]; fun_prop (disch := norm_num)
  have en := eventually_norm_sub_one_lt hc2 (a := k.cutoffRadius) (by simpa [fractionalLinearCoordChange] using hc)
  have e2 := eventually_ne_zero_of_continuous (f := fun z : ComplexTwoSpace => 2 - z.2) (by fun_prop) (by simp)
  filter_upwards [es, en, e2] with z hs hn h2 hz1 hz2
  have hz2' : ‖z.2‖ < 1 / 2 := lt_of_lt_of_le hs.2 (min_le_left _ _)
  have hz1' : ‖z.1‖ < tubeRadius k / 2 := lt_of_lt_of_le hs.1 (min_le_right _ _)
  have hz1d : ‖z.1‖ < tubeRadius k := by linarith [norm_nonneg z.1]
  have hne1 : z.2 ≠ 1 := by intro e; rw [e] at hz2'; norm_num at hz2'
  fin_cases j
  · show cornerCoordinates .horizontal 0 z ∈ tubeDomain k .horizontal
    rw [cornerCoordinates_zero_eq_identityCornerChange_of_not_isVertical _ rfl]
    refine ⟨hz1, ?_, hz2, hne1⟩
    simp only [identityCornerChange]; rw [max_eq_left (by linarith)]; linarith
  · show cornerCoordinates .horizontal 1 z ∈ tubeDomain k .horizontal
    rw [cornerCoordinates_one_eq_productInvCornerChange_of_not_isVertical _ rfl]
    have hp : 0 < ‖z.2‖ := norm_pos_iff.mpr hz2
    refine ⟨mul_ne_zero hz1 hz2, ?_, inv_ne_zero hz2, ?_⟩
    · simp only [productInvCornerChange, norm_mul, norm_inv]
      rw [max_eq_right (by rw [le_inv_comm₀ (by norm_num) hp]; linarith)]
      rw [mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]; exact hz1d
    · simp only [productInvCornerChange]; intro e; exact hne1 (inv_eq_one.mp e)
  · show cornerCoordinates .horizontal 2 z ∈ tubeDomain k .horizontal
    rw [cornerCoordinates_two_of_not_isVertical _ rfl]
    have hw0 : (fractionalLinearCoordChange z).2 ≠ 0 := by intro e; rw [e] at hn; simp at hn; linarith
    have hw1 : (fractionalLinearCoordChange z).2 ≠ 1 := by
      simp only [fractionalLinearCoordChange]; rw [Ne, div_eq_one_iff_eq h2]; intro e
      exact hz2 (by linear_combination (1/2 : ℂ) * e)
    refine ⟨hz1, ?_, hw0, hw1⟩
    have hw2 : ‖(fractionalLinearCoordChange z).2‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub' ((fractionalLinearCoordChange z).2) 1
      have h1 : ‖(1 : ℂ)‖ = 1 := by simp
      have : ‖(fractionalLinearCoordChange z).2‖ ≤ 1 + ‖(fractionalLinearCoordChange z).2 - 1‖ := by
        calc ‖(fractionalLinearCoordChange z).2‖ = ‖1 + ((fractionalLinearCoordChange z).2 - 1)‖ := by ring_nf
          _ ≤ ‖(1 : ℂ)‖ + ‖(fractionalLinearCoordChange z).2 - 1‖ := norm_add_le _ _
          _ = 1 + ‖(fractionalLinearCoordChange z).2 - 1‖ := by rw [h1]
      linarith
    calc ‖z.1‖ * max 1 ‖(fractionalLinearCoordChange z).2‖ ≤ ‖z.1‖ * 2 :=
          mul_le_mul_of_nonneg_left (max_le (by norm_num) hw2) (norm_nonneg _)
      _ < tubeRadius k := by linarith

theorem cornerCoordinates_baseFace (D : TubeFace) (j : Fin 3) : cornerCoordinates D j = cornerCoordinates (baseFace D) j := by cases D <;> rfl
theorem tubeDomain_baseFace (k : Parameters) (D : TubeFace) : tubeDomain k D = tubeDomain k (baseFace D) := by cases D <;> rfl
theorem baseFace_eq_vertical_of_isVertical (D : TubeFace) (h : isVertical D = true) : baseFace D = .vertical := by simp [baseFace, h]
theorem baseFace_eq_horizontal_of_not_isVertical (D : TubeFace) (h : isVertical D = false) : baseFace D = .horizontal := by simp [baseFace, h]

theorem eventually_cornerCoordinates_mem_tubeDomain (k : Parameters) (hc : 0 < k.cutoffRadius) (hc' : k.cutoffRadius < 1 / 4) (D : TubeFace) (j : Fin 3) :
    ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), z.1 ≠ 0 → z.2 ≠ 0 → cornerCoordinates D j z ∈ tubeDomain k D := by
  rw [cornerCoordinates_baseFace, tubeDomain_baseFace]
  cases hv : isVertical D
  · rw [baseFace_eq_horizontal_of_not_isVertical D hv]; exact eventually_cornerCoordinates_mem_tubeDomain_horizontal k hc hc' j
  · rw [baseFace_eq_vertical_of_isVertical D hv]; exact eventually_vertical_cornerCoordinates_mem_tubeDomain k hc hc' j

theorem isCornerZeroInfinity_cornerCoordinates_prodSwap (D E : TubeFace) (hD : isVertical D = false) (hE : isVertical E = true) (a : ComplexTwoSpace) (h1 : a.1 ≠ 0) :
    IsCornerZeroInfinity (cornerCoordinates D 0 a) (cornerCoordinates E 1 (prodSwap a)) := by
  rw [cornerCoordinates_zero_eq_identityCornerChange_of_not_isVertical D hD, cornerCoordinates_one_of_isVertical E hE]
  constructor
  · simp only [identityCornerChange, invShiftCoordChange, prodSwap, transitionAtInfinity]; field_simp; ring
  · rfl

theorem isCornerInfinityZero_cornerCoordinates_negSwap_right (D E : TubeFace) (hD : isVertical D = false) (hE : isVertical E = true) (a : ComplexTwoSpace) (h2 : a.2 ≠ 0)
    (h3 : 2 + -a.1 ≠ 0) : IsCornerInfinityZero (cornerCoordinates D 1 a) (cornerCoordinates E 0 (negSwap a)) := by
  rw [cornerCoordinates_one_eq_productInvCornerChange_of_not_isVertical D hD, cornerCoordinates_zero_of_isVertical E hE]
  constructor
  · simp [productInvCornerChange, negSwap, mobiusCoordChange]
  · simp only [productInvCornerChange, mobiusCoordChange, negSwap, transitionAtZero]
    have : 2 - 2 * -a.1 / (2 + -a.1) = 4 / (2 + -a.1) := by field_simp; ring
    rw [this]; field_simp; ring

theorem isCornerInfinityZero_cornerCoordinates_negSwap_left (D E : TubeFace) (hD : isVertical D = false) (hE : isVertical E = true) (a : ComplexTwoSpace) (h1 : a.1 ≠ 0)
    (h3 : 2 + a.2 ≠ 0) : IsCornerInfinityZero (cornerCoordinates D 1 (negSwap a)) (cornerCoordinates E 0 a) := by
  have := isCornerInfinityZero_cornerCoordinates_negSwap_right D E hD hE (negSwap a) (by simpa [negSwap] using h1) (by simpa [negSwap] using h3)
  have e : negSwap (negSwap a) = a := by simp [negSwap]
  rwa [e] at this

theorem isCornerIndexTwo_cornerCoordinates_prodSwap (k : Parameters) (D E : TubeFace) (hD : isVertical D = true) (hE : isVertical E = true) (a : ComplexTwoSpace)
    (hn1 : ‖(cornerCoordinates D 2 a).2 - 1‖ < k.cutoffRadius) (hn2 : ‖(cornerCoordinates E 2 (prodSwap a)).2 - 1‖ < k.cutoffRadius) (h4 : 2 + a.2 ^ 2 ≠ 0)
    (h4' : 2 + a.1 ^ 2 ≠ 0) : IsCornerIndexTwo k (cornerCoordinates D 2 a) (cornerCoordinates E 2 (prodSwap a)) := by
  rw [cornerCoordinates_two_of_isVertical D hD, cornerCoordinates_two_of_isVertical E hE] at *
  refine ⟨hn1, hn2, ?_, ?_⟩
  · simp only [quadraticCoordChange, prodSwap]; ring
  · rw [localCoordAtOne_quadraticCoordChange_snd a h4, localCoordAtOne_quadraticCoordChange_snd (prodSwap a) (by simpa [prodSwap] using h4')]; simp only [quadraticCoordChange, prodSwap]; ring

theorem isNodeCorner_cornerCoordinates_negSwap_right (k : Parameters) (D E : TubeFace) (hD : isVertical D = false) (hE : isVertical E = false) (a : ComplexTwoSpace)
    (hn1 : ‖(cornerCoordinates D 2 a).2 - 1‖ < k.cutoffRadius) (hn2 : ‖(cornerCoordinates E 2 (negSwap a)).2 - 1‖ < k.cutoffRadius) (h2 : 2 - a.2 ≠ 0)
    (h5 : 2 + a.1 ≠ 0) : IsNodeCorner k (cornerCoordinates D 2 a) (cornerCoordinates E 2 (negSwap a)) := by
  rw [cornerCoordinates_two_of_not_isVertical D hD, cornerCoordinates_two_of_not_isVertical E hE] at *
  refine ⟨hn1, hn2, ?_, ?_⟩
  · rw [localCoordAtOne_fractionalLinearCoordChange_snd (negSwap a) (by simpa [negSwap, sub_eq_add_neg, add_comm] using h5)]; simp [fractionalLinearCoordChange, negSwap]
  · rw [localCoordAtOne_fractionalLinearCoordChange_snd a h2]; simp [fractionalLinearCoordChange, negSwap]

theorem isNodeCorner_cornerCoordinates_negSwap_left (k : Parameters) (D E : TubeFace) (hD : isVertical D = false) (hE : isVertical E = false) (a : ComplexTwoSpace)
    (hn1 : ‖(cornerCoordinates D 2 (negSwap a)).2 - 1‖ < k.cutoffRadius) (hn2 : ‖(cornerCoordinates E 2 a).2 - 1‖ < k.cutoffRadius) (h2 : 2 + a.1 ≠ 0)
    (h5 : 2 - a.2 ≠ 0) : IsNodeCorner k (cornerCoordinates D 2 (negSwap a)) (cornerCoordinates E 2 a) := by
  have e : negSwap (negSwap a) = a := by simp [negSwap]
  have := isNodeCorner_cornerCoordinates_negSwap_right k D E hD hE (negSwap a) hn1 (by rwa [e]) (by simpa [negSwap, sub_eq_add_neg, add_comm] using h2)
    (by simpa [negSwap, sub_eq_add_neg, add_comm] using h5)
  rwa [e] at this

theorem isCornerGluing_cornerCoordinates_neighborFace (k : Parameters) (D : TubeFace) (j : Fin 3) (z : ComplexTwoSpace) (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0)
    (h3 : 2 - z.1 ≠ 0) (h4 : 2 - z.2 ≠ 0) (h5 : 2 + z.1 ≠ 0) (h6 : 2 + z.2 ≠ 0)
    (h7 : 2 + z.1 ^ 2 ≠ 0) (h8 : 2 + z.2 ^ 2 ≠ 0)
    (hn : j = 2 → ‖(cornerCoordinates D j z).2 - 1‖ < k.cutoffRadius ∧ ‖(cornerCoordinates (neighborFace D j) (neighborCornerIndex j) (neighborCornerCoordMap (isVertical D) j z)).2 - 1‖ < k.cutoffRadius) :
    IsCornerGluing k D (neighborFace D j) (cornerCoordinates D j z) (cornerCoordinates (neighborFace D j) (neighborCornerIndex j) (neighborCornerCoordMap (isVertical D) j z)) ∨
      IsCornerGluing k (neighborFace D j) D (cornerCoordinates (neighborFace D j) (neighborCornerIndex j) (neighborCornerCoordMap (isVertical D) j z)) (cornerCoordinates D j z) := by
  have h3' : 2 + -z.1 ≠ 0 := by rwa [← sub_eq_add_neg]
  cases D <;> fin_cases j
  · exact Or.inr (isCornerInfinityZero_cornerCoordinates_negSwap_left _ _ rfl rfl z h1 h6)
  · exact Or.inr (isCornerZeroInfinity_cornerCoordinates_prodSwap _ _ rfl rfl (prodSwap z) h2)
  · exact Or.inl (isCornerIndexTwo_cornerCoordinates_prodSwap k _ _ rfl rfl z (hn rfl).1 (hn rfl).2 h8 h7)
  · exact Or.inr (isCornerInfinityZero_cornerCoordinates_negSwap_left _ _ rfl rfl z h1 h6)
  · exact Or.inr (isCornerZeroInfinity_cornerCoordinates_prodSwap _ _ rfl rfl (prodSwap z) h2)
  · exact Or.inr (isCornerIndexTwo_cornerCoordinates_prodSwap k _ _ rfl rfl (prodSwap z) (hn rfl).2 (hn rfl).1 h7 h8)
  · exact Or.inr (isCornerInfinityZero_cornerCoordinates_negSwap_left _ _ rfl rfl z h1 h6)
  · exact Or.inr (isCornerZeroInfinity_cornerCoordinates_prodSwap _ _ rfl rfl (prodSwap z) h2)
  · exact Or.inr (isCornerIndexTwo_cornerCoordinates_prodSwap k _ _ rfl rfl (prodSwap z) (hn rfl).2 (hn rfl).1 h7 h8)
  · exact Or.inr (isCornerInfinityZero_cornerCoordinates_negSwap_left _ _ rfl rfl z h1 h6)
  · exact Or.inr (isCornerZeroInfinity_cornerCoordinates_prodSwap _ _ rfl rfl (prodSwap z) h2)
  · exact Or.inl (isCornerIndexTwo_cornerCoordinates_prodSwap k _ _ rfl rfl z (hn rfl).1 (hn rfl).2 h8 h7)
  · exact Or.inl (isCornerZeroInfinity_cornerCoordinates_prodSwap _ _ rfl rfl z h1)
  · exact Or.inl (isCornerInfinityZero_cornerCoordinates_negSwap_right _ _ rfl rfl z h2 h3')
  · exact Or.inl (isNodeCorner_cornerCoordinates_negSwap_right k _ _ rfl rfl z (hn rfl).1 (hn rfl).2 h4 h5)
  · exact Or.inl (isCornerZeroInfinity_cornerCoordinates_prodSwap _ _ rfl rfl z h1)
  · exact Or.inl (isCornerInfinityZero_cornerCoordinates_negSwap_right _ _ rfl rfl z h2 h3')
  · exact Or.inr (isNodeCorner_cornerCoordinates_negSwap_left k _ _ rfl rfl z (hn rfl).2 (hn rfl).1 h5 h4)
  · exact Or.inl (isCornerZeroInfinity_cornerCoordinates_prodSwap _ _ rfl rfl z h1)
  · exact Or.inl (isCornerInfinityZero_cornerCoordinates_negSwap_right _ _ rfl rfl z h2 h3')
  · exact Or.inr (isNodeCorner_cornerCoordinates_negSwap_left k _ _ rfl rfl z (hn rfl).2 (hn rfl).1 h5 h4)
  · exact Or.inl (isCornerZeroInfinity_cornerCoordinates_prodSwap _ _ rfl rfl z h1)
  · exact Or.inl (isCornerInfinityZero_cornerCoordinates_negSwap_right _ _ rfl rfl z h2 h3')
  · exact Or.inl (isNodeCorner_cornerCoordinates_negSwap_right k _ _ rfl rfl z (hn rfl).1 (hn rfl).2 h4 h5)

end MonopoleEquations.CornerCoordinateChanges
