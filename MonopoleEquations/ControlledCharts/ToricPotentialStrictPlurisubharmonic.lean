import MonopoleEquations.ControlledCharts.ScaleLengthPotential
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section

namespace MonopoleEquations.PotentialComplexSecondDerivBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma selfInteractionTerm_coord_isSmoothNear_and_lower_bound [Fact ProfileFunctionProperties] [Fact ComplexSecondDerivCalculus] (A r t l m : ℝ) (i i' : Fin 4) (hJ : ∀ v : RealFourSpace, (complexStructure v) i = -(v i'))
    (hA : 1 ≤ A) (hr : 0 < r) (hr' : r ≤ 1 / 10 ^ 6) (ht : 0 ≤ t) (hl : 0 ≤ l) (hm : m ∈ Icc (1 : ℝ) 2)
    (hs : t * (A + l) < 4 / 5) (x : RealFourSpace) (hx : x ∈ ball (0 : RealFourSpace) 2) :
    IsSmoothNear (fun y : RealFourSpace => selfInteractionTerm A t (l - m * r * (A + l) * y i)) x ∧ ∀ v : RealFourSpace,
      r ^ 2 / 8 * (v i ^ 2 + v i' ^ 2) ≤ ⟪complexSecondDeriv (fun y : RealFourSpace => selfInteractionTerm A t (l - m * r * (A + l) * y i)) x v, v⟫ := by
  have hP : ProfileFunctionProperties := Fact.out
  have heb := abs_mul_mul_apply_le_of_mem_ball hx i hm hr hr'
  obtain ⟨he1, he2⟩ := abs_le.mp heb
  have hval : A + (l - m * r * (A + l) * x i) = (A + l) * (1 - m * r * x i) := by ring
  have hAl : 0 < A + l := by linarith
  have hApos : 0 < A + (l - m * r * (A + l) * x i) := by
    rw [hval]; exact mul_pos hAl (by linarith)
  have hsn : 0 ≤ t * (A + l) := mul_nonneg ht hAl.le
  have hts : t * (A + (l - m * r * (A + l) * x i)) < 1 := by
    have e : t * (A + (l - m * r * (A + l) * x i)) = t * (A + l) * (1 - m * r * x i) := by ring
    rw [e]; linarith [(mul_one_sub_mem_Icc_of_lt hsn hs heb).1.2]
  obtain ⟨hsmG, hconv⟩ := hP.inv_sq_le_deriv_deriv_ownTerm A t _ (by linarith) ht hApos hts
  have hℓ : ∀ y : RealFourSpace, l - m * r * (A + l) * y i = l + ((-(m * r * (A + l))) • coordProj i) y := fun y => by
    simp; ring
  obtain ⟨hsm, heq⟩ := inner_complexSecondDeriv_comp_affine (selfInteractionTerm A t) (fun y => l - m * r * (A + l) * y i) l _ hℓ x hsmG
  refine ⟨hsm, fun v => ?_⟩
  rw [heq v]
  simp only [FunLike.coe_smul, Pi.smul_apply, coordProj_apply, smul_eq_mul, hJ]
  set D := deriv (deriv (selfInteractionTerm A t)) (l - m * r * (A + l) * x i)
  set a := m * r * (A + l)
  set B := A + (l - m * r * (A + l) * x i)
  have hq : 0 ≤ v i ^ 2 + v i' ^ 2 := by positivity
  have hmr := mul_pos_and_mul_le_of_mem_Icc hm hr hr'
  have key : r ^ 2 / 4 ≤ a ^ 2 * (B ^ 2)⁻¹ := by
    have e : a ^ 2 * (B ^ 2)⁻¹ = (m * r / (1 - m * r * x i)) ^ 2 := by
      have hne : 1 - m * r * x i ≠ 0 := by intro h; linarith
      have hne2 : A + l ≠ 0 := hAl.ne'
      rw [hval]; simp only [a]; field_simp
    rw [e]
    have h1 : r / 2 ≤ m * r / (1 - m * r * x i) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [hm.1]
    have h0 : 0 ≤ r / 2 := by positivity
    calc r ^ 2 / 4 = (r / 2) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ h0 h1 2
  have h1 : (B ^ 2)⁻¹ * (a ^ 2 * (v i ^ 2 + v i' ^ 2)) ≤ D * (a ^ 2 * (v i ^ 2 + v i' ^ 2)) :=
    mul_le_mul_of_nonneg_right hconv (by positivity)
  have h2 : r ^ 2 / 4 * (v i ^ 2 + v i' ^ 2) ≤ a ^ 2 * (B ^ 2)⁻¹ * (v i ^ 2 + v i' ^ 2) :=
    mul_le_mul_of_nonneg_right key hq
  have e2 : D * ((-a * v i) ^ 2 + (-a * -v i') ^ 2) / 2 = D * (a ^ 2 * (v i ^ 2 + v i' ^ 2)) / 2 := by ring
  rw [e2]
  nlinarith [h1, h2]

lemma farInteractionTerm_affine_isSmoothNear_and_nonneg [Fact ProfileFunctionProperties] [Fact ComplexSecondDerivCalculus] (A t : ℝ) (ℓ : RealFourSpace → ℝ) (c : ℝ) (L : RealFourSpace →L[ℝ] ℝ)
    (hℓ : ∀ y, ℓ y = c + L y) (x : RealFourSpace) (ht : 0 ≤ t) (h0 : 0 ≤ A + ℓ x) (h1 : t * (A + ℓ x) < 1) :
    IsSmoothNear (fun y => farInteractionTerm A t (ℓ y)) x ∧ ∀ v, 0 ≤ ⟪complexSecondDeriv (fun y => farInteractionTerm A t (ℓ y)) x v, v⟫ := by
  have hP : ProfileFunctionProperties := Fact.out
  obtain ⟨hsmF, hconv⟩ := hP.deriv_deriv_farTerm_nonneg A t (ℓ x) ht h0 h1
  obtain ⟨hsm, heq⟩ := inner_complexSecondDeriv_comp_affine (farInteractionTerm A t) ℓ c L hℓ x hsmF
  refine ⟨hsm, fun v => ?_⟩
  rw [heq v]
  positivity

lemma pos_and_scale_mul_lt_one_of_mem_ball (A r t l m : ℝ) (j : Fin 4) (hA : 1 ≤ A) (hr : 0 < r) (hr' : r ≤ 1 / 10 ^ 6) (ht : 0 ≤ t)
    (hl : 0 ≤ l) (hm : m ∈ Icc (1 : ℝ) 2) (hs : t * (A + l) < 4 / 5) (x : RealFourSpace) (hx : x ∈ ball (0 : RealFourSpace) 2) :
    0 < A + (l - m * r * (A + l) * x j) ∧ t * (A + (l - m * r * (A + l) * x j)) < 1 := by
  have heb := abs_mul_mul_apply_le_of_mem_ball hx j hm hr hr'
  obtain ⟨he1, he2⟩ := abs_le.mp heb
  have hAl : 0 < A + l := by linarith
  have hsn : 0 ≤ t * (A + l) := mul_nonneg ht hAl.le
  have hval : A + (l - m * r * (A + l) * x j) = (A + l) * (1 - m * r * x j) := by ring
  refine ⟨by rw [hval]; exact mul_pos hAl (by linarith), ?_⟩
  have e : t * (A + (l - m * r * (A + l) * x j)) = t * (A + l) * (1 - m * r * x j) := by ring
  rw [e]; linarith [(mul_one_sub_mem_Icc_of_lt hsn hs heb).1.2]

lemma farInteractionTerm_add_isSmoothNear_and_nonneg [Fact ProfileFunctionProperties] [Fact ComplexSecondDerivCalculus] (A r : ℝ) (p : ScaleLengthParams) (hA : 1 ≤ A) (hr : 0 < r)
    (hr' : r ≤ 1 / 10 ^ 6) (hG : Admissible A false p) (x : RealFourSpace) (hx : x ∈ ball (0 : RealFourSpace) 2) :
    IsSmoothNear (fun y : RealFourSpace => farInteractionTerm A p.scale (p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * y 0) + farInteractionTerm A p.scale (p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * y 2)) x ∧
      ∀ v, 0 ≤ ⟪complexSecondDeriv (fun y : RealFourSpace => farInteractionTerm A p.scale (p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * y 0) +
        farInteractionTerm A p.scale (p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * y 2)) x v, v⟫ := by
  obtain ⟨q1, q2⟩ := pos_and_scale_mul_lt_one_of_mem_ball A r p.scale p.firstLength p.firstMultiplicity 0 hA hr hr' hG.scale_nonneg hG.firstLength_nonneg hG.firstMultiplicity_mem_Icc hG.scale_mul_add_firstLength_lt x hx
  obtain ⟨q3, q4⟩ := pos_and_scale_mul_lt_one_of_mem_ball A r p.scale p.secondLength p.secondMultiplicity 2 hA hr hr' hG.scale_nonneg hG.secondLength_nonneg hG.secondMultiplicity_mem_Icc hG.scale_mul_add_secondLength_lt x hx
  have hℓ1 : ∀ y : RealFourSpace, p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * y 0 = p.firstLength + ((-(p.firstMultiplicity * r * (A + p.firstLength))) • coordProj 0) y :=
    fun y => by simp; ring
  have hℓ2 : ∀ y : RealFourSpace, p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * y 2 = p.secondLength + ((-(p.secondMultiplicity * r * (A + p.secondLength))) • coordProj 2) y :=
    fun y => by simp; ring
  obtain ⟨s1, f1⟩ := farInteractionTerm_affine_isSmoothNear_and_nonneg A p.scale _ _ _ hℓ1 x hG.scale_nonneg q1.le q2
  obtain ⟨s2, f2⟩ := farInteractionTerm_affine_isSmoothNear_and_nonneg A p.scale _ _ _ hℓ2 x hG.scale_nonneg q3.le q4
  refine ⟨isSmoothNear_add _ _ x s1 s2, fun v => ?_⟩
  rw [inner_complexSecondDeriv_add _ _ x s1 s2 v]
  exact add_nonneg (f1 v) (f2 v)

lemma farInteractionTerm_of_add_isSmoothNear_and_nonneg [Fact ProfileFunctionProperties] [Fact ComplexSecondDerivCalculus] (A r : ℝ) (p : ScaleLengthParams) (hA : 1 ≤ A) (hr : 0 < r)
    (hr' : r ≤ 1 / 10 ^ 6) (hG : Admissible A true p) (x : RealFourSpace) (hx : x ∈ ball (0 : RealFourSpace) 2) :
    IsSmoothNear (fun y : RealFourSpace => farInteractionTerm A p.scale ((p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * y 0) + (p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * y 2))) x ∧
      ∀ v, 0 ≤ ⟪complexSecondDeriv (fun y : RealFourSpace => farInteractionTerm A p.scale ((p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * y 0) +
        (p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * y 2))) x v, v⟫ := by
  have hℓ : ∀ y : RealFourSpace, (p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * y 0) + (p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * y 2) =
      (p.firstLength + p.secondLength) + ((-(p.firstMultiplicity * r * (A + p.firstLength))) • coordProj 0 + (-(p.secondMultiplicity * r * (A + p.secondLength))) • coordProj 2) y :=
    fun y => by simp; ring
  have heb1 := abs_mul_mul_apply_le_of_mem_ball hx 0 hG.firstMultiplicity_mem_Icc hr hr'
  have heb2 := abs_mul_mul_apply_le_of_mem_ball hx 2 hG.secondMultiplicity_mem_Icc hr hr'
  obtain ⟨he1, he2⟩ := abs_le.mp heb1
  obtain ⟨he3, he4⟩ := abs_le.mp heb2
  have hsn₁ : 0 ≤ p.scale * (A + p.firstLength) := mul_nonneg hG.scale_nonneg (by linarith [hG.firstLength_nonneg])
  have hsn₂ : 0 ≤ p.scale * (A + p.secondLength) := mul_nonneg hG.scale_nonneg (by linarith [hG.secondLength_nonneg])
  have p1 := abs_le.mp (abs_mul_le_of_abs_le hsn₁ (by linarith [hG.scale_mul_add_firstLength_lt]) heb1)
  have p2 := abs_le.mp (abs_mul_le_of_abs_le hsn₂ (by linarith [hG.scale_mul_add_secondLength_lt]) heb2)
  have h3 := hG.scale_mul_add_lengths_lt_of_coupled rfl
  have e : p.scale * (A + ((p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * x 0) + (p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * x 2))) =
      p.scale * (A + p.firstLength + p.secondLength) - p.scale * (A + p.firstLength) * (p.firstMultiplicity * r * x 0) - p.scale * (A + p.secondLength) * (p.secondMultiplicity * r * x 2) := by
    ring
  have hA1 : 0 ≤ A + p.firstLength := by linarith [hG.firstLength_nonneg]
  have hA2 : 0 ≤ A + p.secondLength := by linarith [hG.secondLength_nonneg]
  have k1 : (A + p.firstLength) * (p.firstMultiplicity * r * x 0) ≤ (A + p.firstLength) * (1 / 10 ^ 5) := mul_le_mul_of_nonneg_left he2 hA1
  have k2 : (A + p.secondLength) * (p.secondMultiplicity * r * x 2) ≤ (A + p.secondLength) * (1 / 10 ^ 5) := mul_le_mul_of_nonneg_left he4 hA2
  have h0 : 0 ≤ A + ((p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * x 0) + (p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * x 2)) := by
    nlinarith [hG.firstLength_nonneg, hG.secondLength_nonneg]
  have h1 : p.scale * (A + ((p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * x 0) + (p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * x 2))) < 1 := by
    rw [e]; linarith [p1.1, p1.2, p2.1, p2.2]
  exact farInteractionTerm_affine_isSmoothNear_and_nonneg A p.scale _ _ _ hℓ x hG.scale_nonneg h0 h1

lemma inner_complexSecondDeriv_const_add_three [Fact ComplexSecondDerivCalculus] (K : ℝ) (G1 G2 Fp u : RealFourSpace → ℝ) (x v : RealFourSpace) (s1 : IsSmoothNear G1 x) (s2 : IsSmoothNear G2 x)
    (sF : IsSmoothNear Fp x) (hu : u = fun y => K + G1 y + G2 y + Fp y) :
    ⟪complexSecondDeriv u x v, v⟫ = ⟪complexSecondDeriv G1 x v, v⟫ + ⟪complexSecondDeriv G2 x v, v⟫ + ⟪complexSecondDeriv Fp x v, v⟫ := by
  subst hu
  have sK1 := isSmoothNear_add (fun _ => K) G1 x (isSmoothNear_const K x) s1
  have sK12 := isSmoothNear_add (fun y => K + G1 y) G2 x sK1 s2
  have e1 := inner_complexSecondDeriv_add (fun y => K + G1 y + G2 y) Fp x sK12 sF v
  have e2 := inner_complexSecondDeriv_add (fun y => K + G1 y) G2 x sK1 s2 v
  have e3 := inner_complexSecondDeriv_add (fun _ => K) G1 x (isSmoothNear_const K x) s1 v
  have e4 : ⟪complexSecondDeriv (fun _ : RealFourSpace => K) x v, v⟫ = 0 := by rw [complexSecondDeriv_const]; simp
  rw [e1, e2, e3, e4, zero_add]

lemma sq_mul_norm_sq_le_inner_complexSecondDeriv_potential [Fact ProfileFunctionProperties] [Fact ComplexSecondDerivCalculus] [Fact OrthogonalComplexStructureFacts] (A r : ℝ) (b : Bool) (p : ScaleLengthParams) (hA : 1 ≤ A) (hr : 0 < r)
    (hr' : r ≤ 1 / 10 ^ 6) (hG : Admissible A b p) (x : RealFourSpace) (hx : x ∈ ball (0 : RealFourSpace) 2) (v : RealFourSpace) :
    r ^ 2 / 8 * ‖v‖ ^ 2 ≤ ⟪complexSecondDeriv (potential A r b p) x v, v⟫ := by
  obtain ⟨s1, g1⟩ := selfInteractionTerm_coord_isSmoothNear_and_lower_bound A r p.scale p.firstLength p.firstMultiplicity 0 1 complexStructure_apply_zero hA hr hr' hG.scale_nonneg hG.firstLength_nonneg hG.firstMultiplicity_mem_Icc hG.scale_mul_add_firstLength_lt x hx
  obtain ⟨s2, g2⟩ := selfInteractionTerm_coord_isSmoothNear_and_lower_bound A r p.scale p.secondLength p.secondMultiplicity 2 3 complexStructure_apply_two hA hr hr' hG.scale_nonneg hG.secondLength_nonneg hG.secondMultiplicity_mem_Icc hG.scale_mul_add_secondLength_lt x hx
  have hn := sq_norm_eq_sum_sq_apply v
  have hg1 := g1 v
  have hg2 := g2 v
  cases b
  · obtain ⟨sF, fF⟩ := farInteractionTerm_add_isSmoothNear_and_nonneg A r p hA hr hr' hG x hx
    have hu : potential A r false p = fun y => (2 * Real.log (A + p.firstLength) + 2 * Real.log (A + p.secondLength)) +
        selfInteractionTerm A p.scale (p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * y 0) + selfInteractionTerm A p.scale (p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * y 2) +
        (farInteractionTerm A p.scale (p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * y 0) + farInteractionTerm A p.scale (p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * y 2)) := by
      funext y; simp only [potential]; rw [if_neg Bool.false_ne_true]
    rw [inner_complexSecondDeriv_const_add_three _ _ _ _ _ x v s1 s2 sF hu, hn]
    nlinarith [fF v]
  · obtain ⟨sF, fF⟩ := farInteractionTerm_of_add_isSmoothNear_and_nonneg A r p hA hr hr' hG x hx
    have hu : potential A r true p = fun y => (2 * Real.log (A + p.firstLength) + 2 * Real.log (A + p.secondLength)) +
        selfInteractionTerm A p.scale (p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * y 0) + selfInteractionTerm A p.scale (p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * y 2) +
        farInteractionTerm A p.scale ((p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * y 0) + (p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * y 2)) := by
      funext y; simp only [potential]; rw [if_pos trivial]
    rw [inner_complexSecondDeriv_const_add_three _ _ _ _ _ x v s1 s2 sF hu, hn]
    nlinarith [fF v]

end MonopoleEquations.PotentialComplexSecondDerivBounds

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.PotentialComplexSecondDerivBounds

theorem toricPotentialBoundedStrictlyPsh_holds [Fact ProfileFunctionProperties] [Fact ComplexSecondDerivCalculus] [Fact OrthogonalComplexStructureFacts] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] :
    ToricPotentialBoundedStrictlyPsh := by
  intro A r hA hr hr'
  obtain ⟨C1, hC1⟩ := exists_bound_iteratedFDeriv_potential A r true hA hr hr'
  obtain ⟨C2, hC2⟩ := exists_bound_iteratedFDeriv_potential A r false hA hr hr'
  refine ⟨max (max C1 C2) (max 1 (8 / r ^ 2)), le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
  intro t l₁ l₂ m₁ m₂ b ht hl₁ hl₂ hm₁ hm₂ h₁ h₂ h₃ y₁ y₂ u
  have hG : Admissible A b ⟨t, l₁, l₂, m₁, m₂⟩ := ⟨ht, hl₁, hl₂, hm₁, hm₂, h₁, h₂, h₃⟩
  show IsSmoothWithDerivBound 18 (ball 0 2) (potential A r b ⟨t, l₁, l₂, m₁, m₂⟩) (max (max C1 C2) (max 1 (8 / r ^ 2))) ∧
    ∀ x ∈ ball (0 : RealFourSpace) 2, ∀ v, (max (max C1 C2) (max 1 (8 / r ^ 2)))⁻¹ * ‖v‖ ^ 2 ≤
      ⟪complexSecondDeriv (potential A r b ⟨t, l₁, l₂, m₁, m₂⟩) x v, v⟫
  refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
  · cases b
    · obtain ⟨hs, hb⟩ := hC2 _ hG x hx
      exact ⟨hs, fun j hj => (hb j hj).trans (le_trans (le_max_right _ _) (le_max_left _ _))⟩
    · obtain ⟨hs, hb⟩ := hC1 _ hG x hx
      exact ⟨hs, fun j hj => (hb j hj).trans (le_trans (le_max_left _ _) (le_max_left _ _))⟩
  · have hp := sq_mul_norm_sq_le_inner_complexSecondDeriv_potential A r b _ hA hr hr' hG x hx v
    have hC : 8 / r ^ 2 ≤ max (max C1 C2) (max 1 (8 / r ^ 2)) := le_trans (le_max_right _ _) (le_max_right _ _)
    have hCpos : 0 < 8 / r ^ 2 := by positivity
    have hinv : (max (max C1 C2) (max 1 (8 / r ^ 2)))⁻¹ ≤ r ^ 2 / 8 := by
      have := inv_anti₀ hCpos hC
      rwa [inv_div] at this
    calc _ ≤ r ^ 2 / 8 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hinv (by positivity)
      _ ≤ _ := hp

instance instFactToricPotentialBoundedStrictlyPsh [Fact ProfileFunctionProperties] [Fact ComplexSecondDerivCalculus]
    [Fact OrthogonalComplexStructureFacts] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] : Fact ToricPotentialBoundedStrictlyPsh :=
  ⟨toricPotentialBoundedStrictlyPsh_holds⟩

end MonopoleEquations.BubbleGluing
