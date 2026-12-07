import MonopoleEquations.ControlledCharts.UniformDerivBoundsAffine
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.PotentialComplexSecondDerivBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma norm_smul_coordProj_le (a : ℝ) (i : Fin 4) : ‖a • coordProj i‖ ≤ |a| :=
  (norm_smul_le a (coordProj i)).trans (by rw [Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg a) (norm_coordProj_le_one i))

lemma norm_smul_coordProj_add_smul_coordProj_le (a b : ℝ) (i j : Fin 4) : ‖a • coordProj i + b • coordProj j‖ ≤ |a| + |b| :=
  (norm_add_le _ _).trans (add_le_add (norm_smul_coordProj_le a i) (norm_smul_coordProj_le b j))

lemma mul_pos_and_mul_le_of_mem_Icc {m r : ℝ} (hm : m ∈ Icc (1 : ℝ) 2) (hr : 0 < r) (hr' : r ≤ 1 / 10 ^ 6) :
    0 < m * r ∧ m * r ≤ 1 / 10 ^ 5 := by
  refine ⟨mul_pos (by linarith [hm.1]) hr, ?_⟩
  nlinarith [hm.2, hm.1]

lemma abs_mul_mul_le_one {s m r : ℝ} (hs0 : 0 ≤ s) (hs : s < 4 / 5) (hm : m ∈ Icc (1 : ℝ) 2) (hr : 0 < r)
    (hr' : r ≤ 1 / 10 ^ 6) : |s * (m * r)| ≤ 1 := by
  obtain ⟨h1, h2⟩ := mul_pos_and_mul_le_of_mem_Icc hm hr hr'
  rw [abs_of_nonneg (mul_nonneg hs0 h1.le)]
  nlinarith

lemma mul_one_sub_mem_Icc_of_lt {s e : ℝ} (hs0 : 0 ≤ s) (hs : s < 4 / 5) (he : |e| ≤ 1 / 10 ^ 5) :
    s * (1 - e) ∈ Icc (-1 / 2 : ℝ) (9 / 10) ∧ 1 - s * (1 - e) ∈ Icc (1 / 10 : ℝ) (3 / 2) := by
  obtain ⟨he1, he2⟩ := abs_le.mp he
  have h1 : 0 ≤ s * (1 - e) := mul_nonneg hs0 (by linarith)
  have h2 : s * (1 - e) ≤ s * (1 + 1 / 10 ^ 5) := mul_le_mul_of_nonneg_left (by linarith) hs0
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma abs_mul_le_of_abs_le {s e : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (he : |e| ≤ 1 / 10 ^ 5) : |s * e| ≤ 1 / 10 ^ 5 := by
  rw [abs_mul, abs_of_nonneg hs0]
  calc s * |e| ≤ 1 * |e| := mul_le_mul_of_nonneg_right hs1 (abs_nonneg e)
    _ ≤ 1 / 10 ^ 5 := by rw [one_mul]; exact he

lemma two_log_add_selfInteractionTerm_eq {A l t m r ξ : ℝ} (hA : 0 < A) (hl : 0 ≤ l) (he : |m * r * ξ| ≤ 1 / 10 ^ 5) :
    2 * Real.log (A + l) + selfInteractionTerm A t (l - m * r * (A + l) * ξ) = 2 * Real.log A + (-2) * Real.log (1 - m * r * ξ) +
      regularizedLogSincProfile (t * (A + (l - m * r * (A + l) * ξ))) + (-1) * regularizedLogSincProfile (t * A) := by
  obtain ⟨he1, he2⟩ := abs_le.mp he
  have h1 : (A + (l - m * r * (A + l) * ξ)) / A = (A + l) * (1 - m * r * ξ) / A := by ring
  have hAl : A + l ≠ 0 := by positivity
  have he' : 1 - m * r * ξ ≠ 0 := by
    intro h; linarith
  unfold selfInteractionTerm
  rw [h1, Real.log_div (mul_ne_zero hAl he') hA.ne', Real.log_mul hAl he']
  ring

section
variable [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact ProfileFunctionProperties] {ι : Type} (k : ℕ) (A r : ℝ)

lemma hasUniformDerivBounds_selfInteractionTerm_expansion (hA : 1 ≤ A) (hr : 0 < r) (hr' : r ≤ 1 / 10 ^ 6)
    (t l m : ι → ℝ) (j : Fin 4) (ht : ∀ i, 0 ≤ t i) (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, m i ∈ Icc (1 : ℝ) 2)
    (hs : ∀ i, t i * (A + l i) < 4 / 5) :
    HasUniformDerivBounds k (constBallTwo ι) 1 (fun i x => 2 * Real.log A + (-2) * Real.log (1 - m i * r * x j) +
      regularizedLogSincProfile (t i * (A + (l i - m i * r * (A + l i) * x j))) + (-1) * regularizedLogSincProfile (t i * A)) := by
  have hP : ProfileFunctionProperties := Fact.out
  have hK : IsCompact (Icc (-1 / 2 : ℝ) (9 / 10)) := isCompact_Icc
  have hF : ∀ y ∈ Icc (-1 / 2 : ℝ) (9 / 10), IsSmoothNear regularizedLogSincProfile y := fun y hy =>
    hP.regularizedProfile_isSmoothNear y ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsn : ∀ i, 0 ≤ t i * (A + l i) := fun i => mul_nonneg (ht i) (by linarith [hl i])
  have hc : HasUniformDerivBounds k (constBallTwo ι) 1 (fun _ _ => 2 * Real.log A) :=
    hasUniformDerivBounds_of_affine k _ (fun _ => 2 * Real.log A) (fun _ => 0) |2 * Real.log A| (fun _ _ => by simp)
      (fun _ => by simp) (fun _ _ _ => le_rfl)
  have hlog : HasUniformDerivBounds k (constBallTwo ι) 1 (fun i x => Real.log (1 - m i * r * x j)) :=
    hasUniformDerivBounds_log_affine k _ (fun _ => 1) (fun i => (-(m i * r)) • coordProj j) 2 (fun i x => by simp; ring)
      (fun i => (norm_smul_coordProj_le _ _).trans (by
        rw [abs_neg, abs_of_pos (mul_pos_and_mul_le_of_mem_Icc (hm i) hr hr').1]; linarith [(mul_pos_and_mul_le_of_mem_Icc (hm i) hr hr').2]))
      (fun i x hx => by
        have := abs_le.mp (abs_mul_mul_apply_le_of_mem_ball hx j (hm i) hr hr'); constructor <;> linarith [this.1, this.2])
  have hrk : HasUniformDerivBounds k (constBallTwo ι) 1 (fun i x => regularizedLogSincProfile (t i * (A + (l i - m i * r * (A + l i) * x j)))) :=
    hasUniformDerivBounds_comp_affine k regularizedLogSincProfile _ hK hF _ (fun i => t i * (A + l i)) (fun i => (-(t i * (A + l i) * (m i * r))) • coordProj j) 1
      (fun i x => by simp; ring)
      (fun i => (norm_smul_coordProj_le _ _).trans (by rw [abs_neg]; exact abs_mul_mul_le_one (hsn i) (hs i) (hm i) hr hr'))
      (fun i x hx => by
        have e : t i * (A + (l i - m i * r * (A + l i) * x j)) = t i * (A + l i) * (1 - m i * r * x j) := by
          ring
        rw [e]; exact (mul_one_sub_mem_Icc_of_lt (hsn i) (hs i) (abs_mul_mul_apply_le_of_mem_ball hx j (hm i) hr hr')).1)
  have hrk0 : HasUniformDerivBounds k (constBallTwo ι) 1 (fun i (_ : RealFourSpace) => regularizedLogSincProfile (t i * A)) :=
    hasUniformDerivBounds_comp_affine k regularizedLogSincProfile _ hK hF _ (fun i => t i * A) (fun _ => 0) 0 (fun i x => by simp) (fun _ => by simp)
      (fun i x hx => by
        have h1 : t i * A ≤ t i * (A + l i) := mul_le_mul_of_nonneg_left (by linarith [hl i]) (ht i)
        have h2 : 0 ≤ t i * A := mul_nonneg (ht i) (by linarith)
        constructor <;> linarith [hs i])
  exact hasUniformDerivBounds_add k _ _ (hasUniformDerivBounds_add k _ _ (hasUniformDerivBounds_add k _ _ hc (hasUniformDerivBounds_const_mul k (-2) _ hlog)) hrk) (hasUniformDerivBounds_const_mul k (-1) _ hrk0)

lemma hasUniformDerivBounds_logSincProfile_const (hA : 1 ≤ A) (t l : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (hl : ∀ i, 0 ≤ l i)
    (hs : ∀ i, t i * (A + l i) < 4 / 5) : HasUniformDerivBounds k (constBallTwo ι) 1 (fun i (_ : RealFourSpace) => logSincProfile (1 - t i * A)) := by
  have hP : ProfileFunctionProperties := Fact.out
  exact hasUniformDerivBounds_comp_affine k logSincProfile (Icc (1 / 10 : ℝ) (3 / 2)) isCompact_Icc
    (fun y hy => hP.profile_isSmoothNear y ⟨by linarith [hy.1], by linarith [hy.2]⟩) _ (fun i => 1 - t i * A) (fun _ => 0) 0
    (fun i x => by simp) (fun _ => by simp)
    (fun i x hx => by
      have h1 : t i * A ≤ t i * (A + l i) := mul_le_mul_of_nonneg_left (by linarith [hl i]) (ht i)
      have h2 : 0 ≤ t i * A := mul_nonneg (ht i) (by linarith)
      constructor <;> linarith [hs i])

lemma hasUniformDerivBounds_logSincProfile_sub_one_coord (hA : 1 ≤ A) (hr : 0 < r) (hr' : r ≤ 1 / 10 ^ 6)
    (t l m : ι → ℝ) (j : Fin 4) (ht : ∀ i, 0 ≤ t i) (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, m i ∈ Icc (1 : ℝ) 2)
    (hs : ∀ i, t i * (A + l i) < 4 / 5) :
    HasUniformDerivBounds k (constBallTwo ι) 1 (fun i x => logSincProfile (1 - t i * (A + (l i - m i * r * (A + l i) * x j))) +
      (-1) * logSincProfile (1 - t i * A)) := by
  have hP : ProfileFunctionProperties := Fact.out
  have hsn : ∀ i, 0 ≤ t i * (A + l i) := fun i => mul_nonneg (ht i) (by linarith [hl i])
  have h1 : HasUniformDerivBounds k (constBallTwo ι) 1 (fun i x => logSincProfile (1 - t i * (A + (l i - m i * r * (A + l i) * x j)))) :=
    hasUniformDerivBounds_comp_affine k logSincProfile (Icc (1 / 10 : ℝ) (3 / 2)) isCompact_Icc
      (fun y hy => hP.profile_isSmoothNear y ⟨by linarith [hy.1], by linarith [hy.2]⟩) _ (fun i => 1 - t i * (A + l i))
      (fun i => (t i * (A + l i) * (m i * r)) • coordProj j) 1
      (fun i x => by simp; ring)
      (fun i => (norm_smul_coordProj_le _ _).trans (abs_mul_mul_le_one (hsn i) (hs i) (hm i) hr hr'))
      (fun i x hx => by
        have e : 1 - t i * (A + (l i - m i * r * (A + l i) * x j)) = 1 - t i * (A + l i) * (1 - m i * r * x j) := by
          ring
        rw [e]; exact (mul_one_sub_mem_Icc_of_lt (hsn i) (hs i) (abs_mul_mul_apply_le_of_mem_ball hx j (hm i) hr hr')).2)
  exact hasUniformDerivBounds_add k _ _ h1 (hasUniformDerivBounds_const_mul k (-1) _ (hasUniformDerivBounds_logSincProfile_const k A hA t l ht hl hs))

lemma hasUniformDerivBounds_logSincProfile_sub_two_coords (hA : 1 ≤ A) (hr : 0 < r) (hr' : r ≤ 1 / 10 ^ 6)
    (t l₁ l₂ m₁ m₂ : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (hl₁ : ∀ i, 0 ≤ l₁ i) (hl₂ : ∀ i, 0 ≤ l₂ i)
    (hm₁ : ∀ i, m₁ i ∈ Icc (1 : ℝ) 2) (hm₂ : ∀ i, m₂ i ∈ Icc (1 : ℝ) 2)
    (hs₁ : ∀ i, t i * (A + l₁ i) < 4 / 5) (hs₂ : ∀ i, t i * (A + l₂ i) < 4 / 5)
    (hs : ∀ i, t i * (A + l₁ i + l₂ i) < 4 / 5) :
    HasUniformDerivBounds k (constBallTwo ι) 1 (fun i x => logSincProfile (1 - t i * (A + ((l₁ i - m₁ i * r * (A + l₁ i) * x 0) +
      (l₂ i - m₂ i * r * (A + l₂ i) * x 2)))) + (-1) * logSincProfile (1 - t i * A)) := by
  have hP : ProfileFunctionProperties := Fact.out
  have hsn₁ : ∀ i, 0 ≤ t i * (A + l₁ i) := fun i => mul_nonneg (ht i) (by linarith [hl₁ i])
  have hsn₂ : ∀ i, 0 ≤ t i * (A + l₂ i) := fun i => mul_nonneg (ht i) (by linarith [hl₂ i])
  have h1 : HasUniformDerivBounds k (constBallTwo ι) 1 (fun i x => logSincProfile (1 - t i * (A + ((l₁ i - m₁ i * r * (A + l₁ i) * x 0) +
      (l₂ i - m₂ i * r * (A + l₂ i) * x 2))))) :=
    hasUniformDerivBounds_comp_affine k logSincProfile (Icc (1 / 10 : ℝ) (3 / 2)) isCompact_Icc
      (fun y hy => hP.profile_isSmoothNear y ⟨by linarith [hy.1], by linarith [hy.2]⟩) _ (fun i => 1 - t i * (A + l₁ i + l₂ i))
      (fun i => (t i * (A + l₁ i) * (m₁ i * r)) • coordProj 0 + (t i * (A + l₂ i) * (m₂ i * r)) • coordProj 2) 2
      (fun i x => by simp; ring)
      (fun i => (norm_smul_coordProj_add_smul_coordProj_le _ _ _ _).trans (by
        linarith [abs_mul_mul_le_one (hsn₁ i) (hs₁ i) (hm₁ i) hr hr', abs_mul_mul_le_one (hsn₂ i) (hs₂ i) (hm₂ i) hr hr']))
      (fun i x hx => by
        have e : 1 - t i * (A + ((l₁ i - m₁ i * r * (A + l₁ i) * x 0) + (l₂ i - m₂ i * r * (A + l₂ i) * x 2))) =
            1 - t i * (A + l₁ i + l₂ i) + t i * (A + l₁ i) * (m₁ i * r * x 0) +
              t i * (A + l₂ i) * (m₂ i * r * x 2) := by ring
        have p1 := abs_le.mp (abs_mul_le_of_abs_le (hsn₁ i) (by linarith [hs₁ i]) (abs_mul_mul_apply_le_of_mem_ball hx 0 (hm₁ i) hr hr'))
        have p2 := abs_le.mp (abs_mul_le_of_abs_le (hsn₂ i) (by linarith [hs₂ i]) (abs_mul_mul_apply_le_of_mem_ball hx 2 (hm₂ i) hr hr'))
        have h0 : 0 ≤ t i * (A + l₁ i + l₂ i) := mul_nonneg (ht i) (by linarith [hl₁ i, hl₂ i])
        rw [e]; constructor <;> linarith [hs i, p1.1, p1.2, p2.1, p2.2])
  exact hasUniformDerivBounds_add k _ _ h1 (hasUniformDerivBounds_const_mul k (-1) _ (hasUniformDerivBounds_logSincProfile_const k A hA t l₁ ht hl₁ hs₁))

end

structure ScaleLengthParams where
  scale : ℝ
  firstLength : ℝ
  secondLength : ℝ
  firstMultiplicity : ℝ
  secondMultiplicity : ℝ

structure Admissible (A : ℝ) (b : Bool) (p : ScaleLengthParams) : Prop where
  scale_nonneg : 0 ≤ p.scale
  firstLength_nonneg : 0 ≤ p.firstLength
  secondLength_nonneg : 0 ≤ p.secondLength
  firstMultiplicity_mem_Icc : p.firstMultiplicity ∈ Icc (1 : ℝ) 2
  secondMultiplicity_mem_Icc : p.secondMultiplicity ∈ Icc (1 : ℝ) 2
  scale_mul_add_firstLength_lt : p.scale * (A + p.firstLength) < 4 / 5
  scale_mul_add_secondLength_lt : p.scale * (A + p.secondLength) < 4 / 5
  scale_mul_add_lengths_lt_of_coupled : b → p.scale * (A + p.firstLength + p.secondLength) < 4 / 5

def potential (A r : ℝ) (b : Bool) (p : ScaleLengthParams) : RealFourSpace → ℝ := fun x =>
  2 * Real.log (A + p.firstLength) + 2 * Real.log (A + p.secondLength) + selfInteractionTerm A p.scale (p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * x 0) +
    selfInteractionTerm A p.scale (p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * x 2) +
    if b then farInteractionTerm A p.scale ((p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * x 0) + (p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * x 2))
    else farInteractionTerm A p.scale (p.firstLength - p.firstMultiplicity * r * (A + p.firstLength) * x 0) + farInteractionTerm A p.scale (p.secondLength - p.secondMultiplicity * r * (A + p.secondLength) * x 2)

lemma exists_bound_iteratedFDeriv_potential [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact ProfileFunctionProperties] (A r : ℝ) (b : Bool) (hA : 1 ≤ A)
    (hr : 0 < r) (hr' : r ≤ 1 / 10 ^ 6) : ∃ C : ℝ, ∀ p, Admissible A b p → ∀ x ∈ ball (0 : RealFourSpace) 2,
      IsSmoothNear (potential A r b p) x ∧ ∀ j ≤ 18, ‖iteratedFDeriv ℝ j (potential A r b p) x‖ ≤ C := by
  have hA0 : 0 < A := by linarith
  have hG1 := hasUniformDerivBounds_selfInteractionTerm_expansion 18 A r hA hr hr' (fun i : {p // Admissible A b p} => i.1.scale) (fun i => i.1.firstLength) (fun i => i.1.firstMultiplicity) 0
    (fun i => i.2.scale_nonneg) (fun i => i.2.firstLength_nonneg) (fun i => i.2.firstMultiplicity_mem_Icc) (fun i => i.2.scale_mul_add_firstLength_lt)
  have hG2 := hasUniformDerivBounds_selfInteractionTerm_expansion 18 A r hA hr hr' (fun i : {p // Admissible A b p} => i.1.scale) (fun i => i.1.secondLength) (fun i => i.1.secondMultiplicity) 2
    (fun i => i.2.scale_nonneg) (fun i => i.2.secondLength_nonneg) (fun i => i.2.secondMultiplicity_mem_Icc) (fun i => i.2.scale_mul_add_secondLength_lt)
  have hU : HasUniformDerivBounds 18 (constBallTwo {p // Admissible A b p}) 1 (fun i => potential A r b i.1) := by
    cases b
    · have hF1 := hasUniformDerivBounds_logSincProfile_sub_one_coord 18 A r hA hr hr' (fun i : {p // Admissible A false p} => i.1.scale) (fun i => i.1.firstLength)
        (fun i => i.1.firstMultiplicity) 0 (fun i => i.2.scale_nonneg) (fun i => i.2.firstLength_nonneg) (fun i => i.2.firstMultiplicity_mem_Icc) (fun i => i.2.scale_mul_add_firstLength_lt)
      have hF2 := hasUniformDerivBounds_logSincProfile_sub_one_coord 18 A r hA hr hr' (fun i : {p // Admissible A false p} => i.1.scale) (fun i => i.1.secondLength)
        (fun i => i.1.secondMultiplicity) 2 (fun i => i.2.scale_nonneg) (fun i => i.2.secondLength_nonneg) (fun i => i.2.secondMultiplicity_mem_Icc) (fun i => i.2.scale_mul_add_secondLength_lt)
      refine hasUniformDerivBounds_congr 18 _ _ (hasUniformDerivBounds_add 18 _ _ (hasUniformDerivBounds_add 18 _ _ hG1 hG2) (hasUniformDerivBounds_add 18 _ _ hF1 hF2)) ?_
      intro i x hx
      have g1 := two_log_add_selfInteractionTerm_eq (t := i.1.scale) hA0 i.2.firstLength_nonneg (abs_mul_mul_apply_le_of_mem_ball hx 0 i.2.firstMultiplicity_mem_Icc hr hr')
      have g2 := two_log_add_selfInteractionTerm_eq (t := i.1.scale) hA0 i.2.secondLength_nonneg (abs_mul_mul_apply_le_of_mem_ball hx 2 i.2.secondMultiplicity_mem_Icc hr hr')
      dsimp only [potential]
      rw [if_neg Bool.false_ne_true]
      unfold farInteractionTerm
      linarith
    · have hF := hasUniformDerivBounds_logSincProfile_sub_two_coords 18 A r hA hr hr' (fun i : {p // Admissible A true p} => i.1.scale) (fun i => i.1.firstLength)
        (fun i => i.1.secondLength) (fun i => i.1.firstMultiplicity) (fun i => i.1.secondMultiplicity) (fun i => i.2.scale_nonneg) (fun i => i.2.firstLength_nonneg)
        (fun i => i.2.secondLength_nonneg) (fun i => i.2.firstMultiplicity_mem_Icc) (fun i => i.2.secondMultiplicity_mem_Icc) (fun i => i.2.scale_mul_add_firstLength_lt) (fun i => i.2.scale_mul_add_secondLength_lt)
        (fun i => i.2.scale_mul_add_lengths_lt_of_coupled rfl)
      refine hasUniformDerivBounds_congr 18 _ _ (hasUniformDerivBounds_add 18 _ _ (hasUniformDerivBounds_add 18 _ _ hG1 hG2) hF) ?_
      intro i x hx
      have g1 := two_log_add_selfInteractionTerm_eq (t := i.1.scale) hA0 i.2.firstLength_nonneg (abs_mul_mul_apply_le_of_mem_ball hx 0 i.2.firstMultiplicity_mem_Icc hr hr')
      have g2 := two_log_add_selfInteractionTerm_eq (t := i.1.scale) hA0 i.2.secondLength_nonneg (abs_mul_mul_apply_le_of_mem_ball hx 2 i.2.secondMultiplicity_mem_Icc hr hr')
      dsimp only [potential]
      rw [if_pos rfl]
      unfold farInteractionTerm
      linarith
  obtain ⟨hsm, C, _, hC⟩ := hU
  exact ⟨C, fun p hp x hx => ⟨hsm ⟨p, hp⟩ x hx, fun j hj => by simpa using hC ⟨p, hp⟩ x hx j hj⟩⟩

end MonopoleEquations.PotentialComplexSecondDerivBounds
