import MonopoleEquations.CuspNeckDensities.CuspDepthTwistedCoordinate
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeTransplantCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

section
variable [Fact SmoothDiffeoFamilyClosure] {E E' A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma isSmoothDiffeoFamily_comp {W : Set E} {f f' : E → A → A} (h : IsSmoothDiffeoFamily W f) (h' : IsSmoothDiffeoFamily W f') :
    IsSmoothDiffeoFamily W (fun p => f' p ∘ f p) := by
  obtain ⟨hD⟩ := (inferInstance : Fact SmoothDiffeoFamilyClosure)
  obtain ⟨g, hg⟩ := h; obtain ⟨g', hg'⟩ := h'
  exact ⟨_, (@hD E ℝ A _ _ _ _ _ _ W f g f' g').1 hg hg'⟩

lemma isSmoothDiffeoFamily_comp_contDiffOn {W : Set E} {f : E → A → A} (h : IsSmoothDiffeoFamily W f) (W' : Set E') (c : E' → E)
    (hc : ContDiffOn ℝ ∞ c W') (hm : MapsTo c W' W) : IsSmoothDiffeoFamily W' (f ∘ c) := by
  obtain ⟨hD⟩ := (inferInstance : Fact SmoothDiffeoFamilyClosure)
  obtain ⟨g, hg⟩ := h
  exact ⟨_, (@hD E E' A _ _ _ _ _ _ W f g f g).2.2.1 W' c hc hm hg⟩
end

section
variable [Fact SmoothDiffeoFamilyOfRealCoord] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma isSmoothDiffeoFamily_of_re {W : Set E} (f : E → ℝ → ℝ) (h : IsSmoothDiffeoFamily W f) :
    IsSmoothDiffeoFamily W fun p (z : ℂ) => (f p z.re : ℂ) + z.im * I := by
  obtain ⟨hD⟩ := (inferInstance : Fact SmoothDiffeoFamilyOfRealCoord)
  exact (@hD E _ _ W).1 f h
lemma isSmoothDiffeoFamily_add_of_contDiffOn {W : Set E} (f : E → ℝ → ℝ) (h : ContDiffOn ℝ ∞ (fun q : E × ℝ => f q.1 q.2) (W ×ˢ univ)) :
    IsSmoothDiffeoFamily W (fun p (z : ℂ) => z + (f p z.im : ℝ)) ∧ IsSmoothDiffeoFamily W fun p (z : ℂ) => z + (f p z.re : ℝ) * I := by
  obtain ⟨hD⟩ := (inferInstance : Fact SmoothDiffeoFamilyOfRealCoord)
  exact (@hD E _ _ W).2 f h
end

theorem rampedModulus_spec (P : LengthIndependentData) (h : P.IsAdmissible) : ContDiff ℝ ∞ P.rampedModulus ∧ ∀ τ, P.baseModulus ≤ P.rampedModulus τ ∧ (0 ≤ τ → P.rampedModulus τ = P.baseModulus) ∧
    (τ ≤ -2 → P.rampedModulus τ = P.baseModulus * Real.exp (-τ - 1)) ∧ ∀ τ', |τ' - τ| ≤ 1 → P.rampedModulus τ' ≤ 3 * P.rampedModulus τ := by
  have h0 := ten_lt_baseModulus h
  have hρ := h.isSmoothPositivePart
  have hd : Differentiable ℝ P.cutoff := hρ.contDiff.differentiable (by simp)
  have m1 : Monotone P.cutoff := monotone_of_deriv_nonneg hd (fun s => (hρ.deriv_nonneg_and_le_one s).1)
  have m2 : Monotone (fun s => s - P.cutoff s) := monotone_of_deriv_nonneg (differentiable_id.sub hd)
    (fun s => by
      have e : HasDerivAt (fun x => x - P.cutoff x) (1 - deriv P.cutoff s) s := (hasDerivAt_id' s).sub (hd s).hasDerivAt
      rw [e.deriv]; linarith [(hρ.deriv_nonneg_and_le_one s).2])
  have hpos : ∀ s, 0 ≤ P.cutoff s := fun s => by
    rcases le_or_gt s (-1) with hs | hs
    · rw [hρ.eq_zero_of_le_neg_one s hs]
    · have := m1 hs.le; rw [hρ.eq_zero_of_le_neg_one (-1) le_rfl] at this; exact this
  refine ⟨contDiff_const.mul (Real.contDiff_exp.comp (hρ.contDiff.comp (by fun_prop))), fun τ => ⟨?_, ?_, ?_, ?_⟩⟩
  · show P.baseModulus ≤ P.baseModulus * Real.exp (P.cutoff (-τ - 1))
    have : 1 ≤ Real.exp (P.cutoff (-τ - 1)) := Real.one_le_exp (hpos _)
    nlinarith
  · exact fun hτ => rampedModulus_eq_baseModulus_of_nonneg h hτ
  · intro hτ; show P.baseModulus * Real.exp (P.cutoff (-τ - 1)) = _; rw [hρ.eq_self_of_one_le _ (by linarith)]
  · intro τ' hτ'
    show P.baseModulus * Real.exp (P.cutoff (-τ' - 1)) ≤ 3 * (P.baseModulus * Real.exp (P.cutoff (-τ - 1)))
    have hle : P.cutoff (-τ' - 1) ≤ P.cutoff (-τ - 1) + 1 := by
      have ha := abs_le.1 hτ'
      rcases le_or_gt (-τ' - 1) (-τ - 1) with hs | hs
      · linarith [m1 hs]
      · have := m2 hs.le; simp only at this; linarith
    have : Real.exp (P.cutoff (-τ' - 1)) ≤ 3 * Real.exp (P.cutoff (-τ - 1)) := by
      calc _ ≤ Real.exp (P.cutoff (-τ - 1) + 1) := Real.exp_le_exp.2 hle
        _ = Real.exp (P.cutoff (-τ - 1)) * Real.exp 1 := Real.exp_add _ _
        _ ≤ _ := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos (P.cutoff (-τ - 1))]
    nlinarith

section
variable [Fact ModulusTransitionPropertiesHold] [Fact BubbleTwistProperties] [Fact LatticeTransplantSmoothFamily] [Fact TwoArtanhHalfProperties] [Fact SmoothDiffeoFamilyClosure] [Fact SmoothDiffeoFamilyOfRealCoord]

theorem isSmoothDiffeoFamily_twistedCoordinate (P : LengthIndependentData) (h : P.IsAdmissible) : IsSmoothDiffeoFamily {p : ℝ × ℝ | 10 < p.1} fun p => P.twistedCoordinate p.1 p.2 := by
  have hN := (Fact.out : ModulusTransitionPropertiesHold) P h
  have h0 := ten_lt_baseModulus h
  have h1 : IsSmoothDiffeoFamily largeModulusDomain (fun p : ℝ × ℝ => P.modulusChange P.baseModulus p.1) :=
    isSmoothDiffeoFamily_comp_contDiffOn ⟨_, hN.isSmoothDiffeomorphFamily⟩ largeModulusDomain (fun p : ℝ × ℝ => (P.baseModulus, p.1)) (by fun_prop)
      (fun p hp => ⟨h0, hp⟩)
  exact isSmoothDiffeoFamily_comp h1 ⟨_, (latticeTransplant_scaledBubbleTwist_spec P.twists).1⟩

theorem isSmoothDiffeoFamily_shearedCoordinate (P : LengthIndependentData) (h : P.IsAdmissible) : IsSmoothDiffeoFamily {p : ℝ × ℝ | 10 < p.1} fun p => P.shearedCoordinate p.1 p.2 := by
  have h1 : IsSmoothDiffeoFamily largeModulusDomain (fun p : ℝ × ℝ => P.twistedCoordinate p.1 (1 - p.2)) :=
    isSmoothDiffeoFamily_comp_contDiffOn (isSmoothDiffeoFamily_twistedCoordinate P h) largeModulusDomain (fun p : ℝ × ℝ => (p.1, 1 - p.2)) (by fun_prop) (fun p hp => hp)
  have hg := P.twists.contDiff_angularTwist
  have h2 := (isSmoothDiffeoFamily_add_of_contDiffOn (W := largeModulusDomain) (fun p : ℝ × ℝ => fun y => p.2 * p.1 / 2 * P.twists.angularTwist y) (by fun_prop)).1
  exact isSmoothDiffeoFamily_comp h1 h2

end
end MonopoleEquations.LatticeTransplantCoordinates
