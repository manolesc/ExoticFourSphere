import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace OnePlusRpowCalculus

lemma neg_mul_one_add_rpow_le (p f h l g Kw : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hf : 0 ≤ f) (hh : 0 ≤ h)
    (hg : g ≤ 4 * f * h) (hl : 4 * (1 - p) * h - Kw * (1 + f) ≤ l) :
    -(p * Kw * (1 + f) ^ p) ≤
      p * (1 + f) ^ (p - 1) * l + p * (p - 1) * (1 + f) ^ (p - 2) * g := by
  have ha : 0 < 1 + f := by linarith
  have e2 : (1 + f) ^ (p - 1) = (1 + f) ^ (p - 2) * (1 + f) := by
    rw [← Real.rpow_add_one ha.ne']; congr 1; ring
  have e1 : (1 + f) ^ p = (1 + f) ^ (p - 1) * (1 + f) := by
    rw [← Real.rpow_add_one ha.ne']; congr 1; ring
  rw [e1, e2]
  have hC : 0 < (1 + f) ^ (p - 2) := Real.rpow_pos_of_pos ha _
  generalize (1 + f) ^ (p - 2) = C at hC
  have hq : 0 ≤ 1 - p := by linarith
  have h1 : (1 - p) * g ≤ (1 - p) * (4 * (1 + f) * h) := by
    apply mul_le_mul_of_nonneg_left _ hq
    have : 4 * f * h ≤ 4 * (1 + f) * h := by nlinarith
    linarith
  have h2 : (1 + f) * (4 * (1 - p) * h - Kw * (1 + f)) ≤ (1 + f) * l :=
    mul_le_mul_of_nonneg_left hl ha.le
  have h3 : 0 ≤ (1 + f) * l - (1 - p) * g + Kw * (1 + f) * (1 + f) := by nlinarith
  have h4 := mul_nonneg (mul_pos hp0 hC).le h3
  nlinarith

def onePlusRpow (q : ℝ) (s : ℝ) : ℝ := (1 + s) ^ q

lemma hasDerivAt_onePlusRpow (q s : ℝ) (hs : s ∈ Ioi (-1 : ℝ)) :
    HasDerivAt (onePlusRpow q) (q * (1 + s) ^ (q - 1)) s := by
  have hs' : (1 + s) ≠ 0 := by
    have : -1 < s := hs
    intro h0; linarith
  have := ((hasDerivAt_id s).const_add 1).rpow_const (p := q) (Or.inl hs')
  show HasDerivAt (fun y => (1 + y) ^ q) _ s
  simpa using this

lemma deriv_onePlusRpow (q s : ℝ) (hs : s ∈ Ioi (-1 : ℝ)) :
    deriv (onePlusRpow q) s = q * (1 + s) ^ (q - 1) := (hasDerivAt_onePlusRpow q s hs).deriv

lemma deriv_deriv_onePlusRpow (q s : ℝ) (hs : s ∈ Ioi (-1 : ℝ)) :
    deriv (deriv (onePlusRpow q)) s = q * (q - 1) * (1 + s) ^ (q - 2) := by
  have hev : deriv (onePlusRpow q) =ᶠ[𝓝 s] fun t => q * onePlusRpow (q - 1) t := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    rw [deriv_onePlusRpow q t ht]; rfl
  rw [hev.deriv_eq, ((hasDerivAt_onePlusRpow (q - 1) s hs).const_mul q).deriv]
  have : q - 1 - 1 = q - 2 := by ring
  rw [this]; ring

lemma contDiffOn_onePlusRpow (q : ℝ) : ContDiffOn ℝ ∞ (onePlusRpow q) (Ioi (-1 : ℝ)) := by
  have h1 : ContDiffOn ℝ ∞ (fun s : ℝ => 1 + s) (Ioi (-1 : ℝ)) :=
    (contDiff_const.add contDiff_id).contDiffOn
  exact h1.rpow_const_of_ne fun s hs => by
    have : -1 < s := hs
    intro h0; linarith

end OnePlusRpowCalculus

open OnePlusRpowCalculus in
theorem removablePointSingularitySqNorm [Fact FrameSumSecondDerivRules] [Fact SubsolutionBoundedNearPuncture] : RemovablePointSingularitySqNorm := by
  intro e f h R K δ hR hδ hδ1 he hf H
  have hlap : FrameSumSecondDerivRules := Fact.out
  have hrem : SubsolutionBoundedNearPuncture := Fact.out
  obtain ⟨R', hR'⟩ : ∃ R', R' = min R 1 := ⟨_, rfl⟩
  have hR'0 : 0 < R' := by rw [hR']; exact lt_min hR one_pos
  have hR'R : R' ≤ R := by rw [hR']; exact min_le_left _ _
  have hR'1 : R' ≤ 1 := by rw [hR']; exact min_le_right _ _
  have hsub : ball (0 : RealFourSpace) R' ⊆ ball 0 R := ball_subset_ball hR'R
  have hsub' : ball (0 : RealFourSpace) R' \ {0} ⊆ ball 0 R \ {0} := sdiff_subset_sdiff_left hsub
  have hopen : IsOpen (ball (0 : RealFourSpace) R' \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have heR' : e.IsSmoothOn (ball 0 R') :=
    ⟨isOpen_ball, he.contDiffOn.mono hsub, fun x hx => he.isInvertible x (hsub hx)⟩
  have heU : e.IsSmoothOn (ball 0 R' \ {0}) :=
    ⟨hopen, heR'.contDiffOn.mono sdiff_subset, fun x hx => heR'.isInvertible x hx.1⟩
  have hfU : ContDiffOn ℝ ∞ f (ball 0 R' \ {0}) := hf.mono hsub'
  have hne : ∃ y : RealFourSpace, y ∈ ball (0 : RealFourSpace) R' \ {0} := by
    obtain ⟨y, hy0, hyr⟩ : ∃ y : RealFourSpace, y ≠ 0 ∧ ‖y‖ < R' := by
      refine ⟨(R' / 2) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ), ?_, ?_⟩
      · simp [hR'0.ne']
      · simp [norm_smul, abs_of_pos hR'0]; linarith
    exact ⟨y, by simpa using hyr, by simpa using hy0⟩
  have hK : 0 ≤ K := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨h1, -, h3, -, -⟩ := H y (hsub' hy)
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 (by simpa using hy.2)
    have hw : 0 < ‖y‖ ^ (2 * δ - 4) := Real.rpow_pos_of_pos hy0 _
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) hw
    linarith
  obtain ⟨p, hp⟩ : ∃ p, p = 1 / 2 + δ / 8 := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; linarith
  have hp1 : p ≤ 1 := by rw [hp]; linarith
  have hp2 : 1 ≤ 2 * p := by rw [hp]; linarith
  have hq : 4 * (1 - p) = 2 - δ / 2 := by rw [hp]; ring
  have hmaps : MapsTo f (ball 0 R' \ {0}) (Ioi (-1 : ℝ)) := fun y hy => by
    have := (H y (hsub' hy)).1
    show (-1 : ℝ) < f y
    linarith
  have hchain := (hlap e (ball 0 R' \ {0}) heU).2.2.1 f (onePlusRpow p) (Ioi (-1 : ℝ)) isOpen_Ioi
    (contDiffOn_onePlusRpow p) hfU hmaps
  have hu : ContDiffOn ℝ ∞ (fun y => onePlusRpow p (f y)) (ball 0 R' \ {0}) :=
    (contDiffOn_onePlusRpow p).comp hfU hmaps
  have hbd : ∀ y ∈ ball (0 : RealFourSpace) R' \ {0}, 0 ≤ onePlusRpow p (f y) ∧
      onePlusRpow p (f y) ≤ (1 + K) * ‖y‖ ^ (δ / 2 - 2) ∧
      -((1 + K) * ‖y‖ ^ (δ / 2 - 2) * onePlusRpow p (f y)) ≤ frameSumSecondDeriv e (fun y => onePlusRpow p (f y)) y := by
    intro y hy
    obtain ⟨hf0, hh0, hfK, hg, hl⟩ := H y (hsub' hy)
    have hr0 : 0 < ‖y‖ := norm_pos_iff.2 (by simpa using hy.2)
    have hr1 : ‖y‖ ≤ 1 := by
      have : ‖y‖ < R' := by simpa using hy.1
      linarith
    have ha : 0 < 1 + f y := by linarith
    have hu0 : 0 ≤ onePlusRpow p (f y) := Real.rpow_nonneg ha.le _
    have hW : 1 ≤ ‖y‖ ^ (2 * δ - 4) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by linarith)
    have hW0 : 0 ≤ ‖y‖ ^ (2 * δ - 4) := by linarith
    have hub : 1 + f y ≤ (1 + K) * ‖y‖ ^ (2 * δ - 4) := by nlinarith
    have hexp : δ / 2 - 2 ≤ (2 * δ - 4) * p := by rw [hp]; nlinarith
    have hu1 : onePlusRpow p (f y) ≤ (1 + K) * ‖y‖ ^ (δ / 2 - 2) := by
      calc onePlusRpow p (f y) ≤ ((1 + K) * ‖y‖ ^ (2 * δ - 4)) ^ p :=
            Real.rpow_le_rpow ha.le hub hp0.le
        _ = (1 + K) ^ p * ‖y‖ ^ ((2 * δ - 4) * p) := by
            rw [Real.mul_rpow (by linarith) hW0, ← Real.rpow_mul hr0.le]
        _ ≤ (1 + K) * ‖y‖ ^ (δ / 2 - 2) := by
            apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hexp)
              (Real.rpow_nonneg hr0.le _) (by linarith)
            calc (1 + K) ^ p ≤ (1 + K) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) hp1
              _ = 1 + K := Real.rpow_one _
    refine ⟨hu0, hu1, ?_⟩
    have hfy : f y ∈ Ioi (-1 : ℝ) := hmaps hy
    rw [(hchain y hy).1, deriv_onePlusRpow p _ hfy, deriv_deriv_onePlusRpow p _ hfy]
    have hk := neg_mul_one_add_rpow_le p (f y) (h y) (frameSumSecondDeriv e f y) (frameGradientSq e f y) (K * ‖y‖ ^ (δ - 2)) hp0 hp1 hf0 hh0 hg
      (by rw [hq]; exact hl)
    have hcmp : p * (K * ‖y‖ ^ (δ - 2)) ≤ (1 + K) * ‖y‖ ^ (δ / 2 - 2) := by
      have h1 : ‖y‖ ^ (δ - 2) ≤ ‖y‖ ^ (δ / 2 - 2) :=
        Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
      have h0 : 0 ≤ ‖y‖ ^ (δ - 2) := Real.rpow_nonneg hr0.le _
      have h2 : p * K ≤ 1 + K := by nlinarith
      calc p * (K * ‖y‖ ^ (δ - 2)) = (p * K) * ‖y‖ ^ (δ - 2) := by ring
        _ ≤ (1 + K) * ‖y‖ ^ (δ / 2 - 2) :=
            mul_le_mul h2 h1 h0 (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hcmp hu0
    have hpw : onePlusRpow p (f y) = (1 + f y) ^ p := rfl
    rw [hpw] at hmul ⊢
    linarith
  obtain ⟨ρ, M, hρ, hM⟩ := hrem e (fun y => onePlusRpow p (f y)) R' (1 + K) (δ / 2) hR'0 (by linarith)
    (by linarith) heR' hu hbd
  refine ⟨min ρ R', M ^ 2, lt_min hρ hR'0, fun y hy => ?_⟩
  have hyb : ‖y‖ < min ρ R' := by simpa using hy.1
  have hy1 : y ∈ ball (0 : RealFourSpace) ρ \ {0} :=
    ⟨by simpa using hyb.trans_le (min_le_left _ _), hy.2⟩
  have hy2 : y ∈ ball (0 : RealFourSpace) R' \ {0} :=
    ⟨by simpa using hyb.trans_le (min_le_right _ _), hy.2⟩
  have hf0 := (H y (hsub' hy2)).1
  have ha : 0 < 1 + f y := by linarith
  have hMy : (1 + f y) ^ p ≤ M := hM y hy1
  have hu0 : 0 ≤ (1 + f y) ^ p := Real.rpow_nonneg ha.le _
  calc f y ≤ (1 + f y) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
    _ ≤ (1 + f y) ^ (2 * p) := Real.rpow_le_rpow_of_exponent_le (by linarith) hp2
    _ = (1 + f y) ^ p * (1 + f y) ^ p := by rw [two_mul, Real.rpow_add ha]
    _ ≤ M ^ 2 := by nlinarith

instance instFactRemovablePointSingularitySqNorm [Fact FrameSumSecondDerivRules] [Fact SubsolutionBoundedNearPuncture] :
    Fact RemovablePointSingularitySqNorm := ⟨removablePointSingularitySqNorm⟩

end MonopoleEquations
