import MonopoleEquations.BubblingCompactness.AnnulusSetIntegralBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusIntegralDecay
open AnnulusEnergyDecay

theorem integral_annulus_le_of_holeFillingInequality (u : RealFourSpace → ℝ) (z : RealFourSpace) (a b ε ρ C₁ θ CA δ C' : ℝ) (hθ : 0 < θ) (hCA : 0 < CA)
    (hC₁ : C₁ ≤ CA) (hδ : 0 < δ) (hC' : 0 < C')
    (hHF : ∀ (I : ℝ → ℝ) (R B : ℝ), 0 < R → 0 ≤ B → (∀ r ∈ Ioc 0 R, 0 ≤ I r) →
      MonotoneOn I (Ioc 0 R) →
      (∀ r ∈ Ioc 0 R, I ((16 : ℝ) ^ (-(θ / 2)) * r) ≤
        CA * (I r - I ((16 : ℝ) ^ (-(θ / 2)) * r)) + B * r ^ 2) →
      ∀ r ∈ Ioc 0 R, I r ≤ C' * (I R + B * R ^ 2) * (r / R) ^ (2 * δ))
    (ha : 0 < a) (hb : b ≤ 1) (hnn : ∀ x ∈ annulus z a b, 0 ≤ u x) (hi : IntegrableOn u (annulus z a b))
    (hE : (∫ y in annulus z a b, u y) ≤ ε) (hH : HoleFillingInequality u z a b C₁ θ) (h2a : 2 * a ≤ ρ)
    (hρb : 2 * ρ ≤ b) :
    (∫ y in annulus z (ρ / 2) (2 * ρ), u y) ≤ C' * (ε + CA) * (2 : ℝ) ^ (θ * δ) *
      ((a / ρ) ^ min (θ * δ) 1 + (ρ / b) ^ min (θ * δ) 1) := by
  have hρ : 0 < ρ := by linarith
  set R := min b (ρ ^ 2 / a) with hRdef
  have hRb : R ≤ b := min_le_left _ _
  have hRa : R ≤ ρ ^ 2 / a := min_le_right _ _
  have hR2 : 2 * ρ ≤ R := by
    refine le_min hρb ?_
    rw [le_div_iff₀ ha]; nlinarith
  have hR : 0 < R := by linarith
  set I : ℝ → ℝ := fun v => ∫ y in annulus z (ρ ^ 2 / v) v, u y with hIdef
  have hsub : ∀ v, 0 < v → v ≤ R → annulus z (ρ ^ 2 / v) v ⊆ annulus z a b := by
    intro v hv hvR
    refine annulus_subset_annulus ?_ (hvR.trans hRb)
    rw [le_div_iff₀ hv]
    have := (le_div_iff₀ ha).1 (hvR.trans hRa)
    linarith
  have hI0 : ∀ v, 0 < v → v ≤ ρ → I v = 0 := by
    intro v hv hvρ
    simp only [hIdef]
    rw [annulus_eq_empty_of_le, Measure.restrict_empty, integral_zero_measure]
    rw [le_div_iff₀ hv]; nlinarith
  have hImono : ∀ v w, 0 < v → v ≤ w → annulus z (ρ ^ 2 / v) v ⊆ annulus z (ρ ^ 2 / w) w := by
    intro v w hv hvw
    exact annulus_subset_annulus (div_le_div_of_nonneg_left (by positivity) hv hvw) hvw
  have hInn : ∀ v, 0 < v → v ≤ R → 0 ≤ I v := fun v hv hvR =>
    setIntegral_nonneg_of_subset hnn (isOpen_annulus _ _ _).measurableSet (hsub v hv hvR)
  have hImon : ∀ v w, 0 < v → v ≤ w → w ≤ R → I v ≤ I w := fun v w hv hvw hwR =>
    setIntegral_mono_set_of_nonneg hnn hi (isOpen_annulus _ _ _).measurableSet (hImono v w hv hvw)
      (hsub w (hv.trans_le hvw) hwR)
  have key : ∀ v, 0 < v → v ≤ R → I (v / 16) ≤ CA * (I v - I (v / 16)) + CA * v ^ θ := by
    intro v hv hvR
    have hvθ : 0 ≤ v ^ θ := Real.rpow_nonneg hv.le θ
    by_cases h16 : 16 * ρ ≤ v
    · have hsv := hsub v hv hvR
      have hp : 0 < 16 * ρ ^ 2 / v := by positivity
      have hab : 16 * ρ ^ 2 / v ≤ v / 16 := by
        rw [div_le_div_iff₀ hv (by norm_num)]; nlinarith
      have e1 : 16 * ρ ^ 2 / v / 16 = ρ ^ 2 / v := by field_simp
      have e2 : 16 * (v / 16) = v := by ring
      have hav : a ≤ ρ ^ 2 / v := by
        rw [le_div_iff₀ hv]
        have := (le_div_iff₀ ha).1 (hvR.trans hRa)
        linarith
      have h := hH (16 * ρ ^ 2 / v) (v / 16) (by rw [e1]; exact hav) hab
        (by rw [e2]; exact hvR.trans hRb)
      rw [e1, e2] at h
      have e3 : ρ ^ 2 / (v / 16) = 16 * ρ ^ 2 / v := by field_simp
      have hI16 : I (v / 16) = ∫ y in annulus z (16 * ρ ^ 2 / v) (v / 16), u y := by
        simp only [hIdef, e3]
      have hIv : I v = ∫ y in annulus z (ρ ^ 2 / v) v, u y := rfl
      have h3 := setIntegral_annulus_three_le u z hnn hi (p := ρ ^ 2 / v) (q := 16 * ρ ^ 2 / v) (w := v / 16)
        (m := v) (by rw [div_le_div_iff_of_pos_right hv]; nlinarith) hab (by linarith) hsv
      have hX := setIntegral_nonneg_of_subset hnn (isOpen_annulus z (ρ ^ 2 / v) (16 * ρ ^ 2 / v)).measurableSet
        ((annulus_subset_annulus le_rfl (by linarith)).trans hsv)
      have hY := setIntegral_nonneg_of_subset hnn (isOpen_annulus z (v / 16) v).measurableSet
        ((annulus_subset_annulus (by linarith) le_rfl).trans hsv)
      rw [hI16, hIv]
      have t1 : C₁ * ((∫ y in annulus z (ρ ^ 2 / v) (16 * ρ ^ 2 / v), u y) +
          ∫ y in annulus z (v / 16) v, u y) ≤ CA * ((∫ y in annulus z (ρ ^ 2 / v) v, u y) -
            ∫ y in annulus z (16 * ρ ^ 2 / v) (v / 16), u y) :=
        (mul_le_mul_of_nonneg_right hC₁ (add_nonneg hX hY)).trans
          (mul_le_mul_of_nonneg_left (by linarith) hCA.le)
      have t2 : C₁ * (v / 16) ^ θ ≤ CA * v ^ θ :=
        (mul_le_mul_of_nonneg_right hC₁ (Real.rpow_nonneg (by positivity) θ)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hθ.le)
            hCA.le)
      linarith
    · push Not at h16
      rw [hI0 (v / 16) (by positivity) (by linarith)]
      have := hInn v hv hvR
      have : 0 ≤ CA * v ^ θ := mul_nonneg hCA.le hvθ
      nlinarith
  set p := 2 / θ with hpdef
  have hp : 0 < p := by positivity
  set q : ℝ := (16 : ℝ) ^ (-(θ / 2)) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hqp : q ^ p = 1 / 16 := by
    rw [hqdef, ← Real.rpow_mul (by norm_num)]
    have : -(θ / 2) * p = -1 := by rw [hpdef]; field_simp
    rw [this, Real.rpow_neg_one]; norm_num
  have hθp : θ / 2 * p = 1 := by rw [hpdef]; field_simp
  set R' := R ^ (θ / 2) with hR'def
  have hR' : 0 < R' := Real.rpow_pos_of_pos hR _
  have hR'p : R' ^ p = R := by
    rw [hR'def, ← Real.rpow_mul hR.le, hθp, Real.rpow_one]
  have hsq : ∀ v ∈ Ioc 0 R', 0 < v ^ p ∧ v ^ p ≤ R := by
    intro v hv
    refine ⟨Real.rpow_pos_of_pos hv.1 p, ?_⟩
    rw [← hR'p]; exact Real.rpow_le_rpow hv.1.le hv.2 hp.le
  set J : ℝ → ℝ := fun v => I (v ^ p) with hJdef
  have hJnn : ∀ v ∈ Ioc 0 R', 0 ≤ J v := fun v hv => hInn _ (hsq v hv).1 (hsq v hv).2
  have hJmono : MonotoneOn J (Ioc 0 R') := by
    intro v hv w hw hvw
    exact hImon _ _ (hsq v hv).1 (Real.rpow_le_rpow hv.1.le hvw hp.le) (hsq w hw).2
  have hJkey : ∀ v ∈ Ioc 0 R', J (q * v) ≤ CA * (J v - J (q * v)) + CA * v ^ 2 := by
    intro v hv
    have e : (q * v) ^ p = v ^ p / 16 := by
      rw [Real.mul_rpow hq0 hv.1.le, hqp]; ring
    have e2 : (v ^ p) ^ θ = v ^ 2 := by
      rw [← Real.rpow_mul hv.1.le]
      have : p * θ = 2 := by rw [hpdef]; field_simp
      rw [this, Real.rpow_two]
    have := key _ (hsq v hv).1 (hsq v hv).2
    rw [e2] at this
    simp only [hJdef, e]
    exact this
  set r0 := (2 * ρ) ^ (θ / 2) with hr0def
  have hr0p : r0 ^ p = 2 * ρ := by
    rw [hr0def, ← Real.rpow_mul (by linarith), hθp, Real.rpow_one]
  have hr0 : r0 ∈ Ioc 0 R' :=
    ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_le_rpow (by linarith) hR2 (by positivity)⟩
  have hHF' := hHF J R' CA hR' hCA.le hJnn hJmono hJkey r0 hr0
  have eL : J r0 = ∫ y in annulus z (ρ / 2) (2 * ρ), u y := by
    simp only [hJdef, hIdef, hr0p]
    rw [show ρ ^ 2 / (2 * ρ) = ρ / 2 by
      rw [div_eq_div_iff (by positivity) (by norm_num)]; ring]
  have eR : J R' = I R := by simp only [hJdef, hR'p]
  have eR2 : R' ^ 2 = R ^ θ := by
    rw [hR'def, ← Real.rpow_natCast, ← Real.rpow_mul hR.le]; congr 1; push_cast; ring
  have ex : (r0 / R') ^ (2 * δ) = (2 : ℝ) ^ (θ * δ) * (ρ / R) ^ (θ * δ) := by
    rw [hr0def, hR'def, ← Real.div_rpow (by linarith) hR.le, ← Real.rpow_mul (by positivity),
      mul_div_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; ring
  rw [eL, eR, eR2, ex] at hHF'
  set df := min (θ * δ) 1 with hdf
  have hdf0 : 0 < df := lt_min (by positivity) one_pos
  have hρR1 : ρ / R ≤ 1 := by rw [div_le_one hR]; linarith
  have hm1 : (ρ / R) ^ (θ * δ) ≤ (ρ / R) ^ df :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hR) hρR1 (min_le_left _ _)
  have hm : (ρ / R) ^ df ≤ (a / ρ) ^ df + (ρ / b) ^ df := by
    rcases min_cases b (ρ ^ 2 / a) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hRdef, h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [hRdef, h]
      have : ρ / (ρ ^ 2 / a) = a / ρ := by field_simp
      rw [this]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (div_nonneg hρ.le (by linarith)) df)
  have hIR : I R ≤ ε :=
    (setIntegral_mono_set_of_nonneg hnn hi (isOpen_annulus z a b).measurableSet (hsub R hR le_rfl) subset_rfl).trans hE
  have hRθ : R ^ θ ≤ 1 := Real.rpow_le_one hR.le (hRb.trans hb) hθ.le
  have hε : 0 ≤ ε := (setIntegral_nonneg_of_subset hnn (isOpen_annulus z a b).measurableSet subset_rfl).trans hE
  have h2p : 0 ≤ (2 : ℝ) ^ (θ * δ) := by positivity
  calc (∫ y in annulus z (ρ / 2) (2 * ρ), u y) ≤
        C' * (I R + CA * R ^ θ) * ((2 : ℝ) ^ (θ * δ) * (ρ / R) ^ (θ * δ)) := hHF'
    _ ≤ C' * (ε + CA) * ((2 : ℝ) ^ (θ * δ) * ((a / ρ) ^ df + (ρ / b) ^ df)) := by
        have h1 : I R + CA * R ^ θ ≤ ε + CA := by
          have := mul_le_mul_of_nonneg_left hRθ hCA.le
          linarith
        have h2 : (2 : ℝ) ^ (θ * δ) * (ρ / R) ^ (θ * δ) ≤
            (2 : ℝ) ^ (θ * δ) * ((a / ρ) ^ df + (ρ / b) ^ df) :=
          mul_le_mul_of_nonneg_left (hm1.trans hm) h2p
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC'.le) h2 (by positivity)
          (by positivity)
    _ = C' * (ε + CA) * (2 : ℝ) ^ (θ * δ) * ((a / ρ) ^ df + (ρ / b) ^ df) := by ring

end AnnulusIntegralDecay
end MonopoleEquations
