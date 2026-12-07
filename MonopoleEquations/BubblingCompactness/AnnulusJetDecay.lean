import MonopoleEquations.BubblingCompactness.HoleFillingAnnulusDecay
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open AnnulusEnergyDecay AnnulusIntegralDecay in
set_option maxHeartbeats 1000000 in
theorem annulusJetDecay [Fact MonotoneHoleFillingDecay] [Fact SmallEnergyRegularity] [Fact HigherJetRegularity] [Fact JetInequalitiesRestrictLocalLimit] :
    AnnulusJetDecay := by
  intro K κ C₁ θ C hθ
  obtain ⟨εE, CE, hεE, hCE, hER⟩ := (Fact.out : SmallEnergyRegularity) K C
  have hrestrict := (Fact.out : JetInequalitiesRestrictLocalLimit)
  set CA := max C₁ 1 with hCAdef
  have hCA : 0 < CA := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hq1 : (16 : ℝ) ^ (-(θ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq0 : 0 < (16 : ℝ) ^ (-(θ / 2)) := by positivity
  obtain ⟨δ, C', hδ, _hδ1, hC', hHF⟩ := (Fact.out : MonotoneHoleFillingDecay) CA _ hq0 hq1
  set df := min (θ * δ) 1 with hdf
  have hdf0 : 0 < df := lt_min (by positivity) one_pos
  have hdf1 : df ≤ 1 := min_le_right _ _
  refine ⟨εE, df, hεE, hdf0, hdf1, fun k => ?_⟩
  obtain ⟨CH, hCH, hHR⟩ := (Fact.out : HigherJetRegularity) K C k
  set ε := εE with hεdef
  set C1 := C' * (ε + CA) * (2 : ℝ) ^ (θ * δ) with hC1
  have hε0 : 0 < ε := hεE
  have hC1p : 0 < C1 := by positivity
  set C2 := κ ^ 4 + CE * (κ ^ 6 + 256 * C1) with hC2
  set C5 := 1 + 2 * C2 with hC5
  have hC2p : 0 < C2 := by positivity
  have hC5p : 1 ≤ C5 := by linarith
  refine ⟨CH * C2 * (C5 + 4) ^ (2 * k), by positivity, ?_⟩
  intro e j z a b ha hb hF hBS hi hE hH y h2a hyb
  have hnn : ∀ x ∈ annulus z a b, 0 ≤ j 0 x := hBS.nonneg 0
  set ρ := ‖y - z‖ with hρdef
  have hρ : 0 < ρ := by linarith
  have hb0 : 0 < b := by linarith
  set m := (a / ρ) ^ df + (ρ / b) ^ df with hmdef
  have hE2 : (∫ w in annulus z (ρ / 2) (2 * ρ), j 0 w) ≤ C1 * m :=
    integral_annulus_le_of_holeFillingInequality (j 0) z a b ε ρ C₁ θ CA δ C' hθ hCA (le_max_left _ _) hδ hC' hHF ha hb hnn hi hE hH
      h2a (by linarith)
  have hρ1 : ρ ≤ 1 := by linarith
  have hρb1 : ρ / b ≤ 1 := by rw [div_le_one hb0]; linarith
  have haρ1 : a / ρ ≤ 1 := by rw [div_le_one hρ]; linarith
  have hm0 : 0 ≤ m := by positivity
  have hm2 : m ≤ 2 := by
    have h1 := Real.rpow_le_one (by positivity) haρ1 hdf0.le
    have h2 := Real.rpow_le_one (div_nonneg hρ.le hb0.le) hρb1 hdf0.le
    linarith
  have hρm : ρ ≤ m := by
    have h1 : ρ ≤ ρ / b := by rw [le_div_iff₀ hb0]; nlinarith
    have h2 : (ρ / b) ^ (1 : ℝ) ≤ (ρ / b) ^ df :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hb0) hρb1 hdf1
    rw [Real.rpow_one] at h2
    have h3 : 0 ≤ (a / ρ) ^ df := by positivity
    linarith
  have hρ6 : ρ ^ 6 ≤ m := (pow_le_of_le_one hρ.le hρ1 (by norm_num)).trans hρm
  set X := C2 * m / ρ ^ 4 with hXdef
  have hX : 0 ≤ X := by positivity
  have hAnn : annulus z (ρ / 2) (2 * ρ) ⊆ annulus z a b := annulus_subset_annulus (by linarith) (by linarith)
  have hjet : ∀ x ∈ ball y (ρ / 4), j 0 x ≤ X := by
    intro x hx
    have hsub := ball_subset_annulus hρ rfl hx
    have hsub' := hsub.trans hAnn
    have hEx : (∫ w in ball x (ρ / 4), j 0 w) ≤ C1 * m :=
      (setIntegral_mono_set_of_nonneg hnn hi (isOpen_annulus z (ρ / 2) (2 * ρ)).measurableSet hsub hAnn).trans hE2
    have h := hER e j x (ρ / 4) κ (by positivity) (by linarith) (frameBoundedOn_mono hF hsub' le_rfl)
      ((hrestrict C k κ e j (annulus z a b)).1 hBS (ball x (ρ / 4)) hsub' isOpen_ball 0 (Nat.zero_le k) κ le_rfl)
      (hi.mono_set hsub')
      ((setIntegral_mono_set_of_nonneg hnn hi (isOpen_annulus z a b).measurableSet hsub' subset_rfl).trans hE)
    have e1 : (ρ / 4) ^ 2 ≤ m / ρ ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      have : (ρ / 4) ^ 2 * ρ ^ 4 = ρ ^ 6 / 16 := by ring
      rw [this]; linarith
    have e2 : (∫ w in ball x (ρ / 4), j 0 w) / (ρ / 4) ^ 4 ≤ 256 * C1 * (m / ρ ^ 4) := by
      have : (∫ w in ball x (ρ / 4), j 0 w) / (ρ / 4) ^ 4 =
          256 * ((∫ w in ball x (ρ / 4), j 0 w) / ρ ^ 4) := by
        field_simp; ring
      rw [this]
      have h' : (∫ w in ball x (ρ / 4), j 0 w) / ρ ^ 4 ≤ C1 * m / ρ ^ 4 :=
        div_le_div_of_nonneg_right hEx (by positivity)
      have : 256 * C1 * (m / ρ ^ 4) = 256 * (C1 * m / ρ ^ 4) := by ring
      rw [this]; linarith
    have hκ6 : 0 ≤ κ ^ 6 := by positivity
    calc j 0 x ≤ CE * (κ ^ 6 * (ρ / 4) ^ 2 + (∫ w in ball x (ρ / 4), j 0 w) / (ρ / 4) ^ 4) := h
      _ ≤ CE * (κ ^ 6 * (m / ρ ^ 4) + 256 * C1 * (m / ρ ^ 4)) := by gcongr
      _ ≤ C2 * (m / ρ ^ 4) := by
          have : 0 ≤ κ ^ 4 * (m / ρ ^ 4) := by positivity
          rw [hC2]; nlinarith
      _ = X := by rw [hXdef]; ring
  set t := √(√X) with htdef
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htX : t ^ 4 = X := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, htdef, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hX]
  have hw1 : 1 ≤ m / ρ ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have : ρ ^ 4 ≤ m := (pow_le_of_le_one hρ.le hρ1 (by norm_num)).trans hρm
    linarith
  have hκt : κ ≤ t := by
    rcases le_or_gt κ 0 with h | h
    · linarith
    · refine (pow_le_pow_iff_left₀ h.le ht0 (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
      rw [htX, hXdef, mul_div_assoc]
      have : κ ^ 4 ≤ C2 := by rw [hC2]; exact le_add_of_nonneg_right (by positivity)
      nlinarith
  have htC : t ≤ C5 / ρ := by
    refine (pow_le_pow_iff_left₀ ht0 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [htX, hXdef, div_pow]
    have h1 : C5 ≤ C5 ^ 4 := le_self_pow₀ hC5p (by norm_num)
    have h2 : C2 * m ≤ C5 ^ 4 := by
      have := mul_le_mul_of_nonneg_left hm2 hC2p.le
      have h5 : C5 = 1 + 2 * C2 := hC5
      linarith
    exact div_le_div_of_nonneg_right h2 (by positivity)
  have hsubY := (ball_subset_annulus hρ rfl (mem_ball_self (by positivity : (0 : ℝ) < ρ / 4))).trans hAnn
  have h := hHR e j y (ρ / 4) t (by positivity) (by linarith) (frameBoundedOn_mono hF hsubY (by norm_num))
    ((hrestrict C k κ e j (annulus z a b)).1 hBS (ball y (ρ / 4)) hsubY isOpen_ball k le_rfl t hκt)
    (fun x hx => (hjet x hx).trans htX.ge)
  have hT : t + 1 / (ρ / 4) ≤ (C5 + 4) / ρ := by
    have : 1 / (ρ / 4) = 4 / ρ := by field_simp
    rw [this, add_div]; linarith
  have hT' : (t + 1 / (ρ / 4)) ^ (2 * k) ≤ ((C5 + 4) / ρ) ^ (2 * k) :=
    pow_le_pow_left₀ (by positivity) hT _
  calc j k y ≤ CH * t ^ 4 * (t + 1 / (ρ / 4)) ^ (2 * k) := h
    _ ≤ CH * X * ((C5 + 4) / ρ) ^ (2 * k) := by rw [htX]; gcongr
    _ = CH * C2 * (C5 + 4) ^ (2 * k) * m / ρ ^ (2 * k + 4) := by
        rw [hXdef, div_pow, pow_add]; field_simp

instance instFactAnnulusJetDecay
    [Fact MonotoneHoleFillingDecay] [Fact SmallEnergyRegularity] [Fact HigherJetRegularity] [Fact JetInequalitiesRestrictLocalLimit] : Fact AnnulusJetDecay :=
  ⟨annulusJetDecay⟩

end MonopoleEquations
