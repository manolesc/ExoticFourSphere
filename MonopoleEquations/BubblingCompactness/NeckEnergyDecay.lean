import MonopoleEquations.BubblingCompactness.SmallEnergyAnnulusBound
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusEnergyDecay

theorem ball_subset_annulus {y z x : RealFourSpace} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ‖y - z‖ = ρ)
    (hx : x ∈ ball y (ρ / 4)) : ball x (ρ / 4) ⊆ annulus z (ρ / 2) (2 * ρ) := by
  intro w hw
  rw [mem_annulus]; rw [mem_ball] at hx hw
  have h1 : dist y z = ρ := by rw [dist_eq_norm, hρ]
  have a1 := dist_triangle w x z
  have a2 := dist_triangle x y z
  have a3 := dist_triangle y x z
  have a4 := dist_triangle x w z
  have c1 := dist_comm x y
  have c2 := dist_comm x w
  constructor <;> linarith

theorem annulus_subset_ball (z : RealFourSpace) (a b : ℝ) : annulus z a b ⊆ ball z b := sdiff_subset

end AnnulusEnergyDecay

open AnnulusEnergyDecay in
set_option maxHeartbeats 1000000 in
theorem neckEnergyDecay [Fact AnnulusJetEnergyBoundByEnds] [Fact MonotoneHoleFillingDecay] [Fact FieldEpsilonRegularity] [Fact HigherInteriorEstimates] :
    NeckJetPowerDecay := by
  intro r s V _ _ _ P τ hP K κ
  obtain ⟨εA, CA, hεA, hCA, hAE⟩ := (Fact.out : AnnulusJetEnergyBoundByEnds) r s V P τ hP K κ
  obtain ⟨εE, CE, hεE, hCE, hER⟩ := (Fact.out : FieldEpsilonRegularity) r s V P τ hP K
  obtain ⟨δ, C', hδ, hδ1, hC', hHF⟩ :=
    (Fact.out : MonotoneHoleFillingDecay) CA (1 / 4) (by norm_num) (by norm_num)
  refine ⟨min εA εE, δ, lt_min hεA hεE, hδ, hδ1, fun k => ?_⟩
  obtain ⟨CH, hCH, hHR⟩ := (Fact.out : HigherInteriorEstimates) r s V P τ hP K k
  set ε := min εA εE with hεdef
  set C1 := 2 * C' * (ε + CA) with hC1
  set C2 := κ ^ 4 + CE * (κ ^ 6 + 256 * C1) with hC2
  set C5 := 1 + 2 * C2 with hC5
  have hε0 : 0 < ε := lt_min hεA hεE
  have hC1p : 0 < C1 := by positivity
  have hC2p : 0 < C2 := by positivity
  have hC5p : 1 ≤ C5 := by linarith
  refine ⟨CH * C2 * (C5 + 4) ^ (2 * k), by positivity, ?_⟩
  intro D z a b hD ha hb hU he hF hBg hi hE y h2a hyb
  set ρ := ‖y - z‖ with hρdef
  have hρ : 0 < ρ := by linarith
  have hb0 : 0 < b := by linarith
  set m := (a / ρ) ^ δ + (ρ / b) ^ δ with hmdef
  have hE2 : D.energy P (annulus z (ρ / 2) (2 * ρ)) ≤ C1 * m :=
    energy_annulus_le_of_small_energy P τ K κ εA CA hCA hAE δ C' hδ hδ1 hC' hHF D z a b ε ρ hD ha hb hU he hF
      (backgroundJetBoundOn_mono P τ D hBg (by omega) subset_rfl le_rfl) hi hE (min_le_left _ _) h2a
      (by linarith)
  have hρ1 : ρ ≤ 1 := by linarith
  have hρb1 : ρ / b ≤ 1 := by rw [div_le_one hb0]; linarith
  have haρ1 : a / ρ ≤ 1 := by rw [div_le_one hρ]; linarith
  have hm0 : 0 ≤ m := by positivity
  have hm2 : m ≤ 2 := by
    have h1 := Real.rpow_le_one (by positivity) haρ1 hδ.le
    have h2 := Real.rpow_le_one (div_nonneg hρ.le hb0.le) hρb1 hδ.le
    linarith
  have hρm : ρ ≤ m := by
    have h1 : ρ ≤ ρ / b := by rw [le_div_iff₀ hb0]; nlinarith
    have h2 : (ρ / b) ^ (1 : ℝ) ≤ (ρ / b) ^ δ :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hb0) hρb1 hδ1
    rw [Real.rpow_one] at h2
    have h3 : 0 ≤ (a / ρ) ^ δ := by positivity
    linarith
  have hρ4 : ρ ^ 4 ≤ m := (pow_le_of_le_one hρ.le hρ1 (by norm_num)).trans hρm
  have hρ6 : ρ ^ 6 ≤ m := (pow_le_of_le_one hρ.le hρ1 (by norm_num)).trans hρm
  have hw1 : 1 ≤ m / ρ ^ 4 := by rw [le_div_iff₀ (by positivity)]; linarith
  set X := C2 * m / ρ ^ 4 with hXdef
  have hX : 0 ≤ X := by positivity
  have hAnn : annulus z (ρ / 2) (2 * ρ) ⊆ annulus z a b := annulus_subset_annulus (by linarith) (by linarith)
  have hjet : ∀ x ∈ ball y (ρ / 4), D.jetNormSq P 0 x ≤ X := by
    intro x hx
    have hsub := ball_subset_annulus hρ rfl hx
    have hsub' := hsub.trans hAnn
    have hEx : D.energy P (ball x (ρ / 4)) ≤ C1 * m :=
      (energy_mono P D hsub (hi.mono_set hAnn)).trans hE2
    have h := hER D x (ρ / 4) κ hD (by positivity) (by linarith) (hsub'.trans hU)
      (frameBoundedOn_mono hF (hsub'.trans (annulus_subset_ball z a b)) le_rfl)
      (backgroundJetBoundOn_mono P τ D hBg (by omega) hsub' le_rfl) (hi.mono_set hsub')
      ((energy_mono P D hsub' hi).trans (hE.trans (min_le_right _ _)))
    have e1 : (ρ / 4) ^ 2 ≤ m / ρ ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      have : (ρ / 4) ^ 2 * ρ ^ 4 = ρ ^ 6 / 16 := by ring
      rw [this]; linarith
    have e2 : D.energy P (ball x (ρ / 4)) / (ρ / 4) ^ 4 ≤ 256 * C1 * (m / ρ ^ 4) := by
      have : D.energy P (ball x (ρ / 4)) / (ρ / 4) ^ 4 = 256 * (D.energy P (ball x (ρ / 4)) / ρ ^ 4) := by
        field_simp; ring
      rw [this]
      have h' : D.energy P (ball x (ρ / 4)) / ρ ^ 4 ≤ C1 * m / ρ ^ 4 :=
        div_le_div_of_nonneg_right hEx (by positivity)
      have : 256 * C1 * (m / ρ ^ 4) = 256 * (C1 * m / ρ ^ 4) := by ring
      rw [this]; linarith
    have hκ6 : 0 ≤ κ ^ 6 := by positivity
    calc D.jetNormSq P 0 x ≤ CE * (κ ^ 6 * (ρ / 4) ^ 2 + D.energy P (ball x (ρ / 4)) / (ρ / 4) ^ 4) := h
      _ ≤ CE * (κ ^ 6 * (m / ρ ^ 4) + 256 * C1 * (m / ρ ^ 4)) := by gcongr
      _ ≤ C2 * (m / ρ ^ 4) := by
          have : 0 ≤ κ ^ 4 * (m / ρ ^ 4) := by positivity
          rw [hC2]; nlinarith
      _ = X := by rw [hXdef]; ring
  set t := Real.sqrt (Real.sqrt X) with htdef
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htX : t ^ 4 = X := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, htdef, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hX]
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
  have h := hHR D y (ρ / 4) t hD (by positivity) (by linarith) (hsubY.trans hU)
    (frameBoundedOn_mono hF (hsubY.trans (annulus_subset_ball z a b)) (by norm_num))
    (backgroundJetBoundOn_mono P τ D hBg le_rfl hsubY hκt) (fun x hx => (hjet x hx).trans htX.ge)
  have hT : t + 1 / (ρ / 4) ≤ (C5 + 4) / ρ := by
    have : 1 / (ρ / 4) = 4 / ρ := by field_simp
    rw [this, add_div]; linarith
  have hT' : (t + 1 / (ρ / 4)) ^ (2 * k) ≤ ((C5 + 4) / ρ) ^ (2 * k) :=
    pow_le_pow_left₀ (by positivity) hT _
  calc D.jetNormSq P k y ≤ CH * t ^ 4 * (t + 1 / (ρ / 4)) ^ (2 * k) := h
    _ ≤ CH * X * ((C5 + 4) / ρ) ^ (2 * k) := by rw [htX]; gcongr
    _ = CH * C2 * (C5 + 4) ^ (2 * k) * m / ρ ^ (2 * k + 4) := by
        rw [hXdef, div_pow, pow_add]; field_simp

instance instFactNeckEnergyDecay
    [Fact AnnulusJetEnergyBoundByEnds] [Fact MonotoneHoleFillingDecay] [Fact FieldEpsilonRegularity] [Fact HigherInteriorEstimates] : Fact NeckJetPowerDecay :=
  ⟨neckEnergyDecay⟩

end MonopoleEquations
