import MonopoleEquations.BubblingCompactness.AnnulusEnergyBasic
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusEnergyDecay
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem energy_annulus_le_of_small_energy (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (K κ εA CA : ℝ) (hCA : 0 < CA)
    (hAE : ∀ (D : LocalConfiguration r s V) (z : RealFourSpace) (a b : ℝ), D.IsSmooth → 0 < a → a ≤ b → 16 * b ≤ 1 →
      annulus z (a / 16) (16 * b) ⊆ D.domain → D.frame.IsSmoothOn (ball z (16 * b)) →
      FrameBoundedOn D.frame (ball z (16 * b)) 2 K → D.BackgroundJetBoundOn P τ 3 (annulus z (a / 16) (16 * b)) κ →
      IntegrableOn (D.jetNormSq P 0) (annulus z (a / 16) (16 * b)) →
      D.energy P (annulus z (a / 16) (16 * b)) ≤ εA →
      D.energy P (annulus z a b) ≤ CA * (D.energy P (annulus z (a / 16) a) + D.energy P (annulus z b (16 * b))) + CA * b)
    (δ C' : ℝ) (_hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC' : 0 < C')
    (hHF : ∀ (I : ℝ → ℝ) (R B : ℝ), 0 < R → 0 ≤ B → (∀ r ∈ Ioc 0 R, 0 ≤ I r) →
      MonotoneOn I (Ioc 0 R) →
      (∀ r ∈ Ioc 0 R, I (1 / 4 * r) ≤ CA * (I r - I (1 / 4 * r)) + B * r ^ 2) →
      ∀ r ∈ Ioc 0 R, I r ≤ C' * (I R + B * R ^ 2) * (r / R) ^ (2 * δ))
    (D : LocalConfiguration r s V) (z : RealFourSpace) (a b ε ρ : ℝ) (hD : D.IsSmooth) (ha : 0 < a) (hb : b ≤ 1)
    (hU : annulus z a b ⊆ D.domain) (he : D.frame.IsSmoothOn (ball z b)) (hF : FrameBoundedOn D.frame (ball z b) 2 K)
    (hBg : D.BackgroundJetBoundOn P τ 3 (annulus z a b) κ) (hi : IntegrableOn (D.jetNormSq P 0) (annulus z a b))
    (hE : D.energy P (annulus z a b) ≤ ε) (hεA : ε ≤ εA) (h2a : 2 * a ≤ ρ) (hρb : 2 * ρ ≤ b) :
    D.energy P (annulus z (ρ / 2) (2 * ρ)) ≤ 2 * C' * (ε + CA) * ((a / ρ) ^ δ + (ρ / b) ^ δ) := by
  have hρ : 0 < ρ := by linarith
  set R := min b (ρ ^ 2 / a) with hRdef
  have hRb : R ≤ b := min_le_left _ _
  have hRa : R ≤ ρ ^ 2 / a := min_le_right _ _
  have hR2 : 2 * ρ ≤ R := by
    refine le_min hρb ?_
    rw [le_div_iff₀ ha]; nlinarith
  have hR : 0 < R := by linarith
  set I : ℝ → ℝ := fun u => D.energy P (annulus z (ρ ^ 2 / u) u) with hIdef
  have hsub : ∀ u, 0 < u → u ≤ R → annulus z (ρ ^ 2 / u) u ⊆ annulus z a b := by
    intro u hu huR
    refine annulus_subset_annulus ?_ (huR.trans hRb)
    rw [le_div_iff₀ hu]
    have := (le_div_iff₀ ha).1 (huR.trans hRa)
    linarith
  have hI0 : ∀ u, 0 < u → u ≤ ρ → I u = 0 := by
    intro u hu huρ
    simp only [hIdef]
    rw [annulus_eq_empty_of_le, LocalConfiguration.energy, Measure.restrict_empty, integral_zero_measure]
    rw [le_div_iff₀ hu]; nlinarith
  have hImono : ∀ u v, 0 < u → u ≤ v → annulus z (ρ ^ 2 / u) u ⊆ annulus z (ρ ^ 2 / v) v := by
    intro u v hu huv
    exact annulus_subset_annulus (div_le_div_of_nonneg_left (by positivity) hu huv) huv
  have hInn : ∀ u, 0 ≤ I u := fun u => energy_nonneg P D _
  have hIle : ∀ u, 0 < u → u ≤ R → I u ≤ ε := fun u hu huR =>
    (energy_mono P D (hsub u hu huR) hi).trans hE
  have key : ∀ u, 0 < u → u ≤ R → I (u / 16) ≤ CA * (I u - I (u / 16)) + CA * u := by
    intro u hu huR
    by_cases h16 : 16 * ρ ≤ u
    · have hsu := hsub u hu huR
      have hp : 0 < 16 * ρ ^ 2 / u := by positivity
      have hab : 16 * ρ ^ 2 / u ≤ u / 16 := by
        rw [div_le_div_iff₀ hu (by norm_num)]; nlinarith
      have e1 : 16 * ρ ^ 2 / u / 16 = ρ ^ 2 / u := by field_simp
      have e2 : 16 * (u / 16) = u := by ring
      have h := hAE D z (16 * ρ ^ 2 / u) (u / 16) hD hp hab
      rw [e1, e2] at h
      have h' := h (by linarith) (hsu.trans hU) (isSmoothOn_mono he isOpen_ball
        (ball_subset_ball (huR.trans hRb))) (frameBoundedOn_mono hF (ball_subset_ball (huR.trans hRb))
        le_rfl) (backgroundJetBoundOn_mono P τ D hBg le_rfl hsu le_rfl) (hi.mono_set hsu)
        ((energy_mono P D hsu hi).trans (hE.trans hεA))
      have e3 : ρ ^ 2 / (u / 16) = 16 * ρ ^ 2 / u := by field_simp
      have hI16 : I (u / 16) = D.energy P (annulus z (16 * ρ ^ 2 / u) (u / 16)) := by
        simp only [hIdef, e3]
      have h3 := energy_three_annuli_le P D z (p := ρ ^ 2 / u) (q := 16 * ρ ^ 2 / u) (u := u / 16) (v := u)
        (by rw [div_le_div_iff_of_pos_right hu]; nlinarith) hab (by linarith) (hi.mono_set hsu)
      rw [hI16]
      have hIu : I u = D.energy P (annulus z (ρ ^ 2 / u) u) := rfl
      rw [hIu]
      have := mul_le_mul_of_nonneg_left
        (show D.energy P (annulus z (ρ ^ 2 / u) (16 * ρ ^ 2 / u)) + D.energy P (annulus z (u / 16) u) ≤
          D.energy P (annulus z (ρ ^ 2 / u) u) - D.energy P (annulus z (16 * ρ ^ 2 / u) (u / 16)) by linarith)
        hCA.le
      nlinarith
    · push Not at h16
      rw [hI0 (u / 16) (by positivity) (by linarith)]
      have := hInn u
      nlinarith
  set J : ℝ → ℝ := fun v => I (v ^ 2) with hJdef
  have hsR : 0 < √R := Real.sqrt_pos.2 hR
  have hsq : ∀ v ∈ Ioc 0 √R, 0 < v ^ 2 ∧ v ^ 2 ≤ R := by
    intro v hv
    refine ⟨pow_pos hv.1 2, ?_⟩
    calc v ^ 2 ≤ √R ^ 2 := pow_le_pow_left₀ hv.1.le hv.2 2
      _ = R := Real.sq_sqrt hR.le
  have hJnn : ∀ v ∈ Ioc 0 √R, 0 ≤ J v := fun v _ => hInn _
  have hJmono : MonotoneOn J (Ioc 0 √R) := by
    intro v hv w hw hvw
    have hw2 := hsq w hw
    exact energy_mono P D (hImono _ _ (hsq v hv).1 (pow_le_pow_left₀ hv.1.le hvw 2))
      (hi.mono_set (hsub _ hw2.1 hw2.2))
  have hJkey : ∀ v ∈ Ioc 0 √R, J (1 / 4 * v) ≤ CA * (J v - J (1 / 4 * v)) + CA * v ^ 2 := by
    intro v hv
    have e : (1 / 4 * v) ^ 2 = v ^ 2 / 16 := by ring
    simp only [hJdef, e]
    exact key _ (hsq v hv).1 (hsq v hv).2
  have h2ρ : √(2 * ρ) ∈ Ioc 0 √R :=
    ⟨Real.sqrt_pos.2 (by linarith), Real.sqrt_le_sqrt hR2⟩
  have hHF' := hHF J √R CA hsR hCA.le hJnn hJmono hJkey _ h2ρ
  have eL : J √(2 * ρ) = D.energy P (annulus z (ρ / 2) (2 * ρ)) := by
    simp only [hJdef, hIdef]
    rw [Real.sq_sqrt (by linarith)]
    congr 2; field_simp
  have eR : J √R = I R := by simp only [hJdef, Real.sq_sqrt hR.le]
  have eR2 : √R ^ 2 = R := Real.sq_sqrt hR.le
  rw [eL, eR, eR2] at hHF'
  have hx : 0 ≤ √(2 * ρ) / √R := by positivity
  have ex : (√(2 * ρ) / √R) ^ (2 * δ) = 2 ^ δ * (ρ / R) ^ δ := by
    rw [Real.rpow_mul hx, Real.rpow_two, div_pow, Real.sq_sqrt (by linarith),
      Real.sq_sqrt hR.le, mul_div_assoc, Real.mul_rpow (by norm_num) (div_pos hρ hR).le]
  rw [ex] at hHF'
  have h2δ : (2 : ℝ) ^ δ ≤ 2 := by
    calc (2 : ℝ) ^ δ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 2 := Real.rpow_one 2
  have hm : (ρ / R) ^ δ ≤ (a / ρ) ^ δ + (ρ / b) ^ δ := by
    rcases min_cases b (ρ ^ 2 / a) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hRdef, h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [hRdef, h]
      have : ρ / (ρ ^ 2 / a) = a / ρ := by field_simp
      rw [this]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (div_nonneg hρ.le (by linarith)) δ)
  have hIR := hIle R hR le_rfl
  have hε : 0 ≤ ε := (energy_nonneg P D _).trans hE
  calc D.energy P (annulus z (ρ / 2) (2 * ρ)) ≤ C' * (I R + CA * R) * (2 ^ δ * (ρ / R) ^ δ) := hHF'
    _ ≤ C' * (ε + CA) * (2 * ((a / ρ) ^ δ + (ρ / b) ^ δ)) := by
        have h1 : I R + CA * R ≤ ε + CA := by nlinarith [hRb.trans hb]
        have h2 : 2 ^ δ * (ρ / R) ^ δ ≤ 2 * ((a / ρ) ^ δ + (ρ / b) ^ δ) :=
          mul_le_mul h2δ hm (by positivity) (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC'.le) h2 (by positivity)
          (by positivity)
    _ = 2 * C' * (ε + CA) * ((a / ρ) ^ δ + (ρ / b) ^ δ) := by ring

end AnnulusEnergyDecay
end MonopoleEquations
