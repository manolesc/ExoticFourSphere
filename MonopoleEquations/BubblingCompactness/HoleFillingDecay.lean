import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
open Set
noncomputable section
namespace MonopoleEquations
namespace HoleFillingIteration

theorem le_pow_mul_of_le_mul_add_sq {I : ℝ → ℝ} {θ κ lam R B : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hκ0 : 0 ≤ κ)
    (hκl : κ < lam) (hlθ : θ ^ 2 ≤ lam) (hR : 0 < R) (hB : 0 ≤ B) (hI : 0 ≤ I R)
    (hstep : ∀ r ∈ Ioc 0 R, I (θ * r) ≤ κ * I r + B * r ^ 2) (k : ℕ) :
    I (θ ^ k * R) ≤ lam ^ k * (I R + B * R ^ 2 / (lam - κ)) := by
  have hd : 0 < lam - κ := sub_pos.2 hκl
  have hlam : 0 < lam := lt_of_le_of_lt hκ0 hκl
  have hq : 0 ≤ B * R ^ 2 / (lam - κ) := by positivity
  induction k with
  | zero => simpa using hq
  | succ k ih =>
    have hpk : 0 < θ ^ k := pow_pos hθ0 k
    have hpk1 : θ ^ k ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    have hr : θ ^ k * R ∈ Ioc 0 R :=
      ⟨mul_pos hpk hR, by nlinarith⟩
    have h1 := hstep _ hr
    have h2 : (θ ^ k * R) ^ 2 ≤ lam ^ k * R ^ 2 := by
      have : (θ ^ 2) ^ k ≤ lam ^ k := pow_le_pow_left₀ (by positivity) hlθ k
      have e : (θ ^ k * R) ^ 2 = (θ ^ 2) ^ k * R ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
      rw [e]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    set M := I R + B * R ^ 2 / (lam - κ) with hM
    have h3 : B * R ^ 2 ≤ (lam - κ) * M := by
      have : (lam - κ) * M = (lam - κ) * I R + B * R ^ 2 := by
        rw [hM]; field_simp
      rw [this]
      have := mul_nonneg hd.le hI
      linarith
    have e : θ ^ (k + 1) * R = θ * (θ ^ k * R) := by ring
    rw [e]
    have hlk : 0 < lam ^ k := pow_pos hlam k
    calc I (θ * (θ ^ k * R)) ≤ κ * I (θ ^ k * R) + B * (θ ^ k * R) ^ 2 := h1
      _ ≤ κ * (lam ^ k * M) + B * (lam ^ k * R ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left ih hκ0) (mul_le_mul_of_nonneg_left h2 hB)
      _ = lam ^ k * (κ * M + B * R ^ 2) := by ring
      _ ≤ lam ^ k * (lam * M) := by
          apply mul_le_mul_of_nonneg_left _ hlk.le
          linarith
      _ = lam ^ (k + 1) * M := by ring

end HoleFillingIteration

open HoleFillingIteration in
theorem holeFillingDecay : MonotoneHoleFillingDecay := by
  intro C θ hθ0 hθ1
  obtain ⟨C₀, hC₀, hCle⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ C ≤ C₀ := ⟨max C 0, le_max_right _ _, le_max_left _ _⟩
  have h1C : 0 < 1 + C₀ := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = C₀ / (1 + C₀) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκ1 : κ < 1 := by rw [hκ, div_lt_one h1C]; linarith
  have hθ2 : θ ^ 2 < 1 := by nlinarith
  obtain ⟨lam, hlκ, hlθ, hl1⟩ : ∃ lam : ℝ, κ < lam ∧ θ ^ 2 < lam ∧ lam < 1 :=
    ⟨(1 + max κ (θ ^ 2)) / 2,
      by have := le_max_left κ (θ ^ 2); have := max_lt hκ1 hθ2; linarith,
      by have := le_max_right κ (θ ^ 2); have := max_lt hκ1 hθ2; linarith,
      by have := max_lt hκ1 hθ2; linarith⟩
  have hl0 : 0 < lam := lt_of_le_of_lt hκ0 hlκ
  have hd : 0 < lam - κ := sub_pos.2 hlκ
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have hlogl : Real.log lam < 0 := Real.log_neg hl0 hl1
  have hlog2 : 2 * Real.log θ < Real.log lam := by
    have := Real.log_lt_log (by positivity) hlθ
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Real.log lam / (2 * Real.log θ) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]; exact div_pos_of_neg_of_neg hlogl (by linarith)
  have hpow : θ ^ (2 * δ) = lam := by
    rw [Real.rpow_def_of_pos hθ0, hδ]
    have : Real.log θ * (2 * (Real.log lam / (2 * Real.log θ))) = Real.log lam := by
      have hne : Real.log θ ≠ 0 := hlogθ.ne
      field_simp
    rw [this, Real.exp_log hl0]
  refine ⟨δ, 1 / (lam - κ) / lam, hδ0, ?_, by positivity, ?_⟩
  · rw [hδ, div_le_one_of_neg (by linarith)]
    exact hlog2.le
  intro I R B hR hB hI0 hmono hhyp r hr
  have hIR : 0 ≤ I R := hI0 R ⟨hR, le_rfl⟩
  have hθr : ∀ r ∈ Ioc 0 R, θ * r ∈ Ioc 0 R := fun r hr =>
    ⟨mul_pos hθ0 hr.1, by nlinarith [hr.1, hr.2]⟩
  have hstep : ∀ r ∈ Ioc 0 R, I (θ * r) ≤ κ * I r + B * r ^ 2 := by
    intro r hr
    have hle : I (θ * r) ≤ I r := hmono (hθr r hr) hr (by nlinarith [hr.1])
    have h := hhyp r hr
    have h2 : I (θ * r) ≤ C₀ * (I r - I (θ * r)) + B * r ^ 2 := by
      have := mul_le_mul_of_nonneg_right hCle (sub_nonneg.2 hle)
      linarith
    have h3 : (1 + C₀) * I (θ * r) ≤ C₀ * I r + B * r ^ 2 := by linarith
    have h4 : κ * I r + B * r ^ 2 / (1 + C₀) = (C₀ * I r + B * r ^ 2) / (1 + C₀) := by
      rw [hκ]; field_simp
    have h5 : I (θ * r) ≤ (C₀ * I r + B * r ^ 2) / (1 + C₀) := by
      rw [le_div_iff₀ h1C]; linarith
    have h6 : B * r ^ 2 / (1 + C₀) ≤ B * r ^ 2 :=
      div_le_self (by positivity) (by linarith)
    linarith
  have hit := le_pow_mul_of_le_mul_add_sq hθ0 hθ1 hκ0 hlκ hlθ.le hR hB hIR hstep
  have hx0 : 0 < r / R := div_pos hr.1 hR
  have hx1 : r / R ≤ 1 := (div_le_one hR).2 hr.2
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, θ ^ (k + 1) < r / R ∧ r / R ≤ θ ^ k :=
    exists_nat_pow_near_of_lt_one hx0 hx1 hθ0 hθ1
  have hrk : r ≤ θ ^ k * R := (div_le_iff₀ hR).1 hk2
  have hkm : θ ^ k * R ∈ Ioc 0 R :=
    ⟨mul_pos (pow_pos hθ0 k) hR, by
      have := pow_le_one₀ (n := k) hθ0.le hθ1.le
      nlinarith⟩
  have hIr : I r ≤ I (θ ^ k * R) := hmono hr hkm hrk
  have hlow : lam ^ (k + 1) ≤ (r / R) ^ (2 * δ) := by
    have e : lam ^ (k + 1) = (θ ^ (k + 1)) ^ (2 * δ) := by
      rw [← hpow, ← Real.rpow_natCast (θ ^ (2 * δ)), ← Real.rpow_mul hθ0.le, mul_comm,
        Real.rpow_mul hθ0.le, Real.rpow_natCast]
    rw [e]
    exact Real.rpow_le_rpow (by positivity) hk1.le (by positivity)
  have hD : 1 ≤ 1 / (lam - κ) := by
    rw [le_div_iff₀ hd]; linarith
  have hM : I R + B * R ^ 2 / (lam - κ) ≤ 1 / (lam - κ) * (I R + B * R ^ 2) := by
    have : 1 / (lam - κ) * (I R + B * R ^ 2) = 1 / (lam - κ) * I R + B * R ^ 2 / (lam - κ) := by
      ring
    rw [this]
    have := mul_le_mul_of_nonneg_right hD hIR
    linarith
  have hX : lam ^ k ≤ (r / R) ^ (2 * δ) / lam := by
    rw [le_div_iff₀ hl0, ← pow_succ]; exact hlow
  have hS : 0 ≤ 1 / (lam - κ) * (I R + B * R ^ 2) := by positivity
  calc I r ≤ I (θ ^ k * R) := hIr
    _ ≤ lam ^ k * (I R + B * R ^ 2 / (lam - κ)) := hit k
    _ ≤ lam ^ k * (1 / (lam - κ) * (I R + B * R ^ 2)) :=
        mul_le_mul_of_nonneg_left hM (pow_pos hl0 k).le
    _ ≤ (r / R) ^ (2 * δ) / lam * (1 / (lam - κ) * (I R + B * R ^ 2)) :=
        mul_le_mul_of_nonneg_right hX hS
    _ = 1 / (lam - κ) / lam * (I R + B * R ^ 2) * (r / R) ^ (2 * δ) := by ring

instance instFactHoleFillingDecay : Fact MonotoneHoleFillingDecay := ⟨holeFillingDecay⟩

end MonopoleEquations
