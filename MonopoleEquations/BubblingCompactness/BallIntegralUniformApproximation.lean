import MonopoleEquations.BubblingCompactness.FrameContinuityVolumeDensity
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyAtomQuantization

theorem eventually_norm_sub_lt_of_tendstoUniformlyOn {ι W : Type} [NormedAddCommGroup W] {l : Filter ι} {K : Set RealFourSpace}
    {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoUniformlyOn f g l K) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in l, ∀ x ∈ K, ‖f n x - g x‖ < η := by
  rw [Metric.tendstoUniformlyOn_iff] at h
  filter_upwards [h η hη] with n hn x hx
  rw [← dist_eq_norm, dist_comm]; exact hn x hx

theorem tendstoUniformlyOn_mul_of_abs_le {ι : Type} {l : Filter ι} {K : Set RealFourSpace} {a b : ι → RealFourSpace → ℝ} {α β : RealFourSpace → ℝ}
    (ha : TendstoUniformlyOn a α l K) (hb : TendstoUniformlyOn b β l K)
    {Ma Mβ : ℝ} (hMa : ∀ x ∈ K, |α x| ≤ Ma) (hMβ : ∀ x ∈ K, |β x| ≤ Mβ) :
    TendstoUniformlyOn (fun n x => a n x * b n x) (fun x => α x * β x) l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set A := |Ma| + 1 with hAdef
  set B := |Mβ| + 1 with hBdef
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  set η := min 1 (ε / (A + B + 2)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ ε / (A + B + 2) := min_le_right _ _
  filter_upwards [eventually_norm_sub_lt_of_tendstoUniformlyOn ha hη0, eventually_norm_sub_lt_of_tendstoUniformlyOn hb hη0] with n h1 h2 x hx
  have e1 := h1 x hx
  have e2 := h2 x hx
  rw [Real.norm_eq_abs] at e1 e2
  rw [Real.dist_eq]
  have hα : |α x| ≤ A := (hMa x hx).trans (by rw [hAdef]; linarith [le_abs_self Ma])
  have hβ : |β x| ≤ B := (hMβ x hx).trans (by rw [hBdef]; linarith [le_abs_self Mβ])
  have hbn : |b n x| ≤ B + 1 := by
    have : b n x = (b n x - β x) + β x := by ring
    rw [this]; exact (abs_add_le _ _).trans (by linarith)
  have hkey : α x * β x - a n x * b n x = α x * (β x - b n x) + (α x - a n x) * b n x := by ring
  have hmain : η * (A + B + 1) < ε := by
    calc η * (A + B + 1) ≤ ε / (A + B + 2) * (A + B + 1) :=
          mul_le_mul_of_nonneg_right hη2 (by positivity)
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  rw [hkey]
  calc |α x * (β x - b n x) + (α x - a n x) * b n x|
      ≤ |α x| * |β x - b n x| + |α x - a n x| * |b n x| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ A * η + η * (B + 1) := by
        rw [abs_sub_comm (β x), abs_sub_comm (α x)]
        exact add_le_add (mul_le_mul hα e2.le (abs_nonneg _) hA.le)
          (mul_le_mul e1.le hbn (abs_nonneg _) hη0.le)
    _ = η * (A + B + 1) := by ring
    _ < ε := hmain

def unitBallVolume : ℝ := volume.real (ball (0 : RealFourSpace) 1)

theorem volume_real_ball (z : RealFourSpace) {ρ : ℝ} (hρ : 0 ≤ ρ) : volume.real (ball z ρ) = ρ ^ 4 * unitBallVolume := by
  simp only [Measure.real, unitBallVolume, Measure.addHaar_ball volume z hρ, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ ρ ^ 4)]

theorem abs_integral_ball_le {u : RealFourSpace → ℝ} {z : RealFourSpace} {ρ M : ℝ} (hρ : 0 ≤ ρ) (h : ∀ y ∈ ball z ρ, |u y| ≤ M) :
    |∫ y in ball z ρ, u y| ≤ M * (ρ ^ 4 * unitBallVolume) := by
  rw [← volume_real_ball z hρ, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const measure_ball_lt_top
    (fun y hy => by rw [Real.norm_eq_abs]; exact h y hy)

theorem exists_int_eq_mul_of_forall_abs_sub_le {m T : ℝ} (hT : 0 < T) {Q : Prop}
    (h : ∀ η > 0, ∃ k : ℤ, (Q → k = 0) ∧ |m - T * k| ≤ η) :
    ∃ k : ℤ, (Q → k = 0) ∧ m = T * k := by
  obtain ⟨k1, hk1Q, hk1⟩ := h (T / 3) (by positivity)
  refine ⟨k1, hk1Q, ?_⟩
  have key : ∀ η > 0, η ≤ T / 3 → |m - T * k1| ≤ η := by
    intro η hη hηT
    obtain ⟨k, -, hk⟩ := h η hη
    have hkk : k = k1 := by
      have h3 : T * |(k : ℝ) - k1| < T * 1 := by
        rw [← abs_of_pos hT, ← abs_mul, abs_of_pos hT, mul_one, mul_sub]
        calc |T * k - T * k1| = |(m - T * k1) - (m - T * k)| := by ring_nf
          _ ≤ |m - T * k1| + |m - T * k| := abs_sub _ _
          _ ≤ T / 3 + T / 3 := add_le_add hk1 (hk.trans hηT)
          _ < T := by linarith
      have h4 := abs_lt.1 ((mul_lt_mul_iff_of_pos_left hT).1 h3)
      have h5 : (k : ℝ) - k1 < 1 := h4.2
      have h6 : -1 < (k : ℝ) - k1 := h4.1
      have h5' : k - k1 < 1 := by exact_mod_cast h5
      have h6' : -1 < k - k1 := by exact_mod_cast h6
      omega
    subst hkk; exact hk
  have h0 : |m - T * k1| = 0 := by
    by_contra hne
    have hpos : 0 < |m - T * k1| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    have := key (min (|m - T * k1| / 2) (T / 3)) (lt_min (by linarith) (by positivity))
      (min_le_right _ _)
    linarith [min_le_left (|m - T * k1| / 2) (T / 3)]
  exact sub_eq_zero.1 (abs_eq_zero.1 h0)

theorem tendstoSmoothLocally_const {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (l : Filter ι)
    {U : Set RealFourSpace} (hU : IsOpen U) (c : RealFourSpace → W) (hc : ContDiffOn ℝ ∞ c U) :
    TendstoSmoothLocally l U (fun _ => c) c := by
  refine ⟨hU, hc, fun x hx _ => ?_⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hU x hx
  exact ⟨ρ, hρ, fun ε hε => Eventually.of_forall fun _ =>
    ⟨hc.mono hb, fun j _ y _ => by simp only [sub_self, norm_zero]; exact hε.le⟩⟩

end EnergyAtomQuantization
end MonopoleEquations
