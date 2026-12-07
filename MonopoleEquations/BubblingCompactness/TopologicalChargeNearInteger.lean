import MonopoleEquations.BubblingCompactness.SmoothConvergenceIntegralAtom
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyAtomQuantization

theorem le_of_forall_le_add_mul_pow_four {a b C ρ0 : ℝ} (hρ0 : 0 < ρ0) (h : ∀ ρ ∈ Ioo 0 ρ0, a ≤ b + C * ρ ^ 4) : a ≤ b := by
  have ht : Tendsto (fun ρ : ℝ => b + C * ρ ^ 4) (𝓝[>] 0) (𝓝 b) := by
    have : Tendsto (fun ρ : ℝ => b + C * ρ ^ 4) (𝓝 0) (𝓝 (b + C * 0 ^ 4)) :=
      ((continuous_const.add (continuous_const.mul (continuous_pow 4))).tendsto 0)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 ρ0 := Ioo_mem_nhdsGT hρ0
  exact ge_of_tendsto ht (hev.mono fun ρ hρ => h ρ hρ)

theorem exists_radius_mul_sq_le_and_mul_pow_four_le {ρ0 ε η B K : ℝ} (hρ0 : 0 < ρ0) (hε : 0 < ε) (hη : 0 < η) :
    ∃ ρ ∈ Ioo 0 ρ0, B * ρ ^ 2 ≤ ε ∧ K * ρ ^ 4 ≤ η := by
  have t1 : Tendsto (fun ρ : ℝ => B * ρ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ρ : ℝ => B * ρ ^ 2) (𝓝 0) (𝓝 (B * 0 ^ 2)) :=
      (continuous_const.mul (continuous_pow 2)).tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun ρ : ℝ => K * ρ ^ 4) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ρ : ℝ => K * ρ ^ 4) (𝓝 0) (𝓝 (K * 0 ^ 4)) :=
      (continuous_const.mul (continuous_pow 4)).tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 ρ0 := Ioo_mem_nhdsGT hρ0
  obtain ⟨ρ, h1, h2, h3⟩ := (hev.and ((t1.eventually_lt_const hε).and
    (t2.eventually_lt_const hη))).exists
  exact ⟨ρ, h1, h2.le, h3.le⟩

theorem exists_int_near_integral_topologicalChargeDensity [Fact PuncturedBallCharacteristicIntegralNearInteger] [Fact FieldStrengthPullbackNaturality] [Fact TopologicalChargeDensityFormulas] (r s : ℕ) : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ (f : GaugeFactor r s) (e : Frame) (A : GaugePotential r s) (z : RealFourSpace) (R ρ B : ℝ), e.IsSmoothOn (ball z R) →
    ContDiffOn ℝ ∞ A (ball z R) → 0 < ρ → 2 * ρ < R → B * ρ ^ 2 ≤ ε →
    (∀ x ∈ annulus z (ρ / 2) (2 * ρ), ∀ a b, ‖fieldStrength Frame.flat (coordinatePotential e A) x a b‖ ≤ B) →
    ∃ k : ℤ, (f.isRight → k = 0) ∧
      |((∫ y in ball z ρ, factorNormSq f (selfDualFieldStrength e A y) * e.volumeDensity y) -
          ∫ y in ball z ρ, factorNormSq f (antiSelfDualFieldStrength e A y) * e.volumeDensity y) - 8 * Real.pi ^ 2 * k| ≤
        C * (B * ρ ^ 2) ^ 2 := by
  obtain ⟨C, ε, hC, hε, hE⟩ := (Fact.out : PuncturedBallCharacteristicIntegralNearInteger) r s
  refine ⟨C, ε, hC, hε, fun f e A z R ρ B he hA hρ h2ρ hδ hbd => ?_⟩
  have hR : 0 < R := by linarith
  have hsub : ball z (2 * ρ) ⊆ ball z R := ball_subset_ball h2ρ.le
  have hpf := contDiffOn_coordinatePotential_and_fieldStrength_eq he hA
  have hBB : B * ρ ^ 2 / ρ ^ 2 = B := by field_simp
  obtain ⟨k, hkR, hk⟩ := hE Empty (coordinatePotential e A) z ρ (B * ρ ^ 2) (fun j => j.elim) (fun j => j.elim)
    (fun j => j.elim) hρ hδ (fun j => j.elim) (fun j => j.elim) (fun i => i.elim)
    (by rw [iUnion_of_empty, sdiff_empty]; exact hpf.1.mono hsub)
    (fun x hx a b => by rw [hBB]; exact hbd x hx a b) (fun j => j.elim) f
  simp only [iUnion_of_empty, sdiff_empty, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hk
  obtain ⟨σ, hσ, hvol⟩ := exists_sign_volumeDensity_eq_mul_det_coframe he (convex_ball z R).isPreconnected (mem_ball_self hR)
  have hρR : ρ < R := by linarith
  have hcb : closedBall z ρ ⊆ ball z R := closedBall_subset_ball hρR
  have hbb : ball z ρ ⊆ ball z R := ball_subset_ball hρR.le
  have hi : ∀ w : RealFourSpace → ℝ, ContinuousOn w (ball z R) →
      IntegrableOn (fun y => w y * e.volumeDensity y) (ball z ρ) := fun w hw =>
    (((hw.mul (continuousOn_volumeDensity he)).mono hcb).integrableOn_compact (isCompact_closedBall z ρ)).mono_set
      ball_subset_closedBall
  have hint : ∀ y ∈ ball z ρ, factorNormSq f (selfDualFieldStrength e A y) * e.volumeDensity y - factorNormSq f (antiSelfDualFieldStrength e A y) * e.volumeDensity y =
      σ * flatTopologicalChargeDensity f (coordinatePotential e A) y := by
    intro y hy
    rw [← sub_mul, ← topologicalChargeDensity_eq_sub, hvol y (hbb hy), hpf.2.2 y (hbb hy) f]; ring
  rw [← integral_sub (hi _ (continuousOn_factorNormSq_selfDualFieldStrength f he hA)) (hi _ (continuousOn_factorNormSq_antiSelfDualFieldStrength f he hA)),
    setIntegral_congr_fun measurableSet_ball hint, integral_const_mul]
  rcases hσ with rfl | rfl
  · exact ⟨k, hkR, by rw [one_mul]; exact hk⟩
  · refine ⟨-k, fun h => by rw [hkR h, neg_zero], ?_⟩
    push_cast
    rw [show -1 * (∫ y in ball z ρ, flatTopologicalChargeDensity f (coordinatePotential e A) y) - 8 * Real.pi ^ 2 * -(k : ℝ) =
      -((∫ y in ball z ρ, flatTopologicalChargeDensity f (coordinatePotential e A) y) - 8 * Real.pi ^ 2 * k) by ring, abs_neg]
    exact hk

end EnergyAtomQuantization
end MonopoleEquations
