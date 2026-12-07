import MonopoleEquations.BubblingCompactness.TopologicalChargeDensityBasic
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TopologicalChargeDensity

variable {r s : ℕ}

theorem contDiffOn_coordinatePotential_and_fieldStrength_eq (hPC : FieldStrengthPullbackNaturality) {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContDiffOn ℝ ∞ (coordinatePotential e A) W ∧
    (∀ x ∈ W, ∀ i j, fieldStrength Frame.flat (coordinatePotential e A) x i j =
      ∑ m, ∑ n, (matrixEntry (e.coframe x) m i * matrixEntry (e.coframe x) n j) • fieldStrength e A x m n) ∧
    ∀ x ∈ W, ∀ f, flatTopologicalChargeDensity f (coordinatePotential e A) x = (e.coframe x).det * topologicalChargeDensity f (fieldStrength e A x) := by
  obtain ⟨h1, h2, h3, -⟩ := hPC r s Frame.flat e W W id e.coframe A (flat_isSmoothOn W he.isOpen) he
    contDiffOn_id (mapsTo_id W) (fun x hx => by
      rw [fderiv_id]
      show ContinuousLinearMap.id ℝ RealFourSpace ∘L ContinuousLinearMap.id ℝ RealFourSpace = e x ∘L (e x).inverse
      rw [(he.isInvertible x hx).self_comp_inverse]; rfl) hA
  exact ⟨h1, h2, fun x hx f => h3 x hx f⟩

theorem fieldStrengthNormSq_eq_two_mul_selfDual_sub_charge (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    fieldStrengthNormSq e A x = 2 * ‖selfDualFieldStrength e A x‖ ^ 2 - ∑ f, topologicalChargeDensity f (fieldStrength e A x) := by
  unfold fieldStrengthNormSq
  rw [sum_norm_sq_eq_selfDual_add_antiSelfDual _ (fieldStrength_swap e A x), sum_topologicalChargeDensity_eq]
  show _ = 2 * ‖selfDualComponents _ (fieldStrength e A x)‖ ^ 2 - _
  ring

theorem fieldStrengthNormSq_eq_selfDualPart_add_antiSelfDualPart (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    fieldStrengthNormSq e A x = ‖selfDualComponents _ (fieldStrength e A x)‖ ^ 2 + ‖antiSelfDualComponents _ (fieldStrength e A x)‖ ^ 2 := by
  unfold fieldStrengthNormSq; exact sum_norm_sq_eq_selfDual_add_antiSelfDual _ (fieldStrength_swap e A x)

theorem abs_topologicalChargeDensity_le_fieldStrengthNormSq (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (f : GaugeFactor r s) :
    |topologicalChargeDensity f (fieldStrength e A x)| ≤ fieldStrengthNormSq e A x := by
  rw [fieldStrengthNormSq_eq_selfDualPart_add_antiSelfDualPart]; exact abs_topologicalChargeDensity_le f _

theorem exists_sign_abs_det_coframe_eq {e : Frame} {z : RealFourSpace} {R : ℝ} (he : e.IsSmoothOn (ball z R)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ ball z R, |(e.coframe x).det| = σ * (e.coframe x).det := by
  have hc : ContinuousOn (fun x => (e.coframe x).det) (ball z R) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_coframe he)
  have hne : ∀ x ∈ ball z R, (e.coframe x).det ≠ 0 := fun x hx h => by
    have := det_coframe_mul_det e x (he.isInvertible x hx); rw [h, zero_mul] at this; exact zero_ne_one this
  by_cases h : ∃ x ∈ ball z R, (e.coframe x).det < 0
  · obtain ⟨x0, hx0, hneg⟩ := h
    refine ⟨-1, Or.inr rfl, fun x hx => ?_⟩
    have : (e.coframe x).det < 0 := by
      rcases lt_or_gt_of_ne (hne x hx) with h1 | h1
      · exact h1
      · exfalso
        obtain ⟨y, hy, hy0⟩ := (convex_ball z R).isPreconnected.intermediate_value hx0 hx hc
          ⟨hneg.le, h1.le⟩
        exact hne y hy hy0
    rw [abs_of_neg this]; ring
  · push_neg at h
    exact ⟨1, Or.inl rfl, fun x hx => by rw [abs_of_nonneg (h x hx), one_mul]⟩

theorem abs_integral_annulus_le_of_puncturedBall_near_integer {CE εE : ℝ}
    (hE : ∀ (J : Type) [Fintype J] (A : GaugePotential r s)
      (x₀ : RealFourSpace) (ρ δ : ℝ) (p : J → RealFourSpace) (σ δ' : J → ℝ), 0 < ρ → δ ≤ εE →
      (∀ j, 0 < σ j ∧ δ' j ≤ εE) →
      (∀ j, ball (p j) (2 * σ j) ⊆ ball x₀ (ρ / 2)) →
      (Pairwise fun i j => Disjoint (ball (p i) (2 * σ i)) (ball (p j) (2 * σ j))) →
      ContDiffOn ℝ ∞ A (ball x₀ (2 * ρ) \ ⋃ j, closedBall (p j) (σ j / 2)) →
      (∀ x ∈ annulus x₀ (ρ / 2) (2 * ρ), ∀ a b, ‖fieldStrength Frame.flat A x a b‖ ≤ δ / ρ ^ 2) →
      (∀ j, ∀ x ∈ annulus (p j) (σ j / 2) (2 * σ j), ∀ a b,
        ‖fieldStrength Frame.flat A x a b‖ ≤ δ' j / σ j ^ 2) →
      ∀ f : GaugeFactor r s, ∃ n : ℤ, (f.isRight → n = 0) ∧
        |(∫ x in ball x₀ ρ \ ⋃ j, closedBall (p j) (σ j), flatTopologicalChargeDensity f A x) - 8 * Real.pi ^ 2 * n| ≤
          CE * (δ ^ 2 + ∑ j, δ' j ^ 2))
    (A' : GaugePotential r s) (z : RealFourSpace) (a b δ δ' : ℝ) (f : GaugeFactor r s) (ha : 0 < a) (hab : a ≤ b)
    (hδ : δ ≤ εE) (hδ' : δ' ≤ εE) (hA : ContDiffOn ℝ ∞ A' (annulus z (a / 8) (8 * b)))
    (hout : ∀ x ∈ annulus z (2 * b) (8 * b), ∀ i j, ‖fieldStrength Frame.flat A' x i j‖ ≤ δ / (4 * b) ^ 2)
    (hin : ∀ x ∈ annulus z (a / 8) (a / 2), ∀ i j, ‖fieldStrength Frame.flat A' x i j‖ ≤ δ' / (a / 4) ^ 2)
    (hsmall : |∫ x in annulus z (a / 4) (4 * b), flatTopologicalChargeDensity f A' x| < 1)
    (hsm2 : CE * (δ ^ 2 + δ' ^ 2) < 2) :
    |∫ x in annulus z (a / 4) (4 * b), flatTopologicalChargeDensity f A' x| ≤ CE * (δ ^ 2 + δ' ^ 2) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨n, -, hn⟩ := hE Unit A' z (4 * b) δ (fun _ => z) (fun _ => a / 4) (fun _ => δ')
    (by positivity) hδ (fun _ => ⟨by positivity, hδ'⟩)
    (fun _ => ball_subset_ball (by linarith)) (fun i j h => (h (Subsingleton.elim i j)).elim)
    (by
      rw [iUnion_const]
      show ContDiffOn ℝ ∞ A' (annulus z (a / 4 / 2) (2 * (4 * b)))
      exact hA.mono (annulus_subset_annulus (by linarith) (by linarith)))
    (fun x hx i j => hout x (annulus_subset_annulus (by linarith) (by linarith) hx) i j)
    (fun _ x hx i j => hin x (annulus_subset_annulus (by linarith) (by linarith) hx) i j) f
  rw [iUnion_const, Fintype.sum_unique] at hn
  change |(∫ x in annulus z (a / 4) (4 * b), flatTopologicalChargeDensity f A' x) - 8 * Real.pi ^ 2 * n| ≤ _ at hn
  have hn0 : n = 0 := by
    by_contra h
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h
    have hpi := Real.pi_gt_three
    have e1 : |8 * Real.pi ^ 2 * (n : ℝ)| = 8 * Real.pi ^ 2 * |(n : ℝ)| := by
      rw [abs_mul, abs_of_pos (by positivity)]
    have e2 := abs_sub (∫ x in annulus z (a / 4) (4 * b), flatTopologicalChargeDensity f A' x)
      ((∫ x in annulus z (a / 4) (4 * b), flatTopologicalChargeDensity f A' x) - 8 * Real.pi ^ 2 * n)
    rw [sub_sub_cancel, e1] at e2
    nlinarith
  rw [hn0] at hn
  simpa using hn

theorem setIntegral_le_of_le_sub_signed_sum {Z : Set RealFourSpace} (hZ : MeasurableSet Z) (hvol : volume Z < ⊤) {g : RealFourSpace → ℝ}
    (cw : GaugeFactor r s → RealFourSpace → ℝ) {Q L σ : ℝ} (hL : 0 ≤ L) (hσ : σ = 1 ∨ σ = -1)
    (hg : IntegrableOn g Z) (hcw : ∀ f, IntegrableOn (cw f) Z)
    (hpt : ∀ x ∈ Z, g x ≤ Q - L * σ * ∑ f, cw f x) :
    ∫ x in Z, g x ≤ Q * volume.real Z + L * ∑ f, |∫ x in Z, cw f x| := by
  have hI : IntegrableOn (fun x => ∑ f, cw f x) Z := integrable_finset_sum _ fun f _ => hcw f
  have hfin : IsFiniteMeasure (volume.restrict Z) := isFiniteMeasure_restrict.2 hvol.ne
  have h1 : ∫ x in Z, g x ≤ ∫ x in Z, (Q - L * σ * ∑ f, cw f x) :=
    setIntegral_mono_on hg ((integrable_const Q).sub (hI.const_mul (L * σ))) hZ hpt
  rw [integral_sub (integrable_const Q) (hI.const_mul (L * σ)), integral_const_mul,
    integral_finset_sum _ fun f _ => hcw f, setIntegral_const, smul_eq_mul] at h1
  have h2 : -(L * σ * ∑ f, ∫ x in Z, cw f x) ≤ L * ∑ f, |∫ x in Z, cw f x| := by
    have h3 : |∑ f, ∫ x in Z, cw f x| ≤ ∑ f, |∫ x in Z, cw f x| := Finset.abs_sum_le_sum_abs _ _
    rcases hσ with rfl | rfl
    · have := neg_abs_le (∑ f, ∫ x in Z, cw f x); nlinarith
    · have := le_abs_self (∑ f, ∫ x in Z, cw f x); nlinarith
  linarith

end TopologicalChargeDensity
end MonopoleEquations
