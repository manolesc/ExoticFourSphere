import MonopoleEquations.BubblingCompactness.SelfDualDecompositionBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusChargeEstimates

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem energy_le_energy_of_subset (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) {S T : Set RealFourSpace}
    (hint : IntegrableOn (D.jetNormSq P 0) T) (hST : S ⊆ T) : D.energy P S ≤ D.energy P T :=
  setIntegral_mono_set hint (Filter.Eventually.of_forall fun x => jetNormSq_zero_nonneg P D x)
    hST.eventuallyLE

theorem energy_nonneg (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (S : Set RealFourSpace) : 0 ≤ D.energy P S :=
  integral_nonneg fun x => jetNormSq_zero_nonneg P D x

theorem jetNormSq_le_of_ball_subset (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) {K εR CR : ℝ}
    (hEps : ∀ (D : LocalConfiguration r s V) (x : RealFourSpace) (ρ κ : ℝ), D.IsSmooth → 0 < ρ → ρ ≤ 1 → ball x ρ ⊆ D.domain →
      FrameBoundedOn D.frame (ball x ρ) 2 K → D.BackgroundJetBoundOn P τ 3 (ball x ρ) κ →
      IntegrableOn (D.jetNormSq P 0) (ball x ρ) → D.energy P (ball x ρ) ≤ εR →
      D.jetNormSq P 0 x ≤ CR * (κ ^ 6 * ρ ^ 2 + D.energy P (ball x ρ) / ρ ^ 4))
    (hCR : 0 < CR) (D : LocalConfiguration r s V) {W S : Set RealFourSpace} {x : RealFourSpace} {ρ κ : ℝ} (hok : D.IsSmooth) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hxS : ball x ρ ⊆ S) (hSW : S ⊆ W) (hWU : W ⊆ D.domain) (hK : FrameBoundedOn D.frame W 2 K)
    (hbg : D.BackgroundJetBoundOn P τ 3 W κ) (hint : IntegrableOn (D.jetNormSq P 0) W) (hEW : D.energy P W ≤ εR) :
    D.jetNormSq P 0 x ≤ CR * (κ ^ 6 * ρ ^ 2 + D.energy P S / ρ ^ 4) := by
  have hxW := hxS.trans hSW
  have h := hEps D x ρ κ hok hρ hρ1 (hxW.trans hWU) (fun y hy => hK y (hxW hy))
    (fun y hy => hbg y (hxW hy)) (hint.mono_set hxW)
    ((energy_le_energy_of_subset P D hint hxW).trans hEW)
  refine h.trans ?_
  have : D.energy P (ball x ρ) ≤ D.energy P S := energy_le_energy_of_subset P D (hint.mono_set hSW) hxS
  gcongr

theorem abs_integral_charge_annulus_le {CE εE : ℝ}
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
    integral_finsetSum _ fun f _ => hcw f, setIntegral_const, smul_eq_mul] at h1
  have h2 : -(L * σ * ∑ f, ∫ x in Z, cw f x) ≤ L * ∑ f, |∫ x in Z, cw f x| := by
    have h3 : |∑ f, ∫ x in Z, cw f x| ≤ ∑ f, |∫ x in Z, cw f x| := Finset.abs_sum_le_sum_abs _ _
    rcases hσ with rfl | rfl
    · have := neg_abs_le (∑ f, ∫ x in Z, cw f x); nlinarith
    · have := le_abs_self (∑ f, ∫ x in Z, cw f x); nlinarith
  linarith

end AnnulusChargeEstimates
end MonopoleEquations
