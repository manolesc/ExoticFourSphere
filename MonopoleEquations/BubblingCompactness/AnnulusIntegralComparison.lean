import MonopoleEquations.BubblingCompactness.AnnulusMeasurability
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusIntegralEstimates

theorem frameBoundedOn_mono {e : Frame} {S T : Set RealFourSpace} {k k' : ℕ} {K : ℝ} (h : FrameBoundedOn e S k K)
    (hT : T ⊆ S) (hk : k' ≤ k) : FrameBoundedOn e T k' K :=
  fun x hx => ⟨(h x (hT hx)).1, fun j hj => (h x (hT hx)).2 j (hj.trans hk)⟩

theorem isSmoothOn_mono {e : Frame} {S T : Set RealFourSpace} (h : e.IsSmoothOn S) (hT : T ⊆ S) (hTo : IsOpen T) :
    e.IsSmoothOn T := ⟨hTo, h.contDiffOn.mono hT, fun x hx => h.isInvertible x (hT hx)⟩

theorem isMetricOn_mono {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {Γ : Connection W}
    {S T : Set RealFourSpace} (h : Γ.IsMetricOn S) (hT : T ⊆ S) : Γ.IsMetricOn T :=
  ⟨h.contDiffOn.mono hT, fun x hx => h.inner_apply_eq_neg x (hT hx)⟩

theorem le_sqrt_div_sq_of_sq_le_div_pow_four {t X a : ℝ} (hX : 0 ≤ X) (ha : 0 < a) (ht : 0 ≤ t) (h : t ^ 2 ≤ X / a ^ 4) :
    t ≤ √X / a ^ 2 := by
  have ha2 : 0 < a ^ 2 := by positivity
  rw [le_div_iff₀ ha2]
  have : (t * a ^ 2) ^ 2 ≤ X := by
    have h4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
    rw [h4, le_div_iff₀ (by positivity)] at h
    nlinarith
  calc t * a ^ 2 = √((t * a ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ √X := Real.sqrt_le_sqrt this

theorem sqrt_le_sqrt_div_sq_of_le_div_pow_four {t X a : ℝ} (hX : 0 ≤ X) (ha : 0 < a) (h : t ≤ X / a ^ 4) :
    √t ≤ √X / a ^ 2 := by
  have : √(X / a ^ 4) = √X / a ^ 2 := by
    rw [Real.sqrt_div hX, show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [← this]; exact Real.sqrt_le_sqrt h

theorem sqrt_le_sqrt_div_pow_three_of_le_div_pow_six {t X a : ℝ} (hX : 0 ≤ X) (ha : 0 < a) (h : t ≤ X / a ^ 6) :
    √t ≤ √X / a ^ 3 := by
  have : √(X / a ^ 6) = √X / a ^ 3 := by
    rw [Real.sqrt_div hX, show a ^ 6 = (a ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [← this]; exact Real.sqrt_le_sqrt h

theorem sqrt_mul_sqrt_sqrt_le_mul_add_inv_pow_three {J b : ℝ} (hJ : 0 ≤ J) (hb : 0 < b) : √J * √(√J) ≤ b * J + 1 / b ^ 3 := by
  set u := √(√J) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hsJ : √J = u ^ 2 := by rw [hu, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hJ' : J = u ^ 4 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← hsJ, Real.sq_sqrt hJ]
  rw [hsJ, hJ']
  rcases le_total (b * u) 1 with h | h
  · have h3 : (b * u) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) h
    have : u ^ 3 ≤ 1 / b ^ 3 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [show (b*u)^3 = u^3 * b^3 by ring]
    nlinarith [show u ^ 2 * u = u ^ 3 by ring, show 0 ≤ b * u ^ 4 by positivity]
  · have : u ^ 3 ≤ b * u ^ 4 := by nlinarith [show 0 ≤ u ^ 3 by positivity]
    nlinarith [show u ^ 2 * u = u ^ 3 by ring, show 0 ≤ 1 / b ^ 3 by positivity]

theorem add_add_sq_le_three_mul_sq_add_sq_add_sq (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

theorem continuousOn_annulus_norm_sub_rpow (z : RealFourSpace) {c d p : ℝ} (hc : 0 < c) :
    ContinuousOn (fun y : RealFourSpace => ‖y - z‖ ^ p) (annulus z c d) := by
  intro y hy
  have hy' := (mem_annulus.1 hy).1
  apply ContinuousAt.continuousWithinAt
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith))).comp
    ((continuous_id.sub continuous_const).norm.continuousAt)

theorem integrableOn_annulus_norm_sub_rpow (z : RealFourSpace) {c d p : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : RealFourSpace => ‖y - z‖ ^ p) (annulus z c d) :=
  integrableOn_annulus_of_continuousOn (continuousOn_annulus_norm_sub_rpow z (c := c / 2) (d := d + 1) (by linarith)) (by linarith) (by linarith)

theorem setIntegral_mono_set_of_nonneg {f : RealFourSpace → ℝ} {S T : Set RealFourSpace} (hf : IntegrableOn f S)
    (hnn : ∀ y ∈ S, 0 ≤ f y) (hS : MeasurableSet S) (hT : T ⊆ S) :
    (∫ y in T, f y) ≤ ∫ y in S, f y :=
  setIntegral_mono_set hf ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall hnn))
    (Filter.Eventually.of_forall hT)

theorem le_setIntegral_div_pow_four_of_ball_bound {j0 : RealFourSpace → ℝ} {U : Set RealFourSpace} {CR κ : ℝ} (hCR : 0 ≤ CR)
    (hEps : ∀ y ρ, 0 < ρ → ρ ≤ 1 → ball y ρ ⊆ U →
      j0 y ≤ CR * (κ ^ 6 * ρ ^ 2 + (∫ x in ball y ρ, j0 x) / ρ ^ 4))
    (hU : MeasurableSet U) (hint : IntegrableOn j0 U) (hnn : ∀ y ∈ U, 0 ≤ j0 y) :
    ∀ y ρ T, 0 < ρ → ρ ≤ 1 → ball y ρ ⊆ T → T ⊆ U → MeasurableSet T →
      j0 y ≤ CR * (κ ^ 6 * ρ ^ 6 + ∫ x in T, j0 x) / ρ ^ 4 := by
  intro y ρ T hρ hρ1 hyT hTU hT
  have h1 := hEps y ρ hρ hρ1 (hyT.trans hTU)
  have h2 : (∫ x in ball y ρ, j0 x) ≤ ∫ x in T, j0 x :=
    setIntegral_mono_set_of_nonneg (hint.mono_set hTU) (fun x hx => hnn x (hTU hx)) hT hyT
  have hρ4 : 0 < ρ ^ 4 := by positivity
  calc j0 y ≤ CR * (κ ^ 6 * ρ ^ 2 + (∫ x in ball y ρ, j0 x) / ρ ^ 4) := h1
    _ ≤ CR * (κ ^ 6 * ρ ^ 2 + (∫ x in T, j0 x) / ρ ^ 4) := by
      gcongr
    _ = CR * (κ ^ 6 * ρ ^ 6 + ∫ x in T, j0 x) / ρ ^ 4 := by
      field_simp

end AnnulusIntegralEstimates
end MonopoleEquations
