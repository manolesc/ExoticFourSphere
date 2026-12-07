import MonopoleEquations.NeckSplicingLimits.NeckWeightAnnulusIntegrals
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckWeightIntegrals

theorem integrableOn_and_integral_abs_le_of_abs_le_neckWeight {u : RealFourSpace → ℝ} {z : RealFourSpace} {a b θ K : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hK : 0 ≤ K)
    (hc : ContinuousOn u (annulus z a b))
    (hb : ∀ x ∈ annulus z a b, |u x| ≤ K * (neckWeight θ a b ‖x - z‖ ^ 2 / ‖x - z‖ ^ 4)) :
    IntegrableOn u (annulus z a b) ∧ ∫ x in annulus z a b, |u x| ≤ K * (8 * unitBallVolume / θ) := by
  have hV := unitBallVolume_pos
  rcases le_or_gt b a with hab | hab
  · have e : annulus z a b = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
      have := mem_annulus.1 hx; linarith [this.1, this.2]
    rw [e]; simp only [integrableOn_empty, Measure.restrict_empty, integral_zero_measure, true_and]
    positivity
  have hbp : 0 < b := by linarith
  have hg : IntegrableOn (fun y => K * neckWeightSqBound z θ a b y) (annulus z a b) := (integrableOn_neckWeightSqBound z ha).const_mul K
  have hpt : ∀ x ∈ annulus z a b, |u x| ≤ K * neckWeightSqBound z θ a b x := by
    intro x hx
    have ht := mem_annulus.1 hx
    exact (hb x hx).trans (mul_le_mul_of_nonneg_left (neckWeight_sq_div_pow_four_le ha hbp (by linarith [ht.1])) hK)
  have hu : IntegrableOn u (annulus z a b) := by
    refine Integrable.mono' hg (hc.aestronglyMeasurable (measurableSet_annulus z a b)) ?_
    exact (ae_restrict_iff' (measurableSet_annulus z a b)).2 (Filter.Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs]; exact hpt x hx)
  refine ⟨hu, ?_⟩
  calc ∫ x in annulus z a b, |u x| ≤ ∫ x in annulus z a b, K * neckWeightSqBound z θ a b x :=
        setIntegral_mono_on hu.abs hg (measurableSet_annulus z a b) hpt
    _ = K * ∫ x in annulus z a b, neckWeightSqBound z θ a b x := integral_const_mul _ _
    _ ≤ K * (8 * unitBallVolume / θ) := mul_le_mul_of_nonneg_left (integral_neckWeightSqBound_le z hθ ha hab.le) hK

theorem neckMassVanishes_of_abs_le_mul {ι : Type} {l : Filter ι} {f : ι → RealFourSpace → ℝ} {z : ι → RealFourSpace} {lam ρ : ι → ℝ}
    (hpos : ∀ᶠ n in l, 0 < lam n ∧ 0 < ρ n) (hN : NeckPointwiseDecay l f z lam ρ) :
    ∀ (f' u : ι → RealFourSpace → ℝ) (z₀ : RealFourSpace) (c τ : ℝ), 0 < τ → NeckPointwiseDecay l f' z lam ρ → Tendsto z l (𝓝 z₀) →
    (∀ᶠ n in l, ρ n ≤ 1 ∧ ContinuousOn (u n) (ball z₀ τ) ∧ ∀ x ∈ ball z₀ τ,
      0 ≤ f n x ∧ 0 ≤ f' n x ∧ |u n x| ≤ c * f n x * f' n x) → NeckMassVanishes l u z lam ρ := by
  intro f' u z₀ c τ hτ hN' hz hev
  obtain ⟨θ1, hθ1, H1⟩ := exists_eventually_le_neckWeight_div_sq hpos hN
  obtain ⟨θ2, hθ2, H2⟩ := exists_eventually_le_neckWeight_div_sq hpos hN'
  have hθ : 0 < min θ1 θ2 := lt_min hθ1 hθ2
  intro η hη
  have hV := unitBallVolume_pos
  have hc1 : 0 < |c| + 1 := by positivity
  obtain ⟨R1, hR1, δ1, hδ1, G1⟩ := H1 (min θ1 θ2) ⟨hθ, min_le_left _ _⟩ 1 one_pos
  obtain ⟨R2, hR2, δ2, hδ2, G2⟩ := H2 (min θ1 θ2) ⟨hθ, min_le_right _ _⟩
    (η * min θ1 θ2 / (8 * unitBallVolume * (|c| + 1))) (by positivity)
  set θ := min θ1 θ2 with hθdef
  set η2 := η * θ / (8 * unitBallVolume * (|c| + 1)) with hη2
  have hη2p : 0 < η2 := by positivity
  set R := max R1 R2
  set δ := min (min δ1 δ2) (τ / 2)
  have hR : 0 < R := lt_max_of_lt_left hR1
  have hδ : 0 < δ := by positivity
  refine ⟨R, hR, δ, hδ, ?_⟩
  have hz' : ∀ᶠ n in l, dist (z n) z₀ < τ / 2 := (Metric.tendsto_nhds.1 hz) _ (by positivity)
  filter_upwards [G1 R (le_max_left _ _) δ ⟨hδ, (min_le_left _ _).trans (min_le_left _ _)⟩,
    G2 R (le_max_right _ _) δ ⟨hδ, (min_le_left _ _).trans (min_le_right _ _)⟩, hev, hpos, hz']
    with n g1 g2 hv hp hzn
  have ha : 0 < R * lam n := mul_pos hR hp.1
  have hbτ : δ * ρ n ≤ τ / 2 :=
    (mul_le_of_le_one_right hδ.le hv.1).trans (min_le_right _ _)
  have sub : annulus (z n) (R * lam n) (δ * ρ n) ⊆ ball z₀ τ := by
    intro x hx
    have ht := mem_annulus.1 hx
    rw [mem_ball]
    calc dist x z₀ ≤ dist x (z n) + dist (z n) z₀ := dist_triangle _ _ _
      _ < τ := by rw [dist_eq_norm]; linarith [ht.2]
  have est := integrableOn_and_integral_abs_le_of_abs_le_neckWeight (u := u n) (K := (|c| + 1) * η2) ha hθ (by positivity) (hv.2.1.mono sub)
    (fun x hx => by
      have ht := mem_annulus.1 hx
      have hb := (hv.2.2 x (sub hx))
      set F := f n x
      set F' := f' n x
      set om := neckWeight θ (R * lam n) (δ * ρ n) ‖x - z n‖
      have hom : 0 ≤ om := neckWeight_nonneg _ _ _ _ ha.le (mul_pos hδ hp.2).le (norm_nonneg _)
      have htp : 0 < ‖x - z n‖ := by linarith [ht.1]
      set P := om / ‖x - z n‖ ^ 2
      have hP : 0 ≤ P := by positivity
      have hF : F ≤ P := by have := g1 x hx; rwa [one_mul] at this
      have hF' : F' ≤ η2 * P := by have := g2 x hx; rwa [mul_div_assoc] at this
      calc |u n x| ≤ c * F * F' := hb.2.2
        _ ≤ |c| * F * F' := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self c) hb.1) hb.2.1
        _ ≤ |c| * P * (η2 * P) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hF (abs_nonneg c)) hF' hb.2.1
            exact mul_nonneg (abs_nonneg c) hP
        _ ≤ (|c| + 1) * η2 * (P * P) := by nlinarith [mul_nonneg hη2p.le (mul_nonneg hP hP)]
        _ = (|c| + 1) * η2 * (om ^ 2 / ‖x - z n‖ ^ 4) := by simp only [P]; ring)
  refine ⟨est.1, est.2.trans (le_of_eq ?_)⟩
  rw [hη2]; field_simp

end NeckWeightIntegrals
end MonopoleEquations
