import MonopoleEquations.NeckSplicingLimits.ParentScaleAsymptotics
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeConcentration

section
variable {ι J : Type} [Fintype J] [DecidableEq J] {l : Ultrafilter ι} {par : J → Option J}
  {att base : J → RealFourSpace} {z : J → ι → RealFourSpace} {lam : J → ι → ℝ} {L : J → ι → RealFourSpace →L[ℝ] RealFourSpace}
  {L₀ : J → RealFourSpace →L[ℝ] RealFourSpace} {u : J → ι → RealFourSpace → ℝ} {u' : J → RealFourSpace → ℝ} {v₀ : J} {y : ι → RealFourSpace}
  {μ : ι → ℝ} {M : ι → RealFourSpace →L[ℝ] RealFourSpace} {M₀ : RealFourSpace →L[ℝ] RealFourSpace}
  (hT : AffineChartForest (l : Filter ι) par att base z lam L L₀)
  (hA : ForestDensityProfiles (l : Filter ι) par att base z lam L u u')
  (hS : ShrinkingAffineChart (l : Filter ι) y μ M (base v₀) M₀)
include hT hA hS

lemma eventually_ball_subset_ball_parentScale (v : J) (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ)
    (h1 : Tendsto (fun n => μ n / parentScale par lam v n) l (𝓝 0))
    (h2 : Tendsto (fun n => ‖y n - z v n‖ / parentScale par lam v n) l (𝓝 0)) :
    ∀ᶠ n in (l : Filter ι), ball (y n) (R * μ n) ⊆ ball (z v n) (δ * parentScale par lam v n) := by
  have e1 := eventually_lt_mul_of_tendsto_div_zero (l : Filter ι) (parentScale_pos hT v) h1 (k := δ / (2 * R)) (by positivity)
  have e2 := eventually_lt_mul_of_tendsto_div_zero (l : Filter ι) (parentScale_pos hT v) h2 (k := δ / 2) (by positivity)
  filter_upwards [e1, e2] with n a1 a2
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx ⊢
  have b1 : R * μ n < δ / 2 * parentScale par lam v n := by
    calc R * μ n < R * (δ / (2 * R) * parentScale par lam v n) := mul_lt_mul_of_pos_left a1 hR
      _ = δ / 2 * parentScale par lam v n := by field_simp
  have := norm_sub_le_norm_sub_add_norm_sub x (y n) (z v n)
  linarith

lemma concentratesNear_of_neck_region (v : J) (hv : IsDescendant par v v₀)
    (h1 : Tendsto (fun n => μ n / parentScale par lam v n) l (𝓝 0))
    (h2 : Tendsto (fun n => ‖y n - z v n‖ / parentScale par lam v n) l (𝓝 0))
    (hs : Tendsto (fun n => ‖y n - z v n‖ / lam v n) l atTop)
    (hm : Tendsto (fun n => ‖y n - z v n‖ / μ n) l atTop) : ConcentratesNear l (u v₀) y μ := by
  apply concentratesNear_of_integral_abs_le _ _ _ _ hS.scale_pos
  intro R hR η hη
  obtain ⟨R', hR', δ, hδ, hn⟩ := hA.no_mass_on_neck v η hη
  have e0 := eventually_ball_subset_ball_parentScale hT hA hS v R δ hR hδ h1 h2
  have e3 := eventually_mul_lt_of_tendsto_div_atTop (l : Filter ι) (hT.shrinkingAffineChart v).scale_pos hs (2 * R')
  have e4 := eventually_mul_lt_of_tendsto_div_atTop (l : Filter ι) hS.scale_pos hm (2 * R)
  filter_upwards [hn, e0, e3, e4] with n hn' a0 a3 a4
  rw [density_eq_of_isDescendant hA hv] at hn'
  have hsub : ball (y n) (R * μ n) ⊆ annulus (z v n) (R' * lam v n) (δ * parentScale par lam v n) := by
    intro x hx
    refine ⟨a0 hx, ?_⟩
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_closedBall, dist_eq_norm, not_le]
    have := norm_sub_le_norm_sub_add_norm_sub (y n) x (z v n)
    rw [norm_sub_rev (y n) x] at this
    linarith
  refine ⟨hn'.1.mono_set hsub, le_trans ?_ hn'.2⟩
  exact setIntegral_mono_set hn'.1.abs (ae_of_all _ fun x => abs_nonneg _) hsub.eventuallyLE

lemma concentratesNear_of_bounded_dist_small_scale (hB : SubtreeMassConcentration) (v : J) (hv : IsDescendant par v v₀)
    (h1 : Tendsto (fun n => μ n / parentScale par lam v n) l (𝓝 0))
    (h2 : Tendsto (fun n => ‖y n - z v n‖ / parentScale par lam v n) l (𝓝 0))
    (hq : Tendsto (fun n => lam v n / μ n) l (𝓝 0)) (C' : ℝ)
    (hb : ∀ᶠ n in (l : Filter ι), ‖y n - z v n‖ / μ n ≤ C') : ConcentratesNear l (u v₀) y μ := by
  have hu := density_eq_of_isDescendant hA hv
  obtain ⟨a, ha⟩ := exists_tendsto_of_eventually_norm_le l (fun n => (μ n)⁻¹ • (z v n - y n)) C' (by
    filter_upwards [hb] with n hn
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hS.scale_pos n), norm_sub_rev,
      inv_mul_eq_div]
    exact hn)
  have hC := (hB ι J l par att base z lam L L₀ hT u u' hA v).1
  have hCa := (hB ι J l par att base z lam L L₀ hT _ _ (forestDensityProfiles_abs hA) v).1
  obtain ⟨δa, hδa, hCa'⟩ := hCa 1 one_pos
  obtain ⟨τ, hτ, hI⟩ := exists_integrableOn_closedBall_base hA v₀
  refine ⟨z v, a, |(L₀ v).det| * subtreeMass par (fun w => ∫ y, u' w y) v,
    |(L₀ v).det| * subtreeMass par (fun w => ∫ y, |u' w y|) v + 1, ha, fun η hη R hR => ?_⟩
  obtain ⟨R', hR', δ₁, hδ₁, hn⟩ := hA.no_mass_on_neck v (η / 2) (by positivity)
  obtain ⟨δ₀, hδ₀, hC'⟩ := hC (η / 2) (by positivity)
  set δ := min (min δ₁ δ₀) (min δa (τ / 2)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ0 : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hδa' : δ ≤ δa := (min_le_right _ _).trans (min_le_left _ _)
  have hδτ : δ ≤ τ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨fun n => R' * lam v n, fun ε hε => ?_, ?_⟩
  · filter_upwards [eventually_lt_mul_of_tendsto_div_zero (l : Filter ι) hS.scale_pos hq (k := ε / R') (by positivity)] with n hn
    calc R' * lam v n ≤ R' * (ε / R' * μ n) := mul_le_mul_of_nonneg_left hn.le hR'.le
      _ = ε * μ n := by field_simp
  have hz : Tendsto (z v) (l : Filter ι) (𝓝 (base v₀)) := by
    rw [← base_eq_of_isDescendant hT hv]; exact (hT.shrinkingAffineChart v).tendsto_center
  have ev_sub := eventually_closedBall_subset_closedBall (l : Filter ι) hz hτ (s := fun n => δ * parentScale par lam v n) (by
    filter_upwards [eventually_parentScale_le_one hT v] with n hn
    calc δ * parentScale par lam v n ≤ δ * 1 := mul_le_mul_of_nonneg_left hn hδ.le
      _ ≤ τ / 2 := by linarith)
  have e0 := eventually_ball_subset_ball_parentScale hT hA hS v R δ hR hδ h1 h2
  have e5 := eventually_lt_mul_of_tendsto_div_zero (l : Filter ι) (parentScale_pos hT v) (tendsto_div_parentScale_zero hT v) (k := δ / R')
    (by positivity)
  filter_upwards [hI, ev_sub, e0, e5, hn, hC' δ ⟨hδ, hδ0⟩, hCa' δ ⟨hδ, hδa'⟩] with n I0 S0 a0 a5 N0 C0 Ca0
  rw [hu] at N0 C0 Ca0
  set P := parentScale par lam v n with hP
  have hRl : R' * lam v n < δ * P := by
    calc R' * lam v n < R' * (δ / R' * P) := mul_lt_mul_of_pos_left a5 hR'
      _ = δ * P := by field_simp
  have hPp : 0 < P := parentScale_pos hT v n
  have hB1 : closedBall (z v n) (R' * lam v n) ∪ annulus (z v n) (R' * lam v n) (δ * P) =
      ball (z v n) (δ * P) := union_diff_cancel (closedBall_subset_ball hRl)
  have hIb : IntegrableOn (u v₀ n) (ball (z v n) (δ * P)) :=
    I0.mono_set (ball_subset_closedBall.trans S0)
  have hann : annulus (z v n) (R' * lam v n) (δ * P) ⊆ annulus (z v n) (R' * lam v n) (δ₁ * P) :=
    diff_subset_diff_left (ball_subset_ball (mul_le_mul_of_nonneg_right hδ1 hPp.le))
  have i1 : IntegrableOn (u v₀ n) (closedBall (z v n) (R' * lam v n)) :=
    hIb.mono_set (closedBall_subset_ball hRl)
  have i2 : IntegrableOn (u v₀ n) (ball (y n) (R * μ n)) := hIb.mono_set a0
  have i3 : IntegrableOn (u v₀ n) (annulus (z v n) (R' * lam v n) (δ * P)) :=
    hIb.mono_set diff_subset
  have A1 : (∫ x in annulus (z v n) (R' * lam v n) (δ * P), |u v₀ n x|) ≤ η / 2 :=
    le_trans (setIntegral_mono_set N0.1.abs (ae_of_all _ fun x => abs_nonneg _)
      hann.eventuallyLE) N0.2
  have j1 : (∫ x in ball (z v n) (δ * P), u v₀ n x) =
      (∫ x in closedBall (z v n) (R' * lam v n), u v₀ n x) +
        ∫ x in annulus (z v n) (R' * lam v n) (δ * P), u v₀ n x := by
    rw [← hB1]
    exact setIntegral_union disjoint_sdiff_right (measurableSet_ball.diff measurableSet_closedBall) i1 i3
  have A2 := abs_integral_le_integral_abs (f := u v₀ n)
    (μ := volume.restrict (annulus (z v n) (R' * lam v n) (δ * P)))
  refine ⟨i1, i2, ?_, ?_, ?_⟩
  · rw [j1] at C0
    set X := ∫ x in closedBall (z v n) (R' * lam v n), u v₀ n x
    set Y := ∫ x in annulus (z v n) (R' * lam v n) (δ * P), u v₀ n x
    have key := abs_sub (X + Y - |(L₀ v).det| * subtreeMass par (fun w => ∫ y, u' w y) v) Y
    rw [show X + Y - |(L₀ v).det| * subtreeMass par (fun w => ∫ y, u' w y) v - Y =
      X - |(L₀ v).det| * subtreeMass par (fun w => ∫ y, u' w y) v by ring] at key
    have : |Y| ≤ η / 2 := A2.trans A1
    linarith
  · have := setIntegral_mono_set (s := closedBall (z v n) (R' * lam v n)) hIb.abs
      (ae_of_all _ fun x => abs_nonneg _) (closedBall_subset_ball hRl).eventuallyLE
    have h' := (abs_le.1 Ca0).2
    linarith
  · have hsub : ball (y n) (R * μ n) \ closedBall (z v n) (R' * lam v n) ⊆
        annulus (z v n) (R' * lam v n) (δ₁ * P) := fun x hx => hann ⟨a0 hx.1, hx.2⟩
    have := setIntegral_mono_set N0.1.abs (ae_of_all _ fun x => abs_nonneg _) hsub.eventuallyLE
    linarith [N0.2]

end

end BubbleTreeConcentration
end MonopoleEquations
