import MonopoleEquations.NeckSplicingLimits.AffineChartForest
open scoped Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeBallEstimates

lemma eventually_norm_bounds_of_tendsto_invertible {ι : Type} {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace}
    (hL : Tendsto L l (𝓝 L₀)) (hi : L₀.IsInvertible) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ n in l, ∀ y, c * ‖y‖ ≤ ‖L n y‖ ∧ ‖L n y‖ ≤ C * ‖y‖ := by
  obtain ⟨e, rfl⟩ := hi
  set k := ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ + 1 with hk
  have hk0 : 0 < k := by positivity
  have h1 : ∀ y, ‖y‖ ≤ k * ‖e y‖ := by
    intro y
    calc ‖y‖ = ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace) (e y)‖ := by simp
      _ ≤ ‖(e.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖e y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ k * ‖e y‖ := by gcongr; linarith
  have hc : 0 < 1 / (2 * k) := by positivity
  refine ⟨1 / (2 * k), hc, ‖(e : RealFourSpace →L[ℝ] RealFourSpace)‖ + 1 / (2 * k), by positivity, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.1 hL) _ hc] with n hn y
  rw [dist_eq_norm] at hn
  have h2 : ‖L n y - e y‖ ≤ 1 / (2 * k) * ‖y‖ := by
    calc ‖L n y - e y‖ = ‖(L n - (e : RealFourSpace →L[ℝ] RealFourSpace)) y‖ := by simp
      _ ≤ ‖L n - (e : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by gcongr
  have h3 : ‖e y‖ ≤ ‖(e : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖y‖ := (e : RealFourSpace →L[ℝ] RealFourSpace).le_opNorm y
  have h4 : 2 * (1 / (2 * k) * ‖y‖) ≤ ‖e y‖ := by
    have : 2 * (1 / (2 * k) * ‖y‖) = ‖y‖ / k := by field_simp
    rw [this, div_le_iff₀ hk0, mul_comm]; exact h1 y
  have h5 := norm_sub_norm_le (L n y) (e y)
  have h6 := norm_sub_norm_le (e y) (L n y)
  rw [norm_sub_rev] at h6
  constructor
  · linarith
  · rw [add_mul]; linarith

lemma integral_eq_abs_det_mul_integral_affineRescale (z : RealFourSpace) {lam c : ℝ} (L : RealFourSpace →L[ℝ] RealFourSpace) (hl : 0 < lam) (hc : 0 < c)
    (hL : ∀ y, c * ‖y‖ ≤ ‖L y‖) (u : RealFourSpace → ℝ) {B : Set RealFourSpace} (hB : MeasurableSet B)
    (hu : IntegrableOn u B) :
    IntegrableOn (fun y => lam ^ 4 * u (affineRescale z lam L y)) (affineRescale z lam L ⁻¹' B) ∧
    ∫ x in B, u x = |L.det| * ∫ y in affineRescale z lam L ⁻¹' B, lam ^ 4 * u (affineRescale z lam L y) := by
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have := hL y
    rw [hy, norm_zero] at this
    have h2 : ‖y‖ ≤ 0 := by nlinarith [norm_nonneg y]
    exact norm_le_zero_iff.1 h2
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : RealFourSpace →ₗ[ℝ] RealFourSpace))).1 hinj
  have hdet : L.det ≠ 0 := by
    intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot (f := (L : RealFourSpace →ₗ[ℝ] RealFourSpace))).1 h
      (LinearMap.ker_eq_bot.2 hinj)
  have hd : ∀ y, HasFDerivAt (affineRescale z lam L) (lam • L) y := fun y =>
    ((L.hasFDerivAt (x := y)).const_smul lam).const_add z
  have hcont : Continuous (affineRescale z lam L) := continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  have hAi : Function.Injective (affineRescale z lam L) := by
    intro a b hab
    simp only [affineRescale, add_right_inj] at hab
    exact hinj (smul_right_injective _ hl.ne' hab)
  have hAs : Function.Surjective (affineRescale z lam L) := by
    intro x
    obtain ⟨y, hy⟩ := hsurj (lam⁻¹ • (x - z))
    exact ⟨y, by simp [affineRescale, hy, smul_smul, hl.ne']⟩
  have hE : MeasurableSet (affineRescale z lam L ⁻¹' B) := hcont.measurable hB
  have him : affineRescale z lam L '' (affineRescale z lam L ⁻¹' B) = B := image_preimage_eq _ hAs
  have hdd : |(lam • L).det| = |L.det| * lam ^ 4 := by
    have : (lam • L).det = lam ^ 4 * L.det := by
      have := LinearMap.det_smul lam (L : RealFourSpace →ₗ[ℝ] RealFourSpace)
      rw [finrank_euclideanSpace_fin] at this
      exact this
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < lam ^ 4), mul_comm]
  have h1 := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hE
    (fun x _ => (hd x).hasFDerivWithinAt) hAi.injOn u
  have h2 := integral_image_eq_integral_abs_det_fderiv_smul volume hE
    (fun x _ => (hd x).hasFDerivWithinAt) hAi.injOn u
  rw [him] at h1 h2
  simp only [hdd, smul_eq_mul, mul_assoc] at h1 h2
  refine ⟨?_, by rw [h2, integral_const_mul]⟩
  exact (integrable_const_mul_iff (IsUnit.mk0 _ (abs_ne_zero.2 hdet)) _).1 (h1.1 hu)

def exceptionalSet {C : Type} (att : C → RealFourSpace) (r : ℝ) : Set RealFourSpace := (ball 0 (1 / r))ᶜ ∪ ⋃ c, ball (att c) r

lemma measurableSet_exceptionalSet {C : Type} [Fintype C] (att : C → RealFourSpace) (r : ℝ) : MeasurableSet (exceptionalSet att r) :=
  measurableSet_ball.compl.union (MeasurableSet.iUnion fun _ => measurableSet_ball)

lemma exists_integral_abs_exceptionalSet_le {C : Type} [Fintype C] (att : C → RealFourSpace) {f : RealFourSpace → ℝ} (hf : Integrable f)
    {η : ℝ} (hη : 0 < η) : ∃ r > 0, (∫ y in exceptionalSet att r, |f y|) ≤ η := by
  have hanti : Antitone fun k : ℕ => exceptionalSet att (1 / ((k : ℝ) + 1)) := by
    intro a b hab
    have h : (a : ℝ) ≤ b := by exact_mod_cast hab
    refine union_subset_union (compl_subset_compl.2 (ball_subset_ball ?_))
      (iUnion_mono fun c => ball_subset_ball ?_)
    · simp only [one_div, inv_inv]; linarith
    · gcongr
  have h := tendsto_setIntegral_of_antitone (μ := volume) (f := fun y => |f y|)
    (fun k : ℕ => measurableSet_exceptionalSet att (1 / ((k : ℝ) + 1))) hanti ⟨0, hf.abs.integrableOn⟩
  have hsub : (⋂ k : ℕ, exceptionalSet att (1 / ((k : ℝ) + 1))) ⊆ range att := by
    intro x hx
    by_contra hx'
    have h1 : ∀ᶠ k : ℕ in atTop, ∀ c, 1 / ((k : ℝ) + 1) < dist x (att c) := by
      rw [eventually_all]
      intro c
      have : 0 < dist x (att c) := dist_pos.2 fun h => hx' ⟨c, h.symm⟩
      exact tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds this)
    have h2 : ∀ᶠ k : ℕ in atTop, ‖x‖ ≤ (k : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    rcases mem_iInter.1 hx k with h | h
    · apply h
      simp only [one_div, inv_inv, mem_ball_zero_iff]; linarith
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      exact lt_asymm (hk1 c) hc
  have h0 : volume (⋂ k : ℕ, exceptionalSet att (1 / ((k : ℝ) + 1))) = 0 :=
    measure_mono_null hsub ((finite_range att).measure_zero _)
  rw [setIntegral_measure_zero _ h0] at h
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds hη)).exists
  exact ⟨_, by positivity, hk.le⟩

lemma abs_setIntegral_le_of_subset {u : RealFourSpace → ℝ} {S T : Set RealFourSpace} (hST : S ⊆ T) (hu : IntegrableOn u T) :
    |∫ x in S, u x| ≤ ∫ x in T, |u x| :=
  (abs_integral_le_integral_abs).trans
    (setIntegral_mono_set hu.abs (Eventually.of_forall fun _ => abs_nonneg _) hST.eventuallyLE)

lemma abs_integral_sub_setIntegral_le_of_dist_lt {g f : RealFourSpace → ℝ} {E K S : Set RealFourSpace} {ε : ℝ} (hE : MeasurableSet E) (hEK : E ⊆ K)
    (hK : volume K < ⊤) (hS : Eᶜ ⊆ S) (hf : Integrable f) (hg : IntegrableOn g E) (hε : 0 ≤ ε)
    (hc : ∀ y ∈ K, dist (f y) (g y) < ε) :
    |(∫ y in E, g y) - ∫ y, f y| ≤ ε * volume.real K + ∫ y in S, |f y| := by
  rw [← integral_add_compl hE hf]
  have h1 : |∫ y in Eᶜ, f y| ≤ ∫ y in S, |f y| := abs_setIntegral_le_of_subset hS hf.integrableOn
  have h2 : ‖∫ y in E, (g y - f y)‖ ≤ ε * volume.real E :=
    norm_setIntegral_le_of_norm_le_const ((measure_mono hEK).trans_lt hK) fun y hy => by
      rw [← dist_eq_norm, dist_comm]; exact (hc y (hEK hy)).le
  rw [integral_sub hg hf.integrableOn, Real.norm_eq_abs] at h2
  have h3 : volume.real E ≤ volume.real K := measureReal_mono hEK hK.ne
  have h4 : ε * volume.real E ≤ ε * volume.real K := by gcongr
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma abs_setIntegral_sub_integral_closedBall_le {u : RealFourSpace → ℝ} {z : RealFourSpace} {a a' b η : ℝ} {S : Set RealFourSpace}
    (h1 : IntegrableOn u (closedBall z a')) (h2 : IntegrableOn u (annulus z a b))
    (h3 : (∫ x in annulus z a b, |u x|) ≤ η) (ha : a ≤ a') (hS1 : closedBall z a' ⊆ S)
    (hS2 : S ⊆ ball z b) : |(∫ x in S, u x) - ∫ x in closedBall z a', u x| ≤ η := by
  have hsub : S \ closedBall z a' ⊆ annulus z a b := fun x hx =>
    ⟨hS2 hx.1, fun h => hx.2 (closedBall_subset_closedBall ha h)⟩
  have hi : IntegrableOn u S := by
    rw [← sdiff_union_of_subset hS1]
    exact (h2.mono_set hsub).union h1
  rw [← setIntegral_sdiff measurableSet_closedBall hi hS1]
  exact (abs_setIntegral_le_of_subset hsub h2).trans h3

end BubbleTreeBallEstimates
end MonopoleEquations
