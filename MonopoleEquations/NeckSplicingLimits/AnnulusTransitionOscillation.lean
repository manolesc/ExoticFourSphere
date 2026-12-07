import MonopoleEquations.NeckSplicingLimits.AnnulusOscillationBound
open scoped ContDiff Topology RealInnerProductSpace
open Metric Set
noncomputable section
namespace MonopoleEquations
open AnnulusOscillationBound

theorem annulusTransitionOscillationBound [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact OscillationLeDerivBound] : AnnulusTransitionOscillationBound := by
  intro r s Λ
  by_cases hΛ : Λ ≤ 1
  · refine ⟨1, one_pos, ?_⟩
    intro A h z a η ha _ _ _ x hx
    exfalso
    have := mem_annulus.1 hx
    nlinarith
  replace hΛ : 1 < Λ := not_le.1 hΛ
  set m : ℝ := (1 + Λ) / 2 with hm
  have hm1 : 1 < m := by rw [hm]; linarith
  have hmΛ : m < Λ := by rw [hm]; linarith
  have hsub : sphere (0 : RealFourSpace) m ⊆ annulus 0 1 Λ := by
    intro w hw
    rw [mem_annulus, sub_zero, mem_sphere_zero_iff_norm.1 hw]
    exact ⟨hm1, hmΛ⟩
  obtain ⟨C₀, hC₀, hCB⟩ := (Fact.out : OscillationLeDerivBound) (annulus 0 1 Λ) (sphere 0 m) (isOpen_annulus 0 1 Λ)
    (isCompact_sphere 0 m) (isPreconnected_sphere one_lt_rank 0 m) hsub
  set T : ℝ := ‖(InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s)‖
  set c : ℝ := 4 * (T + 1) with hc
  have hc0 : 0 < c := by have : 0 ≤ T := norm_nonneg _; rw [hc]; linarith
  refine ⟨c * (4 * Λ + 2 * C₀), by positivity, ?_⟩
  intro A h z a η ha hA hh hb x hx y hy
  have hη : 0 ≤ η := by
    have h1 := (hb x hx).1
    have : 0 ≤ η / a := (norm_nonneg _).trans h1
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 ha)
  have hU := isOpen_annulus z a (Λ * a)
  have hdiff : ∀ p ∈ annulus z a (Λ * a), DifferentiableAt ℝ h p := fun p hp =>
    (hh.contDiffOn.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  set B : ℝ := 2 * c * η / a with hB
  have hBd : ∀ p ∈ annulus z a (Λ * a), ‖fderiv ℝ h p‖ ≤ B := by
    intro p hp
    refine (norm_fderiv_le_norm_add_norm_gaugeTransform Fact.out Fact.out A h _ hU hA hh p hp).trans ?_
    have h1 := hb p hp
    have hq : 0 ≤ η / a := div_nonneg hη ha.le
    have hT : 0 ≤ T := norm_nonneg _
    have : B = 4 * (T + 1) * (η / a + η / a) := by rw [hB, hc]; ring
    rw [this]
    exact mul_le_mul (by linarith) (add_le_add h1.1 h1.2) (by positivity) (by positivity)
  set f : RealFourSpace → GaugeAmbientAlgebra r s := fun w => h (z + a • w) with hf
  have hmap : ∀ w ∈ annulus (0 : RealFourSpace) 1 Λ, z + a • w ∈ annulus z a (Λ * a) := by
    intro w hw
    have := mem_annulus.1 hw
    rw [sub_zero] at this
    rw [mem_annulus, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.le]
    constructor <;> nlinarith
  have hfd : ∀ w ∈ annulus (0 : RealFourSpace) 1 Λ, HasFDerivAt f
      ((fderiv ℝ h (z + a • w)).comp (a • ContinuousLinearMap.id ℝ RealFourSpace)) w := by
    intro w hw
    have h2 : HasFDerivAt (fun w : RealFourSpace => z + a • w) (a • ContinuousLinearMap.id ℝ RealFourSpace) w :=
      ((hasFDerivAt_id w).const_smul a).const_add z
    exact (hdiff _ (hmap w hw)).hasFDerivAt.comp w h2
  have hfdo : DifferentiableOn ℝ f (annulus 0 1 Λ) := fun w hw =>
    (hfd w hw).differentiableAt.differentiableWithinAt
  have hfb : ∀ w ∈ annulus (0 : RealFourSpace) 1 Λ, ‖fderiv ℝ f w‖ ≤ B * a := by
    intro w hw
    rw [(hfd w hw).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hs : ‖a • ContinuousLinearMap.id ℝ RealFourSpace‖ ≤ a := by
      refine (norm_smul_le _ _).trans ?_
      rw [Real.norm_of_nonneg ha.le]
      exact mul_le_of_le_one_right ha.le (ContinuousLinearMap.norm_id_le)
    exact mul_le_mul (hBd _ (hmap w hw)) hs (norm_nonneg _) ((norm_nonneg _).trans (hBd _ (hmap w hw)))
  have hosc := hCB (GaugeAmbientAlgebra r s) f (B * a) hfdo hfb
  have key : ∀ p ∈ annulus z a (Λ * a), ∃ w ∈ sphere (0 : RealFourSpace) m, ‖h p - f w‖ ≤ B * (Λ * a) := by
    intro p hp
    have hn : 0 < ‖p - z‖ := lt_trans ha (mem_annulus.1 hp).1
    refine ⟨(m / ‖p - z‖) • (p - z), ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hn.ne']
    · have e : f ((m / ‖p - z‖) • (p - z)) = h (z + (a * m / ‖p - z‖) • (p - z)) := by
        simp only [hf, smul_smul, mul_div_assoc]
      rw [e]
      exact norm_sub_radial_le_of_norm_fderiv_le h ha.le hp ⟨by nlinarith, by nlinarith⟩ hdiff hBd
  obtain ⟨wx, hwx, hx'⟩ := key x hx
  obtain ⟨wy, hwy, hy'⟩ := key y hy
  have hmid := hosc wx hwx wy hwy
  have e1 : B * (Λ * a) = 2 * c * η * Λ := by rw [hB]; field_simp
  have e2 : B * a = 2 * c * η := by rw [hB]; field_simp
  calc ‖h x - h y‖ = ‖(h x - f wx) + (f wx - f wy) - (h y - f wy)‖ := by congr 1; abel
    _ ≤ ‖h x - f wx‖ + ‖f wx - f wy‖ + ‖h y - f wy‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ B * (Λ * a) + C₀ * (B * a) + B * (Λ * a) := by gcongr
    _ = c * (4 * Λ + 2 * C₀) * η := by rw [e1, e2]; ring

instance instFactShellOscillationBound [Fact CurvatureGaugeCovariant] [Fact FactorwiseNormalizeIsSmoothRetraction]
    [Fact OscillationLeDerivBound] : Fact AnnulusTransitionOscillationBound := ⟨annulusTransitionOscillationBound⟩

end MonopoleEquations
