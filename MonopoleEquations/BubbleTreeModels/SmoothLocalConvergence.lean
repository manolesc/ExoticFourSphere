import MonopoleEquations.BubbleTreeModels.BubbleTreeConvergence
import MonopoleEquations.BubblingCompactness.BlowUpScalingStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledLocalModelConvergence

section
variable {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem tendstoSmoothLocally_mono {l : Filter ι} {U O : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g)
    (hO : IsOpen O) (hs : O ⊆ U) : TendstoSmoothLocally l O f g :=
  ⟨hO, h.contDiffOn.mono hs, fun x hx => h.tendsto_iteratedFDeriv x (hs hx)⟩

theorem tendsto_apply_of_tendstoSmoothLocally {l : Filter ι} {U : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g)
    {x : ι → E} {x₀ : E} (hx₀ : x₀ ∈ U) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun n => f n (x n)) l (𝓝 (g x₀)) := by
  obtain ⟨ρ, hρ, H⟩ := h.tendsto_iteratedFDeriv x₀ hx₀ 0
  have hg : Tendsto (fun n => g (x n)) l (𝓝 (g x₀)) :=
    (h.contDiffOn.continuousOn.continuousAt (h.isOpen.mem_nhds hx₀)).tendsto.comp hx
  have h0 : Tendsto (fun n => f n (x n) - g (x n)) l (𝓝 0) := by
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [H (ε / 2) (by linarith), hx (ball_mem_nhds x₀ hρ)] with n hn hb
    have := hn.2 0 le_rfl (x n) hb
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp] at this
    simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at this
    linarith
  simpa using h0.add hg

theorem contDiffOn_iteratedFDeriv_of_contDiffOn_prod {U : Set E} (hU : IsOpen U) {F : ℝ → E → W}
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × E => F z.1 z.2) (univ ×ˢ U)) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => iteratedFDeriv ℝ j (F z.1) z.2) (univ ×ˢ U) := by
  induction j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E W).symm.contDiff.comp_contDiffOn hF
  | succ j ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    refine (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) W).symm.contDiff.comp_contDiffOn ?_
    intro z hz
    have h1 := ih.contDiffAt ((isOpen_univ.prod hU).mem_nhds hz)
    have h2 : ContDiffAt ℝ ∞ (Function.uncurry fun (w : ℝ × E) (y : E) => iteratedFDeriv ℝ j (F w.1) y)
        (z, z.2) :=
      ContDiffAt.comp (g := fun z : ℝ × E => iteratedFDeriv ℝ j (F z.1) z.2) (f := fun w : (ℝ × E) × E => (w.1.1, w.2))
        (z, z.2) h1 (by fun_prop)
    exact (ContDiffAt.fderiv (m := ∞) h2 contDiffAt_snd (by simp)).contDiffWithinAt

theorem tendstoSmoothLocally_of_contDiffOn_prod [FiniteDimensional ℝ E] {l : Filter ι} {U : Set E} (hU : IsOpen U) {F : ℝ → E → W}
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × E => F z.1 z.2) (univ ×ˢ U)) {t : ι → ℝ} {t₀ : ℝ}
    (ht : Tendsto t l (𝓝 t₀)) : TendstoSmoothLocally l U (fun n => F (t n)) (F t₀) := by
  have hs : ∀ τ, ContDiffOn ℝ ∞ (F τ) U := fun τ =>
    hF.comp (f := fun x : E => (τ, x)) (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩
  refine ⟨hU, hs _, fun x hx k => ?_⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x hx
  have hK : closedBall x (δ / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hδU
  refine ⟨δ / 2, by linarith, fun ε hε => ?_⟩
  have : ∀ j : ℕ, ∀ᶠ n in l, ∀ y ∈ ball x (δ / 2),
      ‖iteratedFDeriv ℝ j (F (t n)) y - iteratedFDeriv ℝ j (F t₀) y‖ ≤ ε := by
    intro j
    obtain ⟨v, hv, H⟩ := (isCompact_closedBall x (δ / 2)).mem_uniformity_of_prod
      (f := fun τ y => iteratedFDeriv ℝ j (F τ) y) (s := univ) (q := t₀)
      ((contDiffOn_iteratedFDeriv_of_contDiffOn_prod hU hF j).continuousOn.mono (prod_mono subset_rfl hK)) (mem_univ _)
      (dist_mem_uniformity hε)
    rw [nhdsWithin_univ] at hv
    filter_upwards [ht hv] with n hn y hy
    have := H _ hn y (ball_subset_closedBall hy)
    simp only [mem_ofPred_eq, dist_eq_norm] at this
    exact this.le
  have h2 : ∀ᶠ n in l, ∀ j ∈ Iic k, ∀ y ∈ ball x (δ / 2),
      ‖iteratedFDeriv ℝ j (F (t n)) y - iteratedFDeriv ℝ j (F t₀) y‖ ≤ ε :=
    (eventually_all_finite (finite_Iic k)).2 fun j _ => this j
  filter_upwards [h2] with n hn
  exact ⟨(hs _).mono (ball_subset_closedBall.trans hK), fun j hj => hn j hj⟩
end

theorem tendsto_integral_mul_of_continuousConvergence [Fact TendstoIntegralOfContinuousConvergence] {ι Θ : Type} [TopologicalSpace Θ] [T2Space Θ] [SecondCountableTopology Θ]
    [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] (μ : Measure Θ)
    [IsFiniteMeasureOnCompacts μ] (l : Ultrafilter ι) {φ : Θ → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) {G : Set Θ} (hG : IsOpen G) (h0 : μ (tsupport φ \ G) = 0)
    {f : ι → Θ → ℝ} {f₀ : Θ → ℝ} {C : ℝ} (hf₀ : ContinuousOn f₀ (tsupport φ))
    (hf : ∀ᶠ n in (l : Filter ι), ContinuousOn (f n) (tsupport φ) ∧ ∀ θ ∈ tsupport φ, |f n θ| ≤ C)
    (hl : ∀ (θ : ι → Θ) (θ₀ : Θ), θ₀ ∈ tsupport φ → θ₀ ∈ G → (∀ n, θ n ∈ tsupport φ) → Tendsto θ l (𝓝 θ₀) →
      Tendsto (fun n => f n (θ n)) l (𝓝 (f₀ θ₀))) :
    Tendsto (fun n => ∫ θ, φ θ * f n θ ∂μ) l (𝓝 (∫ θ, φ θ * f₀ θ ∂μ)) := by
  obtain ⟨D, hD⟩ := hφ.bounded_above_of_compact_support hc
  have e : ∀ u : Θ → ℝ, ∫ θ in tsupport φ, φ θ * u θ ∂μ = ∫ θ, φ θ * u θ ∂μ := fun u =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have := (Fact.out : TendstoIntegralOfContinuousConvergence) ι Θ ℝ μ l (tsupport φ) G (fun n θ => φ θ * f n θ) (fun θ => φ θ * f₀ θ)
    (D * C) hc hG h0 (hφ.continuousOn.mul (hf₀.mono inter_subset_left)) ?_ ?_
  · simpa only [e] using this
  · filter_upwards [hf] with n hn
    refine ⟨(hφ.continuousOn.mul hn.1).aestronglyMeasurable (isClosed_tsupport φ).measurableSet,
      fun θ hθ => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hD θ) (hn.2 θ hθ) (norm_nonneg _) ((norm_nonneg _).trans (hD θ))
  · intro θ θ₀ h1 h2 h3
    exact ((hφ.tendsto _).comp h3).mul (hl θ θ₀ h1.1 h1.2 h2 h3)

theorem measure_inter_preimage_eq_zero_of_leftInverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {f g : E → E} {S T N : Set E}
    (hg : DifferentiableOn ℝ g T) (h : ∀ x ∈ S, f x ∈ T ∧ g (f x) = x) (hN : μ N = 0) :
    μ (S ∩ f ⁻¹' N) = 0 := by
  refine measure_mono_null (t := g '' (T ∩ N)) (fun x hx => ⟨f x, ⟨(h x hx.1).1, hx.2⟩, (h x hx.1).2⟩) ?_
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ (hg.mono inter_subset_left)
    (measure_mono_null inter_subset_right hN)

variable {r s : ℕ}
theorem norm_le_one_of_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) : ‖g‖ ≤ 1 := by
  have h1 : ‖(1 : GaugeAmbientAlgebra r s)‖ ≤ 1 := by
    rw [Prod.norm_def]
    exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp)
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp)
  have h2 := CStarRing.norm_star_mul_self (x := g)
  rw [hg.1] at h2
  nlinarith [norm_nonneg g]

theorem segmentParallelTransport_congr {A A' : GaugePotential r s} {x y : RealFourSpace} (h : EqOn A A' (segment ℝ x y)) : segmentParallelTransport A x y = segmentParallelTransport A' x y := by
  have : IsSegmentParallelTransport A x y = IsSegmentParallelTransport A' x y := by
    funext T
    unfold IsSegmentParallelTransport
    congr 1
    refine propext (forall₂_congr fun σ hσ => ?_)
    rw [h (x := x + σ • (y - x)) (by rw [segment_eq_image']; exact ⟨σ, hσ, rfl⟩)]
  unfold segmentParallelTransport
  rw [this]

theorem coordinatePotential_flat (A : GaugePotential r s) : coordinatePotential Frame.flat A = A := by
  funext x
  ext1 i
  simp [coordinatePotential, pullbackPotential, pullbackTensorMap, Frame.coframe, Frame.flat]

theorem contDiffOn_coordinatePotential [Fact FieldStrengthPullbackNaturality] {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (coordinatePotential e A) U := by
  refine ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat e U U id e.coframe A
    ⟨he.isOpen, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩ he contDiffOn_id
    (mapsTo_id U) (fun x hx => ?_) hA).1
  ext1 v
  simp [Frame.flat, Frame.coframe, (he.isInvertible x hx).self_apply_inverse]

theorem tendsto_inverse_of_isInvertible {ι : Type} {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (h₀ : L₀.IsInvertible)
    (h : Tendsto L l (𝓝 L₀)) : Tendsto (fun n => (L n).inverse) l (𝓝 L₀.inverse) ∧
      ∀ᶠ n in l, (L n).IsInvertible := by
  refine ⟨((h₀.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto).comp h, ?_⟩
  obtain ⟨E, rfl⟩ := h₀
  filter_upwards [h E.nhds] with n hn
  obtain ⟨E', hE'⟩ := hn
  exact ⟨E', hE'⟩

theorem tendsto_clm_apply {ι : Type} {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} {x : ι → RealFourSpace} {x₀ : RealFourSpace}
    (h : Tendsto L l (𝓝 L₀)) (hx : Tendsto x l (𝓝 x₀)) : Tendsto (fun n => L n (x n)) l (𝓝 (L₀ x₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := RealFourSpace) (F := RealFourSpace)).continuous.tendsto (L₀, x₀)).comp
    (h.prodMk_nhds hx)

theorem tendsto_clm_comp {ι : Type} {l : Filter ι} {L L' : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ L₀' : RealFourSpace →L[ℝ] RealFourSpace}
    (h : Tendsto L l (𝓝 L₀)) (h' : Tendsto L' l (𝓝 L₀')) :
    Tendsto (fun n => L n ∘L L' n) l (𝓝 (L₀ ∘L L₀')) := h.mul h'

theorem continuous_leftRightMulCLM_one : Continuous fun p : ℍ => leftRightMulCLM p 1 := by
  refine continuous_clm_apply.2 fun v => ?_
  refine (PiLp.continuous_toLp 2 _).comp (f := fun p m => leftRightMulCLM p 1 v m) (continuous_pi fun m => ?_)
  simp only [leftRightMulCLM, piLpCLM_apply, sum_apply, smul_apply, piLpProj_apply, leftRightMulMatrix]
  refine continuous_finsetSum _ fun n _ => Continuous.mul ?_ continuous_const
  have hc : Continuous fun p : ℍ => quaternionCoords p m := by
    fin_cases m
    exacts [Quaternion.continuous_re, Quaternion.continuous_imI, Quaternion.continuous_imJ,
      Quaternion.continuous_imK]
  have h2 : Continuous fun a : ℍ => a * quaternionBasis n * star 1 := (continuous_id.mul continuous_const).mul continuous_const
  exact hc.comp h2

theorem leftRightMulCLM_comp_star_eq_id [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    leftRightMulCLM p q ∘L leftRightMulCLM (star p) (star q) = ContinuousLinearMap.id ℝ RealFourSpace ∧
    leftRightMulCLM (star p) (star q) ∘L leftRightMulCLM p q = ContinuousLinearMap.id ℝ RealFourSpace := by
  have h := (Fact.out : LeftRightMulIsDoubleCover)
  have e1 : ∀ p : ℍ, ‖p‖ = 1 → p * star p = 1 ∧ star p * p = 1 := fun p hp => by
    have : Quaternion.normSq p = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hp, mul_one]
    rw [Quaternion.self_mul_star, Quaternion.star_mul_self, this]; simp
  constructor
  · have := h.1 p q (star p) (star q)
    rw [(e1 p hp).1, (e1 q hq).1, h.2.1] at this
    exact this.symm
  · have := h.1 (star p) (star q) p q
    rw [(e1 p hp).2, (e1 q hq).2, h.2.1] at this
    exact this.symm

theorem isInvertible_leftRightMulCLM [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : (leftRightMulCLM p q).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse (leftRightMulCLM_comp_star_eq_id hp hq).1 (leftRightMulCLM_comp_star_eq_id hp hq).2

theorem norm_gaugeGroup_one_zero_apply (h : GaugeGroup 1 0) : ‖h.1.1 0‖ = 1 := by
  have h1 : star (h.1.1 0) * h.1.1 0 = 1 := congrFun (congrArg Prod.fst h.2.1) 0
  have h2 := CStarRing.norm_star_mul_self (x := h.1.1 0)
  rw [h1, norm_one] at h2
  nlinarith [norm_nonneg (h.1.1 0)]

theorem isInvertible_smul {L : RealFourSpace →L[ℝ] RealFourSpace} (h : L.IsInvertible) {c : ℝ} (hc : c ≠ 0) : (c • L).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • L.inverse) ?_ ?_
  · ext1 v; simp [h.self_apply_inverse, smul_smul, hc]
  · ext1 v; simp [h.inverse_apply_self, smul_smul, hc]

end RescaledLocalModelConvergence
end MonopoleEquations
