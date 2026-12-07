import MonopoleEquations.BubblingCompactness.BlowUpScalingStatements
open scoped Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace DeterminantProductSign

theorem det_comp (f g : RealFourSpace →L[ℝ] RealFourSpace) : (f ∘L g).det = f.det * g.det := by
  show LinearMap.det ((f : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (g : RealFourSpace →ₗ[ℝ] RealFourSpace)) = _
  exact LinearMap.det_comp _ _

theorem det_ne_zero_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (h : L.IsInvertible) : L.det ≠ 0 := by
  obtain ⟨M, hM⟩ := h
  rw [← hM]
  exact (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero

theorem det_inverse_comp_pos {L L' : RealFourSpace →L[ℝ] RealFourSpace} (h : L.IsInvertible) (hp : 0 < L.det * L'.det) :
    0 < (L.inverse ∘L L').det := by
  have h1 : L ∘L (L.inverse ∘L L') = L' := by
    obtain ⟨M, rfl⟩ := h
    ext v
    simp
  have h2 := congrArg ContinuousLinearMap.det h1
  rw [det_comp] at h2
  have h3 : 0 < L.det ^ 2 * (L.inverse ∘L L').det := by
    have : L.det ^ 2 * (L.inverse ∘L L').det = L.det * (L.det * (L.inverse ∘L L').det) := by ring
    rw [this, h2]
    exact hp
  exact pos_of_mul_pos_right h3 (sq_nonneg _)

theorem det_ne_zero_of_norm_map_eq {O : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, ‖O v‖ = ‖v‖) : O.det ≠ 0 := by
  have hinj : Function.Injective O := by
    intro v w hvw
    have : ‖O (v - w)‖ = 0 := by rw [map_sub, hvw, sub_self, norm_zero]
    rw [h, norm_eq_zero, sub_eq_zero] at this
    exact this
  have hu : IsUnit (O : RealFourSpace →ₗ[ℝ] RealFourSpace) :=
    (LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr hinj)
  exact ((LinearMap.isUnit_iff_isUnit_det _).mp hu).ne_zero

theorem det_mul_det_pos_of_isLocalIsometry {e₁ e₂ e₁' e₂' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    (h₁ : e₁.IsLocalIsometry U e₁' U' ψ O) (h₂ : e₂.IsLocalIsometry U e₂' U' ψ O) {x : RealFourSpace} (hx : x ∈ U)
    (hp : 0 < (e₁' (ψ x)).det * (e₂' (ψ x)).det) : 0 < (e₁ x).det * (e₂ x).det := by
  have E1 := congrArg ContinuousLinearMap.det (h₁.fderiv_comp_frame_eq x hx)
  have E2 := congrArg ContinuousLinearMap.det (h₂.fderiv_comp_frame_eq x hx)
  rw [det_comp, det_comp] at E1 E2
  have ho := det_ne_zero_of_norm_map_eq (h₁.norm_frameChange_apply x hx)
  have key : (fderiv ℝ ψ x).det ^ 2 * ((e₁ x).det * (e₂ x).det) =
      (O x).det ^ 2 * ((e₁' (ψ x)).det * (e₂' (ψ x)).det) := by
    linear_combination ((fderiv ℝ ψ x).det * (e₂ x).det) * E1 + ((e₁' (ψ x)).det * (O x).det) * E2
  have hpos : 0 < (fderiv ℝ ψ x).det ^ 2 * ((e₁ x).det * (e₂ x).det) := by
    rw [key]
    exact mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ho))) hp
  exact pos_of_mul_pos_right hpos (sq_nonneg _)

theorem eventually_det_mul_det_pos_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] {ι : Type} {l : Filter ι} {U K : Set RealFourSpace} {e : ι → Frame} {e' : Frame}
    (hs : TendstoSmoothLocally l U e e') (he' : e'.IsSmoothOn U) (hKU : K ⊆ U) (hK : IsCompact K) :
    ∀ᶠ n in l, ∀ x ∈ K, 0 < (e n x).det * (e' x).det := by
  have hu : TendstoUniformlyOn e e' l K :=
    ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) U e e').1 l hs).2.2.2.1 K hKU hK).1
  let S : Set ((RealFourSpace →L[ℝ] RealFourSpace) × (RealFourSpace →L[ℝ] RealFourSpace)) := {q | 0 < q.1.det * q.2.det}
  have hS : IsOpen S := isOpen_lt continuous_const
    ((ContinuousLinearMap.continuous_det.comp continuous_fst).mul
      (ContinuousLinearMap.continuous_det.comp continuous_snd))
  have hc : ContinuousOn e' K := he'.contDiffOn.continuousOn.mono hKU
  have hC : IsCompact ((fun x => (e' x, e' x)) '' K) := hK.image_of_continuousOn (hc.prodMk hc)
  have hCS : (fun x => (e' x, e' x)) '' K ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    show 0 < (e' x).det * (e' x).det
    exact mul_self_pos.mpr (det_ne_zero_of_isInvertible (he'.isInvertible x (hKU hx)))
  obtain ⟨δ, hδ, hth⟩ := hC.exists_thickening_subset_open hS hCS
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn x hx
  have hm : (e n x, e' x) ∈ thickening δ ((fun x => (e' x, e' x)) '' K) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(e' x, e' x), ⟨x, hx, rfl⟩, ?_⟩
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_comm]
      exact hn x hx
    · simpa using hδ
  exact hth hm

end DeterminantProductSign

open DeterminantProductSign in
theorem topologicalChargeEventuallyConst [Fact TopologicalChargeIndepMetric] [Fact TendstoSmoothLocallyProperties] : TopologicalChargeEventuallyConst := by
  intro X _ _ _ _ _ _ _ r s V _ _ _ P 𝒜 B ι l M M' c hP hconv
  have key : ∀ᶠ n in (l : Filter ι), ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      0 < ((M n).frame a x).det * (M'.frame a x).det := by
    have hloc : ∀ p : X, ∃ ρ > 0, closedBall (𝒜.chart (𝒜.chartIndex p) p) ρ ⊆ 𝒜.chartTarget (𝒜.chartIndex p) := by
      intro p
      have hmem : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTarget (𝒜.chartIndex p) :=
        (𝒜.chart (𝒜.chartIndex p)).map_source (𝒜.exists_mem_chart_source p).choose_spec
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (𝒜.chart (𝒜.chartIndex p)).open_target _ hmem
      exact ⟨ε / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hb⟩
    choose ρ hρ hρU using hloc
    obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
      (fun p => (𝒜.chart (𝒜.chartIndex p)).source ∩ 𝒜.chart (𝒜.chartIndex p) ⁻¹' ball (𝒜.chart (𝒜.chartIndex p) p) (ρ p))
      (fun p => inter_mem ((𝒜.chart (𝒜.chartIndex p)).open_source.mem_nhds (𝒜.exists_mem_chart_source p).choose_spec)
        (((𝒜.chart (𝒜.chartIndex p)).continuousAt (𝒜.exists_mem_chart_source p).choose_spec).preimage_mem_nhds
          (ball_mem_nhds _ (hρ p))))
    have hev : ∀ p ∈ t, ∀ᶠ n in (l : Filter ι), ∀ x ∈ closedBall (𝒜.chart (𝒜.chartIndex p) p) (ρ p),
        0 < ((M n).frame (𝒜.chartIndex p) x).det * (M'.frame (𝒜.chartIndex p) x).det :=
      fun p _ => eventually_det_mul_det_pos_of_tendstoSmoothLocally (hconv _) (M'.frame_isSmoothOn _) (hρU p) (isCompact_closedBall _ _)
    filter_upwards [(eventually_all_finset t).2 hev] with n hn a x hx
    have hpX : (𝒜.chart a).symm x ∈ ⋃ p ∈ t,
        (𝒜.chart (𝒜.chartIndex p)).source ∩ 𝒜.chart (𝒜.chartIndex p) ⁻¹' ball (𝒜.chart (𝒜.chartIndex p) p) (ρ p) := by
      rw [ht]; trivial
    obtain ⟨p, hpt, hpin⟩ := mem_iUnion₂.mp hpX
    have hov : x ∈ 𝒜.overlap a (𝒜.chartIndex p) := ⟨hx, hpin.1⟩
    exact det_mul_det_pos_of_isLocalIsometry ((M n).isTransition a (𝒜.chartIndex p)).isLocalIsometry (M'.isTransition a (𝒜.chartIndex p)).isLocalIsometry hov
      (hn p hpt _ (ball_subset_closedBall hpin.2))
  filter_upwards [key] with n hn A A' hA hA' f
  exact ((Fact.out (p := TopologicalChargeIndepMetric) (X := X) (r := r) (s := s) (V := V) (P := P) (𝒜 := 𝒜) (B := B) hP).1 (M n) M' A hA |>.2
    (fun a x hx => det_inverse_comp_pos (((M n).frame_isSmoothOn a).isInvertible x hx) (hn a x hx)) A' hA' f).symm

instance instFactCharacteristicLevelConstant [Fact TopologicalChargeIndepMetric] [Fact TendstoSmoothLocallyProperties] :
    Fact TopologicalChargeEventuallyConst := ⟨topologicalChargeEventuallyConst⟩

end MonopoleEquations
