import MonopoleEquations.CuspNeckDensities.HolomorphicCarryingBasic
open scoped ContDiff Topology
open Filter Set FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses
noncomputable section
namespace MonopoleEquations.HolomorphicCarrying

theorem exists_local_inverse_of_deriv_ne_zero {G : ℂ → ℂ} {w : ℂ} (hG : AnalyticAt ℂ G w) (hd : deriv G w ≠ 0) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K (G w) ∧ K (G w) = w ∧ (∀ᶠ x in 𝓝 w, K (G x) = x) ∧
      ∀ᶠ u in 𝓝 (G w), G (K u) = u := by
  have hc : ContDiffAt ℂ ω G w := hG.contDiffAt
  let f' : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd)
  have hf' : HasFDerivAt G (f' : ℂ →L[ℂ] ℂ) w := by
    have := hG.differentiableAt.hasDerivAt.hasFDerivAt
    have heq : (f' : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.toSpanSingleton ℂ (deriv G w) := by
      apply ContinuousLinearMap.ext_ring
      simp [f', ContinuousLinearEquiv.unitsEquivAut_apply]
    rw [heq]; exact this
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hc.localInverse hf' hn, (hc.to_localInverse hf' hn).analyticAt,
    hc.localInverse_apply_image hf' hn, ?_, ?_⟩
  · exact (hc.hasStrictFDerivAt' hf' hn).eventually_left_inverse
  · exact (hc.hasStrictFDerivAt' hf' hn).eventually_right_inverse

theorem eventually_deriv_inverse_mul_deriv_eq_one {G K : ℂ → ℂ} {w : ℂ} (hG : AnalyticAt ℂ G w) (hKa : AnalyticAt ℂ K (G w))
    (hKl : ∀ᶠ x in 𝓝 w, K (G x) = x) : ∀ᶠ x in 𝓝 w, deriv K (G x) * deriv G x = 1 := by
  filter_upwards [hG.continuousAt.tendsto.eventually hKa.eventually_analyticAt, hG.eventually_analyticAt,
    hKl.eventually_nhds] with x a b c
  rw [← deriv_comp x a.differentiableAt b.differentiableAt]
  have : (K ∘ G) =ᶠ[𝓝 x] id := c
  rw [this.deriv_eq, deriv_id]

theorem carriesHolomorphicallyAt_symm {D D' : HolomorphicFibreData} {φ φ' : ℂ → ℂ} {z : ℂ} (hZ : IsSmoothNear D.coord z) (_hZ' : IsSmoothNear D'.coord (φ z))
    (hφ' : IsSmoothNear φ' (φ z)) (hinv : φ' (φ z) = z) (hr : ∀ᶠ y in 𝓝 (φ z), φ (φ' y) = y)
    (h1 : CarriesHolomorphicallyAt D D' φ z) : CarriesHolomorphicallyAt D' D φ' (φ z) := by
  obtain ⟨G, h, hGa, hGd, hha, hφ, e⟩ := h1
  have hw : D'.coord (φ z) = G (D.coord z) := e.self_of_nhds.1
  obtain ⟨K, hKa, hK0, hKl, -⟩ := exists_local_inverse_of_deriv_ne_zero hGa hGd
  have pb : ∀ {p : ℂ → Prop}, (∀ᶠ y in 𝓝 z, p y) → ∀ᶠ y' in 𝓝 (φ z), p (φ' y') :=
    fun {p} hp => eventually_comp_of_isSmoothNear hφ' (by rw [hinv]; exact hp)
  have hdK := eventually_deriv_inverse_mul_deriv_eq_one hGa hKa hKl
  have hKd : deriv K (G (D.coord z)) ≠ 0 := left_ne_zero_of_mul_eq_one hdK.self_of_nhds
  have hhK : AnalyticAt ℂ (fun u => -h (K u)) (G (D.coord z)) := by
    have : AnalyticAt ℂ h (K (G (D.coord z))) := by rw [hK0]; exact hha
    exact (this.comp hKa).neg
  have Zev : ∀ᶠ y' in 𝓝 (φ z), D.coord (φ' y') = K (D'.coord y') := by
    filter_upwards [hr, pb e, pb (eventually_comp_of_isSmoothNear hZ hKl)] with y' a b c
    have := b.1
    rw [a] at this
    rw [this, c]
  refine ⟨K, fun u => -h (K u), by rw [hw]; exact hKa, by rw [hw]; exact hKd, by rw [hw]; exact hhK,
    hφ', ?_⟩
  filter_upwards [hr, hr.eventually_nhds, pb e, Zev, Zev.eventually_nhds, pb (eventually_comp_of_isSmoothNear hZ hdK), eventually_differentiableAt_of_isSmoothNear hφ',
    pb (eventually_differentiableAt_of_isSmoothNear hφ), pb (eventually_differentiableAt_of_isSmoothNear (isSmoothNear_comp (isSmoothNear_of_analyticAt hha) hZ))] with y' r rn a z1 zn dk dφ' dφ dh
  obtain ⟨az, au, aα⟩ := a
  rw [r] at az au aα
  refine ⟨z1, ?_, ?_⟩
  · rw [← az] at dk
    have : deriv K (D'.coord y') = (deriv G (D.coord (φ' y')))⁻¹ := eq_inv_of_mul_eq_one_left dk
    rw [this, logNorm_inv]
    linarith
  · have hid : (fderiv ℝ φ (φ' y')).comp (fderiv ℝ φ' y') = ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp y' dφ dφ']
      have : (φ ∘ φ') =ᶠ[𝓝 y'] id := rn
      rw [this.fderiv_eq, fderiv_id]
    have hF : (fderiv ℝ (h ∘ D.coord) (φ' y')).comp (fderiv ℝ φ' y') = fderiv ℝ ((h ∘ K) ∘ D'.coord) y' := by
      rw [← fderiv_comp y' dh dφ']
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [zn] with u hu
      simp only [Function.comp_apply, hu]
    have hx := congrArg (fun L : ℂ →L[ℝ] ℂ => L.comp (fderiv ℝ φ' y')) aα
    simp only [ContinuousLinearMap.comp_assoc, hid, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.add_comp, hF] at hx
    have hn : fderiv ℝ ((fun u => -h (K u)) ∘ D'.coord) y' = -fderiv ℝ ((h ∘ K) ∘ D'.coord) y' :=
      fderiv_neg (f := (h ∘ K) ∘ D'.coord)
    rw [hn, hx]
    abel

end MonopoleEquations.HolomorphicCarrying
