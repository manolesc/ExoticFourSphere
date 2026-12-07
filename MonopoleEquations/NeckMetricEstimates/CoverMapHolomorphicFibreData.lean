import MonopoleEquations.NeckMetricEstimates.BubblingHypotheses
open scoped ContDiff Topology
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace CoverMap

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem eventually_isSmoothNear {f : A → B} {z : A} (h : IsSmoothNear f z) : ∀ᶠ y in 𝓝 z, IsSmoothNear f y := h.eventually_nhds

theorem contDiffAt_of_isSmoothNear {f : A → B} {z : A} (h : IsSmoothNear f z) : ContDiffAt ℝ ∞ f z := h.self_of_nhds

theorem isSmoothNear_of_eventuallyEq {f g : A → B} {z : A} (h : IsSmoothNear f z) (e : f =ᶠ[𝓝 z] g) : IsSmoothNear g z := by
  filter_upwards [h, e.eventuallyEq_nhds] with y hy hy' using hy.congr_of_eventuallyEq hy'.symm

theorem differentiableAt_of_isSmoothNear {f : A → B} {z : A} (h : IsSmoothNear f z) : DifferentiableAt ℝ f z :=
  (contDiffAt_of_isSmoothNear h).differentiableAt (by simp)

theorem eventually_isInvertible_fderiv_of_isSmoothNear {f : ℂ → ℂ} {z : ℂ} (h : IsSmoothNear f z) (hi : (fderiv ℝ f z).IsInvertible) :
    ∀ᶠ y in 𝓝 z, (fderiv ℝ f y).IsInvertible := by
  have hc : ContinuousAt (fderiv ℝ f) z := ((contDiffAt_of_isSmoothNear h).fderiv_right (m := 0) (by simp)).continuousAt
  obtain ⟨e, he⟩ := hi
  have ho := (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := ℂ) (F := ℂ)).mem_nhds ⟨e, he⟩
  exact hc.preimage_mem_nhds ho

theorem eventually_analyticAt_comp_of_continuousAt {G Z : ℂ → ℂ} {z : ℂ} (hZ : ContinuousAt Z z) (hG : AnalyticAt ℂ G (Z z)) :
    ∀ᶠ y in 𝓝 z, AnalyticAt ℂ G (Z y) := hZ.tendsto.eventually hG.eventually_analyticAt

theorem eventually_deriv_comp_ne_zero_of_continuousAt {G Z : ℂ → ℂ} {z : ℂ} (hZ : ContinuousAt Z z) (hG : AnalyticAt ℂ G (Z z))
    (h0 : deriv G (Z z) ≠ 0) : ∀ᶠ y in 𝓝 z, deriv G (Z y) ≠ 0 :=
  hZ.tendsto.eventually (hG.deriv.continuousAt.eventually_ne h0)

theorem eventually_isRegularFibreDataAt {D : HolomorphicFibreData} {z : ℂ} (h : IsRegularFibreDataAt D z) : ∀ᶠ y in 𝓝 z, IsRegularFibreDataAt D y := by
  obtain ⟨hZ, hU, hi, ph, hph, hα⟩ := h
  filter_upwards [eventually_isSmoothNear hZ, eventually_isSmoothNear hU, eventually_isInvertible_fderiv_of_isSmoothNear hZ hi, eventually_isSmoothNear hph, hα.eventually_nhds] with y h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, ph, h4, h5⟩

theorem eventually_carriesHolomorphicallyAt {D D' : HolomorphicFibreData} {φ : ℂ → ℂ} {z : ℂ} (hD : IsRegularFibreDataAt D z) (h : CarriesHolomorphicallyAt D D' φ z) :
    ∀ᶠ y in 𝓝 z, CarriesHolomorphicallyAt D D' φ y := by
  obtain ⟨G, hh, hG, hG0, hh', hφ, hrel⟩ := h
  have hc : ContinuousAt D.coord z := (contDiffAt_of_isSmoothNear hD.1).continuousAt
  filter_upwards [eventually_analyticAt_comp_of_continuousAt hc hG, eventually_deriv_comp_ne_zero_of_continuousAt hc hG hG0, eventually_analyticAt_comp_of_continuousAt hc hh', eventually_isSmoothNear hφ, hrel.eventually_nhds]
    with y h1 h2 h3 h4 h5
  exact ⟨G, hh, h1, h2, h3, h4, h5⟩

def realLinearMul (g : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ g)

theorem realLinearMul_apply (g v : ℂ) : realLinearMul g v = v * g := by simp [realLinearMul]

theorem isInvertible_realLinearMul {g : ℂ} (hg : g ≠ 0) : (realLinearMul g).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := realLinearMul g⁻¹) ?_ ?_ <;>
    ext v <;> simp [realLinearMul_apply, hg]

theorem hasFDerivAt_realLinearMul_deriv {G : ℂ → ℂ} {w : ℂ} (hG : DifferentiableAt ℂ G w) :
    HasFDerivAt G (realLinearMul (deriv G w)) w :=
  hG.hasDerivAt.hasFDerivAt.restrictScalars ℝ

theorem isInvertible_fderiv_of_carriesHolomorphicallyAt {D D' : HolomorphicFibreData} {φ : ℂ → ℂ} {z : ℂ} (hD : IsRegularFibreDataAt D z) (hD' : IsRegularFibreDataAt D' (φ z))
    (h : CarriesHolomorphicallyAt D D' φ z) : (fderiv ℝ φ z).IsInvertible := by
  obtain ⟨G, hh, hG, hG0, -, hφ, hrel⟩ := h
  obtain ⟨e, he⟩ := hD'.2.2.1
  have e1 : (D'.coord ∘ φ) =ᶠ[𝓝 z] (G ∘ D.coord) := hrel.mono fun y hy => hy.1
  have d1 : HasFDerivAt (D'.coord ∘ φ) ((e : ℂ →L[ℝ] ℂ) ∘L fderiv ℝ φ z) z := by
    rw [he]; exact (differentiableAt_of_isSmoothNear hD'.1).hasFDerivAt.comp z (differentiableAt_of_isSmoothNear hφ).hasFDerivAt
  have d2 : HasFDerivAt (G ∘ D.coord) (realLinearMul (deriv G (D.coord z)) ∘L fderiv ℝ D.coord z) z :=
    (hasFDerivAt_realLinearMul_deriv hG.differentiableAt).comp z (differentiableAt_of_isSmoothNear hD.1).hasFDerivAt
  have := d1.unique (d2.congr_of_eventuallyEq e1)
  have h2 : ((e : ℂ →L[ℝ] ℂ) ∘L fderiv ℝ φ z).IsInvertible := by
    rw [this]; exact (isInvertible_realLinearMul hG0).comp hD.2.2.1
  exact ContinuousLinearMap.isInvertible_equiv_comp.mp h2

theorem logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  simp only [logNorm, norm_mul]
  exact Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)

theorem contDiffAt_real_of_analyticAt {G : ℂ → ℂ} {w : ℂ} (hG : AnalyticAt ℂ G w) : ContDiffAt ℝ ∞ G w :=
  (hG.contDiffAt (n := ∞)).restrict_scalars ℝ

theorem differentiableAt_real_of_analyticAt {G : ℂ → ℂ} {w : ℂ} (hG : AnalyticAt ℂ G w) : DifferentiableAt ℝ G w :=
  hG.differentiableAt.restrictScalars ℝ

theorem carriesHolomorphicallyAt_comp {D D' D'' : HolomorphicFibreData} {φ φ' : ℂ → ℂ} {z : ℂ} (hD : IsRegularFibreDataAt D z) (hD' : IsRegularFibreDataAt D' (φ z))
    (h : CarriesHolomorphicallyAt D D' φ z) (h' : CarriesHolomorphicallyAt D' D'' φ' (φ z)) : CarriesHolomorphicallyAt D D'' (φ' ∘ φ) z := by
  obtain ⟨G, hh, hG, hG0, hhA, hφ, hrel⟩ := h
  obtain ⟨G', hh', hG', hG0', hhA', hφ', hrel'⟩ := h'
  have hcZ : ContinuousAt D.coord z := (contDiffAt_of_isSmoothNear hD.1).continuousAt
  have hcφ : ContinuousAt φ z := (contDiffAt_of_isSmoothNear hφ).continuousAt
  have hcZ' : ContinuousAt (D'.coord ∘ φ) z := (contDiffAt_of_isSmoothNear hD'.1).continuousAt.comp hcφ
  have hz : D'.coord (φ z) = G (D.coord z) := hrel.self_of_nhds.1
  rw [hz] at hG' hG0' hhA'
  refine ⟨G' ∘ G, fun w => hh w + hh' (G w), hG'.comp hG, ?_, hhA.add (hhA'.comp hG), ?_, ?_⟩
  · rw [deriv_comp _ hG'.differentiableAt hG.differentiableAt]
    exact mul_ne_zero hG0' hG0
  · filter_upwards [hφ, hcφ.tendsto.eventually hφ'] with y h1 h2 using h2.comp y h1
  · have hG'c : ContinuousAt (fun y => G (D.coord y)) z := hG.continuousAt.comp hcZ
    filter_upwards [hrel, hcφ.tendsto.eventually hrel', hrel.eventually_nhds,
      eventually_analyticAt_comp_of_continuousAt hcZ hG, eventually_deriv_comp_ne_zero_of_continuousAt hcZ hG hG0, eventually_analyticAt_comp_of_continuousAt hcZ hhA, hG'c.tendsto.eventually hG'.eventually_analyticAt,
      hG'c.tendsto.eventually (hG'.deriv.continuousAt.eventually_ne hG0'),
      hG'c.tendsto.eventually hhA'.eventually_analyticAt,
      hφ, hcφ.tendsto.eventually hφ', hD.1, hcφ.tendsto.eventually (eventually_isRegularFibreDataAt hD')]
      with y r1 r2 r3 a1 a2 a3 a4 a5 a6 s1 s2 s3 s4
    obtain ⟨z1, u1, α1⟩ := r1
    obtain ⟨z2, u2, α2⟩ := r2
    rw [z1] at z2 u2
    refine ⟨by simp only [Function.comp]; exact z2, ?_, ?_⟩
    · rw [deriv_comp _ a4.differentiableAt a1.differentiableAt, logNorm_mul a5 a2]
      simp only [Function.comp]
      linarith
    · have dφ := (s1.differentiableAt (by simp)).hasFDerivAt
      have dφ' := (s2.differentiableAt (by simp)).hasFDerivAt
      rw [Function.comp_apply, fderiv_comp y dφ'.differentiableAt dφ.differentiableAt, ← ContinuousLinearMap.comp_assoc, α2,
        ContinuousLinearMap.add_comp, α1]
      have dZ' : DifferentiableAt ℝ (hh' ∘ D'.coord) (φ y) := by
        have := s4.1
        have hd := differentiableAt_of_isSmoothNear this
        exact (differentiableAt_real_of_analyticAt (by rw [z1]; exact a6)).comp (φ y) hd
      have e2 : (hh' ∘ D'.coord ∘ φ) =ᶠ[𝓝 y] (fun y => hh' (G (D.coord y))) :=
        r3.mono fun y' hy' => by simp [hy'.1]
      have c1 : fderiv ℝ (hh' ∘ D'.coord) (φ y) ∘L fderiv ℝ φ y = fderiv ℝ (fun y => hh' (G (D.coord y))) y := by
        rw [← fderiv_comp y dZ' dφ.differentiableAt]
        exact e2.fderiv_eq
      rw [c1, add_assoc]
      congr 1
      have d1 : DifferentiableAt ℝ (hh ∘ D.coord) y := (differentiableAt_real_of_analyticAt a3).comp y (s3.differentiableAt (by simp))
      have d2 : DifferentiableAt ℝ (fun y => hh' (G (D.coord y))) y :=
        ((differentiableAt_real_of_analyticAt a6).comp _ (differentiableAt_real_of_analyticAt a1)).comp y (s3.differentiableAt (by simp))
      exact (fderiv_add d1 d2).symm

theorem analyticAt_localInverse_of_deriv_ne_zero {G : ℂ → ℂ} {w0 : ℂ} (hG : AnalyticAt ℂ G w0) (hG0 : deriv G w0 ≠ 0) :
    AnalyticAt ℂ (hG.hasStrictDerivAt.localInverse _ _ _ hG0) (G w0) ∧
    (∀ᶠ w in 𝓝 w0, hG.hasStrictDerivAt.localInverse _ _ _ hG0 (G w) = w) ∧
    ∀ᶠ w in 𝓝 w0, deriv (hG.hasStrictDerivAt.localInverse _ _ _ hG0) (G w) * deriv G w = 1 := by
  set Gi := hG.hasStrictDerivAt.localInverse _ _ _ hG0
  have hA : AnalyticAt ℂ Gi (G w0) := hG.analyticAt_localInverse hG0
  have hL : ∀ᶠ w in 𝓝 w0, Gi (G w) = w := hG.hasStrictDerivAt.eventually_left_inverse hG0
  refine ⟨hA, hL, ?_⟩
  filter_upwards [hG.continuousAt.tendsto.eventually hA.eventually_analyticAt, hG.eventually_analyticAt,
    hL.eventually_nhds] with w h1 h2 h3
  have h3' : (Gi ∘ G) =ᶠ[𝓝 w] id := h3
  have e : deriv (Gi ∘ G) w = 1 := by rw [h3'.deriv_eq]; simp
  rwa [deriv_comp _ h1.differentiableAt h2.differentiableAt] at e

theorem carriesHolomorphicallyAt_id_symm {D D' : HolomorphicFibreData} {z : ℂ} (hD : IsRegularFibreDataAt D z) (h : CarriesHolomorphicallyAt D D' id z) :
    IsRegularFibreDataAt D' z ∧ CarriesHolomorphicallyAt D' D id z := by
  obtain ⟨G, hh, hG, hG0, hhA, -, hrel⟩ := h
  obtain ⟨hZ, hU, hi, ph, hph, hα⟩ := hD
  have hcZ : ContinuousAt D.coord z := (contDiffAt_of_isSmoothNear hZ).continuousAt
  simp only [id_eq, fderiv_id, ContinuousLinearMap.comp_id] at hrel
  have sGZ : IsSmoothNear (fun y => G (D.coord y)) z := by
    filter_upwards [eventually_analyticAt_comp_of_continuousAt hcZ hG, hZ] with y h1 h2 using (contDiffAt_real_of_analyticAt h1).comp y h2
  have sZ' : IsSmoothNear D'.coord z := isSmoothNear_of_eventuallyEq sGZ (hrel.mono fun y hy => hy.1.symm)
  have sL : IsSmoothNear (fun y => D.logDensity y - 2 * logNorm (deriv G (D.coord y))) z := by
    filter_upwards [eventually_analyticAt_comp_of_continuousAt hcZ hG, eventually_deriv_comp_ne_zero_of_continuousAt hcZ hG hG0, hZ, hU] with y h1 h2 h3 h4
    have : ContDiffAt ℝ ∞ (fun y => deriv G (D.coord y)) y := (contDiffAt_real_of_analyticAt h1.deriv).comp y h3
    show ContDiffAt ℝ ∞ (fun y => D.logDensity y - 2 * Real.log ‖deriv G (D.coord y)‖) y
    exact h4.sub (contDiffAt_const.mul ((this.norm ℝ h2).log (norm_ne_zero_iff.2 h2)))
  have sU' : IsSmoothNear D'.logDensity z := isSmoothNear_of_eventuallyEq sL (hrel.mono fun y hy => by have := hy.2.1; linarith)
  have dZ' : HasFDerivAt D'.coord (realLinearMul (deriv G (D.coord z)) ∘L fderiv ℝ D.coord z) z :=
    ((hasFDerivAt_realLinearMul_deriv hG.differentiableAt).comp z (differentiableAt_of_isSmoothNear hZ).hasFDerivAt).congr_of_eventuallyEq
      (hrel.mono fun y hy => hy.1)
  have iZ' : (fderiv ℝ D'.coord z).IsInvertible := by rw [dZ'.fderiv]; exact (isInvertible_realLinearMul hG0).comp hi
  have cl : ∃ ph' : ℂ → ℂ, IsSmoothNear ph' z ∧ ∀ᶠ y in 𝓝 z, D'.phaseDifferential y = fderiv ℝ ph' y := by
    refine ⟨fun y => ph y + hh (D.coord y), ?_, ?_⟩
    · filter_upwards [hph, eventually_analyticAt_comp_of_continuousAt hcZ hhA, hZ] with y h1 h2 h3 using h1.add ((contDiffAt_real_of_analyticAt h2).comp y h3)
    · filter_upwards [hrel, hα, eventually_isSmoothNear hph, eventually_analyticAt_comp_of_continuousAt hcZ hhA, hZ] with y h1 h2 h3 h4 h5
      rw [h1.2.2, h2]
      exact (fderiv_add (f := ph) (g := hh ∘ D.coord) (differentiableAt_of_isSmoothNear h3)
        ((differentiableAt_real_of_analyticAt h4).comp y (h5.differentiableAt (by simp)))).symm
  obtain ⟨hA, hL, hd⟩ := analyticAt_localInverse_of_deriv_ne_zero hG hG0
  set Gi := hG.hasStrictDerivAt.localInverse _ _ _ hG0
  have hz : D'.coord z = G (D.coord z) := hrel.self_of_nhds.1
  refine ⟨⟨sZ', sU', iZ', cl⟩, Gi, fun w => -hh (Gi w), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz]; exact hA
  · rw [hz]; intro h0; have := hd.self_of_nhds; rw [h0, zero_mul] at this; exact zero_ne_one this
  · rw [hz]
    have : Gi (G (D.coord z)) = D.coord z := hL.self_of_nhds
    exact (hhA.comp_of_eq hA this).neg
  · exact Filter.Eventually.of_forall fun y => contDiffAt_id
  · filter_upwards [hrel, hcZ.tendsto.eventually hL, hcZ.tendsto.eventually hd, hrel.eventually_nhds,
      (hcZ.tendsto.eventually hL).eventually_nhds] with y h1 h2 h3 h4 h5
    refine ⟨by rw [h1.1, h2]; rfl, ?_, ?_⟩
    · rw [h1.1]
      have ha : deriv Gi (G (D.coord y)) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h3; exact zero_ne_one h3
      have hb : deriv G (D.coord y) ≠ 0 := fun h0 => by rw [h0, mul_zero] at h3; exact zero_ne_one h3
      have := logNorm_mul ha hb
      rw [h3] at this
      have l1 : logNorm (1 : ℂ) = 0 := by simp [logNorm]
      have := h1.2.1
      simp only [id_eq]
      linarith
    · simp only [id_eq, fderiv_id, ContinuousLinearMap.comp_id]
      rw [h1.2.2]
      have e : ((fun w => -hh (Gi w)) ∘ D'.coord) =ᶠ[𝓝 y] -(hh ∘ D.coord) :=
        (h4.and h5).mono fun y' hy' => by simp [hy'.1.1, hy'.2]
      rw [e.fderiv_eq, fderiv_neg]
      abel

end CoverMap

open CoverMap in
theorem fibreDataCarrySpec_holds : FibreDataCarrySpec :=
  ⟨fun _ _ h => eventually_isRegularFibreDataAt h, fun _ _ _ _ hD h => eventually_carriesHolomorphicallyAt hD h,
    fun _ _ _ _ _ _ hD hD' h h' => carriesHolomorphicallyAt_comp hD hD' h h', fun _ _ _ hD h => carriesHolomorphicallyAt_id_symm hD h,
    fun _ _ _ _ hD hD' h => isInvertible_fderiv_of_carriesHolomorphicallyAt hD hD' h⟩

instance instFactFibreDataCarrySpec : Fact FibreDataCarrySpec := ⟨fibreDataCarrySpec_holds⟩

end MonopoleEquations.BubbleGluing
