import MonopoleEquations.CuspNeckDensities.ParametrizedBaseCharts
open scoped ContDiff Topology
open Filter Set FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses
noncomputable section
namespace MonopoleEquations.HolomorphicCarrying

section
variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

theorem continuousAt_of_isSmoothNear {f : A → B} {x : A} (h : IsSmoothNear f x) : ContinuousAt f x := h.self_of_nhds.continuousAt

theorem eventually_differentiableAt_of_isSmoothNear {f : A → B} {x : A} (h : IsSmoothNear f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  h.mono fun _ hy => hy.differentiableAt (by simp)

theorem eventually_comp_of_isSmoothNear {f : A → B} {x : A} (h : IsSmoothNear f x) {p : B → Prop} (hp : ∀ᶠ u in 𝓝 (f x), p u) :
    ∀ᶠ y in 𝓝 x, p (f y) :=
  (continuousAt_of_isSmoothNear h).tendsto.eventually hp

theorem isSmoothNear_comp {g : B → C} {f : A → B} {x : A} (hg : IsSmoothNear g (f x)) (hf : IsSmoothNear f x) : IsSmoothNear (g ∘ f) x := by
  filter_upwards [hf, eventually_comp_of_isSmoothNear hf hg] with y h1 h2
  exact h2.comp y h1

theorem isSmoothNear_congr {f g : A → B} {x : A} (hf : IsSmoothNear f x) (h : f =ᶠ[𝓝 x] g) : IsSmoothNear g x := by
  filter_upwards [hf, h.eventuallyEq_nhds] with y h1 h2
  exact h1.congr_of_eventuallyEq h2.symm
end

theorem isSmoothNear_of_analyticAt {h : ℂ → ℂ} {w : ℂ} (hh : AnalyticAt ℂ h w) : IsSmoothNear h w := by
  filter_upwards [hh.eventually_analyticAt] with u hu
  exact (hu.contDiffAt (n := ∞)).restrict_scalars ℝ

theorem eventually_deriv_ne_zero_of_analyticAt {G : ℂ → ℂ} {w : ℂ} (hG : AnalyticAt ℂ G w) (hd : deriv G w ≠ 0) :
    ∀ᶠ u in 𝓝 w, deriv G u ≠ 0 :=
  hG.deriv.continuousAt.eventually_ne hd

theorem logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  simp only [logNorm, norm_mul]
  exact Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)

theorem logNorm_inv (a : ℂ) : logNorm a⁻¹ = -logNorm a := by
  simp only [logNorm, norm_inv, Real.log_inv]

theorem carriesHolomorphicallyAt_trans {D D' D'' : HolomorphicFibreData} {φ φ' : ℂ → ℂ} {z : ℂ} (hZ : IsSmoothNear D.coord z) (hZ' : IsSmoothNear D'.coord (φ z))
    (h1 : CarriesHolomorphicallyAt D D' φ z) (h2 : CarriesHolomorphicallyAt D' D'' φ' (φ z)) : CarriesHolomorphicallyAt D D'' (φ' ∘ φ) z := by
  obtain ⟨G, h, hGa, hGd, hha, hφ, e1⟩ := h1
  obtain ⟨G', h', hGa0, hGd0, hha0, hφ', e2⟩ := h2
  have hw : D'.coord (φ z) = G (D.coord z) := e1.self_of_nhds.1
  have hGa' : AnalyticAt ℂ G' (G (D.coord z)) := by rw [← hw]; exact hGa0
  have hGd' : deriv G' (G (D.coord z)) ≠ 0 := by rw [← hw]; exact hGd0
  have hha' : AnalyticAt ℂ h' (G (D.coord z)) := by rw [← hw]; exact hha0
  have sG : IsSmoothNear (G ∘ D.coord) z := isSmoothNear_comp (isSmoothNear_of_analyticAt hGa) hZ
  refine ⟨G' ∘ G, fun u => h u + h' (G u), hGa'.comp hGa, ?_, hha.add (hha'.comp hGa), isSmoothNear_comp hφ' hφ, ?_⟩
  · rw [deriv_comp _ hGa'.differentiableAt hGa.differentiableAt]; exact mul_ne_zero hGd' hGd
  filter_upwards [e1, e1.eventually_nhds, eventually_comp_of_isSmoothNear hφ e2, eventually_differentiableAt_of_isSmoothNear hφ, eventually_comp_of_isSmoothNear hφ (eventually_differentiableAt_of_isSmoothNear hφ'),
    eventually_comp_of_isSmoothNear hφ (eventually_differentiableAt_of_isSmoothNear (isSmoothNear_comp (isSmoothNear_of_analyticAt hha0) hZ')), eventually_differentiableAt_of_isSmoothNear (isSmoothNear_comp (isSmoothNear_of_analyticAt hha) hZ),
    eventually_differentiableAt_of_isSmoothNear (isSmoothNear_comp (isSmoothNear_of_analyticAt hha') sG), eventually_comp_of_isSmoothNear hZ (eventually_deriv_ne_zero_of_analyticAt hGa hGd), eventually_comp_of_isSmoothNear hZ hGa.eventually_analyticAt,
    eventually_comp_of_isSmoothNear hφ (eventually_comp_of_isSmoothNear hZ' hGa0.eventually_analyticAt), eventually_comp_of_isSmoothNear hφ (eventually_comp_of_isSmoothNear hZ' (eventually_deriv_ne_zero_of_analyticAt hGa0 hGd0))]
    with y a1 a1n a2 dφ dφ' dh' dh dh'G dG aG aG' dG'
  obtain ⟨z1, u1, al1⟩ := a1
  obtain ⟨z2, u2, al2⟩ := a2
  rw [z1] at z2 u2 aG' dG'
  refine ⟨?_, ?_, ?_⟩
  · exact z2
  · rw [deriv_comp _ aG'.differentiableAt aG.differentiableAt, logNorm_mul dG' dG]
    simp only [Function.comp_apply]; linarith
  · have hc : fderiv ℝ (φ' ∘ φ) y = (fderiv ℝ φ' (φ y)).comp (fderiv ℝ φ y) := fderiv_comp y dφ' dφ
    have hd : (fderiv ℝ (h' ∘ D'.coord) (φ y)).comp (fderiv ℝ φ y) =
        fderiv ℝ ((fun u => h' (G u)) ∘ D.coord) y := by
      rw [← fderiv_comp y dh' dφ]
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [a1n] with y' hy'
      simp only [Function.comp_apply, hy'.1]
    have he : fderiv ℝ ((fun u => h u + h' (G u)) ∘ D.coord) y =
        fderiv ℝ (h ∘ D.coord) y + fderiv ℝ ((fun u => h' (G u)) ∘ D.coord) y := fderiv_add dh dh'G
    show (D''.phaseDifferential (φ' (φ y))).comp (fderiv ℝ (φ' ∘ φ) y) = _
    rw [hc, he, ← hd, ← ContinuousLinearMap.comp_assoc, al2, ContinuousLinearMap.add_comp, al1, add_assoc]

theorem carriesHolomorphicallyAt_congr {D D' E E' : HolomorphicFibreData} {φ φ' : ℂ → ℂ} {z : ℂ} (h1 : CarriesHolomorphicallyAt D D' φ z) (hφφ : φ' =ᶠ[𝓝 z] φ)
    (hE : ∀ᶠ y in 𝓝 z, E.coord y = D.coord y ∧ E.logDensity y = D.logDensity y ∧ E.phaseDifferential y = D.phaseDifferential y)
    (hE' : ∀ᶠ y in 𝓝 (φ z), E'.coord y = D'.coord y ∧ E'.logDensity y = D'.logDensity y ∧ E'.phaseDifferential y = D'.phaseDifferential y) : CarriesHolomorphicallyAt E E' φ' z := by
  obtain ⟨G, h, hGa, hGd, hha, hφ, e1⟩ := h1
  have hz : E.coord z = D.coord z := hE.self_of_nhds.1
  refine ⟨G, h, by rw [hz]; exact hGa, by rw [hz]; exact hGd, by rw [hz]; exact hha,
    isSmoothNear_congr hφ hφφ.symm, ?_⟩
  filter_upwards [e1, hφφ, hE, hE.eventually_nhds, hφφ.eventuallyEq_nhds, eventually_comp_of_isSmoothNear hφ hE'] with y a1 a2 a3 a4 a5 a6
  have hf : fderiv ℝ (h ∘ E.coord) y = fderiv ℝ (h ∘ D.coord) y := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [a4] with y' h'
    simp only [Function.comp_apply, h'.1]
  rw [a2, a6.1, a6.2.1, a6.2.2, a3.1, a3.2.1, a3.2.2, a5.fderiv_eq, hf]
  exact a1

theorem carriesHolomorphicallyAt_pullback_right_iff {D D' : HolomorphicFibreData} {φ N : ℂ → ℂ} {z : ℂ} (hφ : IsSmoothNear φ z) (hN : IsSmoothNear N (φ z)) :
    CarriesHolomorphicallyAt D (pullback N D') φ z ↔ CarriesHolomorphicallyAt D D' (N ∘ φ) z := by
  have key : ∀ᶠ y in 𝓝 z, fderiv ℝ (N ∘ φ) y = (fderiv ℝ N (φ y)).comp (fderiv ℝ φ y) := by
    filter_upwards [eventually_differentiableAt_of_isSmoothNear hφ, eventually_comp_of_isSmoothNear hφ (eventually_differentiableAt_of_isSmoothNear hN)] with y a b
    exact fderiv_comp y b a
  constructor
  · rintro ⟨G, h, hGa, hGd, hha, -, e⟩
    refine ⟨G, h, hGa, hGd, hha, isSmoothNear_comp hN hφ, ?_⟩
    filter_upwards [e, key] with y a k
    refine ⟨a.1, a.2.1, ?_⟩
    rw [k, ← ContinuousLinearMap.comp_assoc]
    exact a.2.2
  · rintro ⟨G, h, hGa, hGd, hha, -, e⟩
    refine ⟨G, h, hGa, hGd, hha, hφ, ?_⟩
    filter_upwards [e, key] with y a k
    refine ⟨a.1, a.2.1, ?_⟩
    have := a.2.2
    rw [k, ← ContinuousLinearMap.comp_assoc] at this
    exact this

theorem carriesHolomorphicallyAt_pullback_left {D D' : HolomorphicFibreData} {φ N : ℂ → ℂ} {z : ℂ} (hN : IsSmoothNear N z) (hZ : IsSmoothNear D.coord (N z))
    (h1 : CarriesHolomorphicallyAt D D' φ (N z)) : CarriesHolomorphicallyAt (pullback N D) D' (φ ∘ N) z := by
  obtain ⟨G, h, hGa, hGd, hha, hφ, e⟩ := h1
  refine ⟨G, h, hGa, hGd, hha, isSmoothNear_comp hφ hN, ?_⟩
  filter_upwards [eventually_comp_of_isSmoothNear hN e, eventually_differentiableAt_of_isSmoothNear hN, eventually_comp_of_isSmoothNear hN (eventually_differentiableAt_of_isSmoothNear hφ),
    eventually_comp_of_isSmoothNear hN (eventually_differentiableAt_of_isSmoothNear (isSmoothNear_comp (isSmoothNear_of_analyticAt hha) hZ))] with y a dN dφ dh
  refine ⟨a.1, a.2.1, ?_⟩
  show (D'.phaseDifferential (φ (N y))).comp (fderiv ℝ (φ ∘ N) y) =
    (D.phaseDifferential (N y)).comp (fderiv ℝ N y) + fderiv ℝ ((h ∘ D.coord) ∘ N) y
  rw [fderiv_comp y dφ dN, fderiv_comp y dh dN, ← ContinuousLinearMap.comp_assoc, a.2.2,
    ContinuousLinearMap.add_comp]

end MonopoleEquations.HolomorphicCarrying
