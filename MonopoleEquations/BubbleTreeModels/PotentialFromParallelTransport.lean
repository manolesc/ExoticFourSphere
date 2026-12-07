import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TreeReconstruction
variable {r s : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ]

theorem integrable_mul_of_continuousOn_of_tsupport_subset {U : Set E} (hU : IsOpen U) {f φ : E → ℝ} (hf : ContinuousOn f U)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    Integrable (fun x => φ x * f x) μ := by
  have hcont : Continuous fun x => φ x * f x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact hφ.continuousAt.mul (hf.continuousAt (hU.mem_nhds hx))
    · have : x ∉ tsupport φ := fun h => hx (hs h)
      have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 this
      have : (fun x => φ x * f x) =ᶠ[𝓝 x] fun _ => 0 := h0.mono fun y hy => by simp [hy]
      exact continuousAt_const.congr this.symm
  exact hcont.integrable_of_hasCompactSupport hc.mul_right

theorem eqOn_of_integral_mul_eq {U : Set E} (hU : IsOpen U) {f g : E → ℝ} (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (h : ∀ φ : E → ℝ, IsSmoothTestFunction φ → tsupport φ ⊆ U →
      ∫ x, φ x * f x ∂μ = ∫ x, φ x * g x ∂μ) : EqOn f g U := by
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ) (f := fun x => f x - g x)
    ((hf.sub hg).locallyIntegrableOn hU.measurableSet) (fun φ h1 h2 h3 => by
      simp only [smul_eq_mul, mul_sub]
      rw [integral_sub (integrable_mul_of_continuousOn_of_tsupport_subset μ hU hf h1.continuous h2 h3) (integrable_mul_of_continuousOn_of_tsupport_subset μ hU hg h1.continuous h2 h3),
        h φ ⟨h1, h2⟩ h3, sub_self])
  refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ hU hf hg
  rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
  exact hae.mono fun x hx hxU => sub_eq_zero.1 (hx hxU)

theorem eq_of_integral_mul_continuousLinearMap_eq {U : Set E} (hU : IsOpen U) {c : E → ℝ} {F G : E → GaugeAmbientAlgebra r s}
    (hc : ContinuousOn c U) (hF : ContinuousOn F U) (hG : ContinuousOn G U)
    (h : ∀ (φ : E → ℝ) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ), IsSmoothTestFunction φ → tsupport φ ⊆ U →
      ∫ x, φ x * (c x * ℓ (F x)) ∂μ = ∫ x, φ x * (c x * ℓ (G x)) ∂μ) :
    ∀ x ∈ U, c x ≠ 0 → F x = G x := fun x hx h0 => by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => ?_
  exact mul_left_cancel₀ h0 (eqOn_of_integral_mul_eq μ hU (hc.mul (ℓ.continuous.comp_continuousOn hF))
    (hc.mul (ℓ.continuous.comp_continuousOn hG)) (fun φ h1 h2 => h φ ℓ h1 h2) hx)

theorem eq_of_integral_mul_inner_eq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : Set E} (hU : IsOpen U) {c : E → ℝ} {F G : E → V}
    (hc : ContinuousOn c U) (hF : ContinuousOn F U) (hG : ContinuousOn G U)
    (h : ∀ (φ : E → ℝ) (v : V), IsSmoothTestFunction φ → tsupport φ ⊆ U →
      ∫ x, φ x * (c x * ⟪v, F x⟫) ∂μ = ∫ x, φ x * (c x * ⟪v, G x⟫) ∂μ) :
    ∀ x ∈ U, c x ≠ 0 → F x = G x := fun x hx h0 => by
  refine ext_inner_left ℝ fun v => ?_
  exact mul_left_cancel₀ h0 (eqOn_of_integral_mul_eq μ hU (hc.mul (continuousOn_const.inner (𝕜 := ℝ) hF))
    (hc.mul (continuousOn_const.inner (𝕜 := ℝ) hG)) (fun φ h1 h2 => h φ v h1 h2) hx)
end

theorem contDiffOn_star {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {g : E → GaugeAmbientAlgebra r s}
    (h : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (fun x => star (g x)) U :=
  (GaugeAlgebraBracketFormulas.starCLM (r := r) (s := s)).contDiff.comp_contDiffOn h

theorem star_mul_mul_cancel_left_of_mem_unitary {a : GaugeAmbientAlgebra r s} (h : a ∈ unitary (GaugeAmbientAlgebra r s)) (x : GaugeAmbientAlgebra r s) : star a * (a * x) = x := by
  rw [← mul_assoc, (Unitary.mem_iff.1 h).1, one_mul]
theorem mul_star_mul_cancel_left_of_mem_unitary {a : GaugeAmbientAlgebra r s} (h : a ∈ unitary (GaugeAmbientAlgebra r s)) (x : GaugeAmbientAlgebra r s) : a * (star a * x) = x := by
  rw [← mul_assoc, (Unitary.mem_iff.1 h).2, one_mul]

theorem potential_eq_of_segmentParallelTransport_eq [Fact SegmentTransportProperties] {U U' : Set RealFourSpace} {A A' : GaugePotential r s} (hU : IsOpen U) (hc : Convex ℝ U)
    (hA : ContDiffOn ℝ ∞ A U) (hU' : IsOpen U') (hc' : Convex ℝ U') (hA' : ContDiffOn ℝ ∞ A' U')
    {S : RealFourSpace → RealFourSpace} {L : RealFourSpace →L[ℝ] RealFourSpace} (hS : ∀ x v (t : ℝ), S (x + t • v) = S x + t • L v)
    {h : RealFourSpace → GaugeAmbientAlgebra r s} {x : RealFourSpace} (hx : x ∈ U) (hx' : S x ∈ U') (hh : DifferentiableAt ℝ h x)
    (he : ∀ᶠ y in 𝓝 x, segmentParallelTransport A x y = h y * segmentParallelTransport A' (S x) (S y) * star (h x)) (v : RealFourSpace) :
    ∑ m, v m • A x m = InfinitesimalGaugeAlgebra.adjointAction (h x) (∑ m, L v m • A' (S x) m) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ h x v * star (h x)) := by
  have p := (Fact.out : SegmentTransportProperties) r s U A hU hc hA
  have p' := (Fact.out : SegmentTransportProperties) r s U' A' hU' hc' hA'
  have d1 : HasDerivAt (fun t : ℝ => segmentParallelTransport A x (x + t • v)) _ 0 := p.2.2.1 x hx v
  have d2 : HasDerivAt (fun t : ℝ => segmentParallelTransport A' (S x) (S x + t • L v)) _ 0 := p'.2.2.1 (S x) hx' (L v)
  have d3 : HasDerivAt (fun t : ℝ => h (x + t • v)) (fderiv ℝ h x v) 0 :=
    hh.hasFDerivAt.hasLineDerivAt v
  have d4 := (d3.mul d2).mul_const (star (h x))
  have hcont : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • v := by fun_prop
    simpa using this.tendsto 0
  have d5 := d4.congr_of_eventuallyEq (f₁ := fun t : ℝ => segmentParallelTransport A x (x + t • v))
    ((hcont.eventually he).mono fun t ht => by simp only [Pi.mul_apply]; rw [ht, hS])
  have e := d1.unique d5
  simp only [zero_smul, add_zero, (p'.1 _ hx' _ hx').2.2.1, mul_one] at e
  have e2 := congrArg InfinitesimalGaugeAlgebra.ofGaugeAlgebra e
  rw [map_neg, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_toGaugeAlgebra, add_mul, map_add, mul_neg, neg_mul, map_neg] at e2
  rw [GaugeAlgebraBracketFormulas.adjointAction_def, ← neg_inj, e2]
  abel

theorem sum_single_smul_eq (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (i : Fin 4) :
    ∑ m, (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) m • a m = a i := by
  simp [ite_smul]

theorem pullbackPotential_apply (A : GaugePotential r s) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace) (x : RealFourSpace) (i : Fin 4) :
    pullbackPotential A ψ O x i = ∑ m, O x (EuclideanSpace.single i 1) m • A (ψ x) m := by
  simp [pullbackPotential]

theorem sum_smul_cotangentTensorMap_id (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (O : RealFourSpace →L[ℝ] RealFourSpace) (v : RealFourSpace) :
    ∑ m, v m • pullbackTensorMap O (ContinuousLinearMap.id ℝ _) a m = ∑ m, O v m • a m := by
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply, Finset.sum_apply]
  conv_rhs => rw [hv]
  simp only [cotangentTensorMap_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, ContinuousLinearMap.id_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_smul]
  simp [Finset.sum_apply]

theorem sum_basisVector_smul_coordinatePotential {e : Frame} {x : RealFourSpace} (he : (e x).IsInvertible) (A : GaugePotential r s) (i : Fin 4) :
    ∑ m, e.basisVector i x m • coordinatePotential e A x m = A x i := by
  simp only [coordinatePotential, pullbackPotential]
  rw [sum_smul_cotangentTensorMap_id, Frame.coframe, Frame.basisVector, he.inverse_apply_self, sum_single_smul_eq]; rfl

theorem contDiffOn_coordinatePotential [Fact FieldStrengthPullbackNaturality] {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (coordinatePotential e A) U := by
  refine ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat e U U id e.coframe A
    ⟨he.isOpen, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩ he contDiffOn_id
    (mapsTo_id _) (fun x hx => ?_) hA).1
  ext1 v
  simp [Frame.flat, Frame.coframe, (he.isInvertible x hx).self_apply_inverse]

theorem transportFromInfinity_mul_eq_of_mul_eq_at_point [Fact TransportFromInfinityBasePointChange] [Fact TwoChartConnectionProperties] {v v' : TwoChartConnection r s} (hv : v.IsSmoothAntiSelfDual) (hv' : v'.IsSmoothAntiSelfDual)
    (hu' : ∀ Y θ, ‖θ‖ = 1 → v'.transportFromInfinity Y θ ∈ unitary (GaugeAmbientAlgebra r s))
    (hu0 : ∀ Y θ, ‖θ‖ = 1 → v.transportFromInfinity Y θ ∈ unitary (GaugeAmbientAlgebra r s))
    {S : RealFourSpace → RealFourSpace} {lam : ℝ} (hl : 0 < lam) {u : RealFourSpace → GaugeAmbientAlgebra r s} (hu : ∀ y, u y ∈ unitary (GaugeAmbientAlgebra r s))
    {θ θ' : RealFourSpace} (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) (hS : ∀ x (t : ℝ), S (x + t • θ) = S x + (lam * t) • θ')
    (he : ∀ x y, segmentParallelTransport v.potential x y = u y * segmentParallelTransport v'.potential (S x) (S y) * star (u x)) {Y₀ : RealFourSpace} {c d : GaugeAmbientAlgebra r s}
    (h0 : v.transportFromInfinity Y₀ θ * c = u Y₀ * v'.transportFromInfinity (S Y₀) θ' * d) (Y : RealFourSpace) :
    v.transportFromInfinity Y θ * c = u Y * v'.transportFromInfinity (S Y) θ' * d := by
  have t1 := (Fact.out : TransportFromInfinityBasePointChange) r s v hv Y Y₀ θ hθ
  have t2 := ((Fact.out : TransportFromInfinityBasePointChange) r s v' hv' (S Y) (S Y₀) θ' hθ').comp
    (tendsto_id.const_mul_atTop hl)
  have t3 := (t2.const_mul (u Y)).mul_const (star (u Y₀))
  have e := tendsto_nhds_unique t1 (t3.congr fun R => by
    simp only [Function.comp, id, he, hS, mul_assoc, star_mul_mul_cancel_left_of_mem_unitary (hu _)])
  calc v.transportFromInfinity Y θ * c = v.transportFromInfinity Y θ * star (v.transportFromInfinity Y₀ θ) * (v.transportFromInfinity Y₀ θ * c) := by
        rw [mul_assoc, star_mul_mul_cancel_left_of_mem_unitary (hu0 _ _ hθ)]
    _ = _ := by rw [e, h0]; simp only [mul_assoc, star_mul_mul_cancel_left_of_mem_unitary (hu _), star_mul_mul_cancel_left_of_mem_unitary (hu' _ _ hθ')]

section
variable {V : Type} {k : ℕ}
theorem isSmoothUnitaryOn_radialGauge [Fact SegmentTransportProperties] {Λ : ChartPotentialData r s V k} {U : Set RealFourSpace} (hU : IsOpen U) (hc : Convex ℝ U)
    (hA : ContDiffOn ℝ ∞ Λ.potential U) {y : RealFourSpace} (hy : y ∈ U) (g : GaugeGroup r s) : IsSmoothUnitaryOn (Λ.radialGauge y g) U := by
  have p := (Fact.out : SegmentTransportProperties) r s U _ hU hc hA
  refine ⟨ContDiffOn.mul ?_ contDiffOn_const, fun x hx => mul_mem (p.1 y hy x hx).1 g.2⟩
  exact p.2.1.comp (f := fun u : RealFourSpace => (y, u)) (by fun_prop) fun u hu => ⟨hy, hu⟩

theorem segmentParallelTransport_eq_of_holonomyPairing_eq [Fact SegmentTransportProperties] {Λ Λ₀ : ChartPotentialData r s V k} {U U₀ W : Set RealFourSpace} (hU : IsOpen U) (hc : Convex ℝ U)
    (hA : ContDiffOn ℝ ∞ Λ.potential U) (hU₀ : IsOpen U₀) (hc₀ : Convex ℝ U₀) (hA₀ : ContDiffOn ℝ ∞ Λ₀.potential U₀)
    {y y₀ : RealFourSpace} (hy : y ∈ U) (hy₀ : y₀ ∈ U₀) (g g₀ : GaugeGroup r s) {κ κ₀ : RealFourSpace → RealFourSpace} (hκ : Continuous κ)
    (hκ₀ : Continuous κ₀) (hW : IsOpen W) (hm : MapsTo κ W U) (hm₀ : MapsTo κ₀ W U₀)
    (hrt : Continuous Λ.outerCutoff) (hrt₀ : ∀ z, Λ₀.outerCutoff (κ₀ z) = Λ.outerCutoff (κ z))
    (h : ∀ φ ℓ, IsSmoothTestFunction φ → Λ.holonomyPairing y g κ φ ℓ = Λ₀.holonomyPairing y₀ g₀ κ₀ φ ℓ) {x z : RealFourSpace} (hx : x ∈ W) (hz : z ∈ W)
    (hx0 : Λ.outerCutoff (κ x) ≠ 0) (hz0 : Λ.outerCutoff (κ z) ≠ 0) :
    segmentParallelTransport Λ₀.potential (κ₀ x) (κ₀ z) = (Λ₀.radialGauge y₀ g₀ (κ₀ z) * star (Λ.radialGauge y g (κ z))) * segmentParallelTransport Λ.potential (κ x) (κ z) *
      star (Λ₀.radialGauge y₀ g₀ (κ₀ x) * star (Λ.radialGauge y g (κ x))) := by
  have key : ∀ {Λ : ChartPotentialData r s V k} {U : Set RealFourSpace}, IsOpen U → Convex ℝ U → ContDiffOn ℝ ∞ Λ.potential U → ∀ {y : RealFourSpace},
      y ∈ U → ∀ (g : GaugeGroup r s) {κ : RealFourSpace → RealFourSpace}, Continuous κ → MapsTo κ W U → ContinuousOn
      (fun w : RealFourSpace × RealFourSpace => star (Λ.radialGauge y g (κ w.2)) * segmentParallelTransport Λ.potential (κ w.1) (κ w.2) * Λ.radialGauge y g (κ w.1)) (W ×ˢ W) := by
    intro Λ U hU hc hA y hy g κ hκ hm
    have p := (Fact.out : SegmentTransportProperties) r s U _ hU hc hA
    have q := (isSmoothUnitaryOn_radialGauge hU hc hA hy g).contDiffOn.continuousOn
    refine (ContinuousOn.mul (ContinuousOn.star ?_) ?_).mul ?_
    · exact q.comp (hκ.comp continuous_snd).continuousOn fun w hw => hm hw.2
    · have := p.2.1.continuousOn.comp (s := W ×ˢ W)
        ((hκ.comp continuous_fst).prodMk (hκ.comp continuous_snd)).continuousOn
        fun w hw => ⟨hm hw.1, hm hw.2⟩
      simpa only [Function.comp_def] using this
    · exact q.comp (hκ.comp continuous_fst).continuousOn fun w hw => hm hw.1
  have e := eq_of_integral_mul_continuousLinearMap_eq volume (hW.prod hW) (c := fun w : RealFourSpace × RealFourSpace => Λ.outerCutoff (κ w.1) * Λ.outerCutoff (κ w.2))
    (((hrt.comp hκ).comp continuous_fst).mul ((hrt.comp hκ).comp continuous_snd)).continuousOn (key hU hc hA hy g hκ hm) (key hU₀ hc₀ hA₀ hy₀ g₀ hκ₀ hm₀) (fun φ ℓ h1 _ => by
      have := h φ ℓ h1
      simp only [ChartPotentialData.holonomyPairing, hrt₀] at this
      exact this) (x, z) ⟨hx, hz⟩ (mul_ne_zero hx0 hz0)
  have u := (isSmoothUnitaryOn_radialGauge hU₀ hc₀ hA₀ hy₀ g₀).mem_unitary
  simp only at e
  rw [star_mul, star_star]
  calc _ = Λ₀.radialGauge y₀ g₀ (κ₀ z) * (star (Λ₀.radialGauge y₀ g₀ (κ₀ z)) * segmentParallelTransport Λ₀.potential (κ₀ x) (κ₀ z) * Λ₀.radialGauge y₀ g₀ (κ₀ x)) *
      star (Λ₀.radialGauge y₀ g₀ (κ₀ x)) := by
        simp only [mul_assoc, mul_star_mul_cancel_left_of_mem_unitary (u _ (hm₀ hz)), (Unitary.mem_iff.1 (u _ (hm₀ hx))).2, mul_one]
    _ = _ := by rw [← e]; simp only [mul_assoc]
end

end TreeReconstruction
end MonopoleEquations
