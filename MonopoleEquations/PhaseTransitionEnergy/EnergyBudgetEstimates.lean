import MonopoleEquations.PhaseTransitionEnergy.PhaseTransitionCutoffData
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace EnergyBudget

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

lemma isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous fun a x => f a x * g a x :=
  ⟨fun a b x hx => by dsimp only; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩

lemma isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous fun a x => f a x + g a x :=
  ⟨fun a b x hx => by dsimp only; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩

lemma isContinuous_const_mul (c : ℝ) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous fun a x => c * f a x :=
  ⟨fun a b x hx => by dsimp only; rw [hf.1 a b x hx], fun a => continuousOn_const.mul (hf.2 a)⟩

lemma isContinuous_of_eq_on_chartTarget (hA : 𝒜.IsAdmissible) {f g : 𝒜.LocalFamily ℝ} (hg : 𝒜.IsContinuous g)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = g a x) : 𝒜.IsContinuous f :=
  ⟨fun a b x hx => by
      rw [h a x (hA.overlap_subset a b hx), h b _ (hA.overlap_subset b a (hA.transition_mem_overlap a b x hx))]
      exact hg.1 a b x hx,
    fun a => (hg.2 a).congr fun x hx => h a x hx⟩

lemma tsupport_sq_subset (ζ : X → ℝ) : tsupport (fun p => ζ p ^ 2) ⊆ tsupport ζ :=
  closure_mono fun p hp => by
    simp only [Function.mem_support] at hp ⊢
    exact fun h => hp (by simp [h])
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}
  {G : OrthonormalFrameMetric 𝒜}

lemma integral_linear_combination_three (hG : G.IntegralProperties) {f1 f2 f3 : 𝒜.LocalFamily ℝ} (h1 : 𝒜.IsContinuous f1) (h2 : 𝒜.IsContinuous f2)
    (h3 : 𝒜.IsContinuous f3) (c1 c2 c3 : ℝ) :
    G.integral (fun a x => c1 * f1 a x + c2 * f2 a x + c3 * f3 a x) =
      c1 * G.integral f1 + c2 * G.integral f2 + c3 * G.integral f3 := by
  have a1 := isContinuous_const_mul c1 h1
  have a2 := isContinuous_const_mul c2 h2
  have a3 := isContinuous_const_mul c3 h3
  rw [hG.integral_add (isContinuous_add a1 a2) a3, hG.integral_add a1 a2, hG.integral_const_mul, hG.integral_const_mul,
    hG.integral_const_mul]

lemma integral_linear_combination_five (hG : G.IntegralProperties) {f1 f2 f3 f4 f5 : 𝒜.LocalFamily ℝ} (h1 : 𝒜.IsContinuous f1) (h2 : 𝒜.IsContinuous f2)
    (h3 : 𝒜.IsContinuous f3) (h4 : 𝒜.IsContinuous f4) (h5 : 𝒜.IsContinuous f5) (c1 c2 c3 c4 c5 : ℝ) :
    G.integral (fun a x => c1 * f1 a x + c2 * f2 a x + c3 * f3 a x + c4 * f4 a x + c5 * f5 a x) =
      c1 * G.integral f1 + c2 * G.integral f2 + c3 * G.integral f3 + c4 * G.integral f4 + c5 * G.integral f5 := by
  have a1 := isContinuous_const_mul c1 h1
  have a2 := isContinuous_const_mul c2 h2
  have a3 := isContinuous_const_mul c3 h3
  have a4 := isContinuous_const_mul c4 h4
  have a5 := isContinuous_const_mul c5 h5
  rw [hG.integral_add (isContinuous_add (isContinuous_add (isContinuous_add a1 a2) a3) a4) a5,
    hG.integral_add (isContinuous_add (isContinuous_add a1 a2) a3) a4, hG.integral_add (isContinuous_add a1 a2) a3,
    hG.integral_add a1 a2, hG.integral_const_mul, hG.integral_const_mul, hG.integral_const_mul, hG.integral_const_mul,
    hG.integral_const_mul]

lemma integral_le_integral_of_le_comp_chart_symm (hA : 𝒜.IsAdmissible) {f : 𝒜.LocalFamily ℝ} {g : X → ℝ} (hg : Integrable g G.frameVolumeMeasure)
    (h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ f a x) (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x ≤ g ((𝒜.chart a).symm x)) :
    G.integral f ≤ ∫ p, g p ∂G.frameVolumeMeasure := by
  unfold OrthonormalFrameMetric.integral
  have hm : ∀ p, 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTarget (𝒜.chartIndex p) :=
    fun p => (𝒜.chart (𝒜.chartIndex p)).map_source (hA.mem_chart_chartIndex_source p)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p => ?_) hg
    (Filter.Eventually.of_forall fun p => ?_)
  · exact h0 _ _ (hm p)
  · have := h _ _ (hm p)
    rwa [(𝒜.chart (𝒜.chartIndex p)).left_inv (hA.mem_chart_chartIndex_source p)] at this
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma inner_scaledMomentMap_momentMap (P : QuaternionicRepresentation r s V) (t : GaugeFactor r s → ℝ) (v : V) (m : Fin 3) :
    ⟪P.scaledMomentMap t v v m, P.momentMap v m⟫ = ∑ α : GaugeAlgebraBasisIndex r s, t α.factor * P.momentMap v m α ^ 2 := by
  simp only [QuaternionicRepresentation.scaledMomentMap, QuaternionicRepresentation.momentMap, InfinitesimalGaugeAlgebra.couplingScale, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [sq, mul_left_comm]

lemma antiholomorphicPartNormSq_nonneg (P : QuaternionicRepresentation r s V) (B : CotangentTensor V) : 0 ≤ P.antiholomorphicPartNormSq B := by
  unfold QuaternionicRepresentation.antiholomorphicPartNormSq; positivity

lemma covariantDeriv_eq_zero_of_forall_le {e : Frame} {u : RealFourSpace → ℝ} {x : RealFourSpace} (h : ∀ y, u y ≤ u x) :
    covariantDeriv e (0 : Connection ℝ) u x = 0 := by
  have hf : fderiv ℝ u x = 0 := IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall h)
  ext i
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, hf]

lemma energyBudget_arith_le {lev Ib I1 I0 Iφ Imu Iw IW1 E k1 k2 q C'' C S Λ β ε : ℝ}
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hΛ : 0 ≤ Λ) (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hC'' : 0 ≤ C'')
    (hq : Λ * q ≤ 1 / 2)
    (ha : Ib = 1 / 2 * I1 + -2 * I0 + 1 * Imu + Λ * Iw + -Λ * IW1)
    (hb : 1 / 2 * I1 + -1 * Iφ + 1 * Imu ≤ k1 * E) (hc : Iw ≤ q * I1 + k2 * E)
    (hd : lev ≤ Imu + C'' * β) (he : Iφ ≤ (1 + ε) * I0) (hW1 : 0 ≤ IW1) (hI1 : 0 ≤ I1)
    (hg : I0 ≤ S ^ 2 * C) (hE : E ≤ C ^ 2 * S ^ 2 * β + ε * S ^ 2 * C) :
    lev + Ib ≤ ((2 * k1 + Λ * k2) * C ^ 2 * S ^ 2 + C'' + (2 * k1 + Λ * k2) * |C| * S ^ 2 +
      2 * S ^ 2 * |C| + 1) * (β + ε) := by
  have s0 : 0 ≤ Λ * IW1 := mul_nonneg hΛ hW1
  have s1 : Λ * Iw ≤ Λ * (q * I1 + k2 * E) := mul_le_mul_of_nonneg_left hc hΛ
  have s2 : Λ * q * I1 ≤ 1 / 2 * I1 := mul_le_mul_of_nonneg_right hq hI1
  have s3 : ε * I0 ≤ ε * (S ^ 2 * C) := mul_le_mul_of_nonneg_left hg hε
  have hKt : 0 ≤ 2 * k1 + Λ * k2 := by nlinarith [mul_nonneg hΛ hk2]
  have s4 : (2 * k1 + Λ * k2) * E ≤ (2 * k1 + Λ * k2) * (C ^ 2 * S ^ 2 * β + ε * S ^ 2 * C) :=
    mul_le_mul_of_nonneg_left hE hKt
  have hCa : C ≤ |C| := le_abs_self C
  have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
  have hCa0 : 0 ≤ |C| := abs_nonneg C
  have s5 : (2 * k1 + Λ * k2) * (ε * S ^ 2 * C) ≤ (2 * k1 + Λ * k2) * (ε * S ^ 2 * |C|) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCa (mul_nonneg hε hS2)) hKt
  have habs : ε * (S ^ 2 * C) ≤ ε * (S ^ 2 * |C|) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCa hS2) hε
  have s7 : 0 ≤ (2 * k1 + Λ * k2) * C ^ 2 * S ^ 2 * ε :=
    mul_nonneg (mul_nonneg (mul_nonneg hKt (sq_nonneg C)) hS2) hε
  have s8 : 0 ≤ C'' * ε := mul_nonneg hC'' hε
  have s9 : 0 ≤ (2 * k1 + Λ * k2) * |C| * S ^ 2 * β :=
    mul_nonneg (mul_nonneg (mul_nonneg hKt hCa0) hS2) hβ
  have s10 : 0 ≤ 2 * S ^ 2 * |C| * β := by positivity
  linarith
end

end EnergyBudget
end MonopoleEquations
