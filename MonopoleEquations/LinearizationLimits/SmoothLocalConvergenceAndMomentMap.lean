import MonopoleEquations.LinearizationLimits.SolutionFamilyOpenConditions
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearizationConvergence

section
variable {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} {W W' : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']

theorem tendstoSmoothLocally_const (hU : IsOpen U) {c : ι → W} {c' : W} (h : Tendsto c (l : Filter ι) (𝓝 c')) :
    TendstoSmoothLocally (l : Filter ι) U (fun n _ => c n) (fun _ => c') := by
  refine ⟨hU, contDiffOn_const, fun x _ k => ⟨1, one_pos, fun ε hε => ?_⟩⟩
  have h1 : ∀ᶠ n in (l : Filter ι), ‖c n - c'‖ ≤ ε :=
    (tendsto_iff_norm_sub_tendsto_zero.1 h).eventually (ge_mem_nhds hε)
  filter_upwards [h1] with n hn
  refine ⟨contDiffOn_const, fun j _ y _ => ?_⟩
  rcases j with _ | j
  · rw [SmoothLocalConvergenceGaugeFields.norm_iteratedFDeriv_zero_sub_eq]; exact hn
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]
    simp only [Pi.zero_apply, sub_zero, norm_zero]; exact hε.le

def orthogonalSumInl (W W' : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] :
    W →L[ℝ] OrthogonalSum W W' :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ W W').symm.toContinuousLinearMap ∘L ContinuousLinearMap.inl ℝ W W'
def orthogonalSumInr (W W' : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] :
    W' →L[ℝ] OrthogonalSum W W' :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ W W').symm.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ W W'
theorem orthogonalSumMk_eq_inl_add_inr (a : W) (b : W') : (orthogonalSumMk a b : OrthogonalSum W W') = orthogonalSumInl W W' a + orthogonalSumInr W W' b := by
  simp only [orthogonalSumInl, orthogonalSumInr, ContinuousLinearMap.comp_apply]
  simp only [orthogonalSumMk, ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rfl

variable [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_orthogonalSumMk {f : ι → RealFourSpace → W} {g : RealFourSpace → W} {f' : ι → RealFourSpace → W'} {g' : RealFourSpace → W'}
    (hf : TendstoSmoothLocally (l : Filter ι) U f g) (hg : TendstoSmoothLocally (l : Filter ι) U f' g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => (orthogonalSumMk (f n x) (f' n x) : OrthogonalSum W W')) (fun x => orthogonalSumMk (g x) (g' x)) :=
  ((hf.continuousLinearMap (orthogonalSumInl W W')).add (hg.continuousLinearMap (orthogonalSumInr W W'))).congr_of_forall_eq (fun _ _ => (orthogonalSumMk_eq_inl_add_inr _ _).symm) (fun _ => (orthogonalSumMk_eq_inl_add_inr _ _).symm)

theorem tendstoSmoothLocally_const_smul (c : ℝ) {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => c • f n x) (fun x => c • g x) :=
  (hf.continuousLinearMap (c • ContinuousLinearMap.id ℝ W)).congr_of_forall_eq (fun _ _ => by simp) (fun _ => by simp)

theorem tendstoSmoothLocally_apply_of_tendsto {L : ι → W →L[ℝ] W'} {L' : W →L[ℝ] W'} (hL : Tendsto L (l : Filter ι) (𝓝 L'))
    {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => L n (f n x)) (fun x => L' (g x)) :=
  ((tendstoSmoothLocally_const hf.isOpen hL).bilinear ((ContinuousLinearMap.apply ℝ W').flip) hf).congr_of_forall_eq
    (fun _ _ => by simp) (fun _ => by simp)
end


section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem integral_ofSameSpinTransitions [MeasurableSpace X] {B B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B') (f : 𝒜.LocalFamily ℝ) :
    (M.ofSameSpinTransitions h).frameGeometry.integral f = M.frameGeometry.integral f := by
  simp only [OrthonormalFrameMetric.integral, OrthonormalFrameMetric.frameVolumeMeasure, CompatibleMetric.frameGeometry, CompatibleMetric.ofSameSpinTransitions]
theorem l2Inner_ofSameSpinTransitions [MeasurableSpace X] {B B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : HasSameSpinTransitions B B') {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (u v : 𝒜.LocalFamily W) : (M.ofSameSpinTransitions h).l2Inner u v = M.l2Inner u v :=
  integral_ofSameSpinTransitions M h _

theorem isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) : 𝒜.IsContinuous fun a x => f a x + g a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩
theorem isContinuous_mul {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) : 𝒜.IsContinuous fun a x => f a x * g a x :=
  ⟨fun a b x hx => by simp only [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).mul (hg.2 a)⟩
theorem isContinuous_const (c : ℝ) : 𝒜.IsContinuous fun _ _ => c := ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem exists_bound_of_isContinuous [Fact AtlasPropertiesHold] {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) : ∃ C, ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x ≤ C := by
  by_cases h : ∃ a, ∃ x, x ∈ 𝒜.chartTarget a
  · obtain ⟨a, x, hx⟩ := h
    obtain ⟨b, y, _, hmax⟩ := ((@Fact.out AtlasPropertiesHold _) 𝒜).exists_forall_le hf a x hx
    exact ⟨f b y, hmax⟩
  · simp only [not_exists] at h
    exact ⟨0, fun a x hx => absurd hx (h a x)⟩

theorem exists_bound_of_isSmoothSection [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W}
    (hu : κ.IsSmoothSection u) : ∃ C, 𝒜.IsNormBoundedBy u C :=
  exists_bound_of_isContinuous (((@Fact.out HasSmoothSectionCalculus _) G κ κ).isSmooth_norm_sq hκ hu).1

theorem isContinuous_norm_covariantDeriv_sq [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {h : X → ℝ}
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h) :
    𝒜.IsContinuous (fun a x => ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize h a) x‖ ^ 2) := by
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hC := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have hN := (@Fact.out HasMetricConnectionCalculus _) M.frameGeometry
  have capi := hN.2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hC.trivial_isOrthogonalCocycle hN.2.1
  have hs : (TransitionCocycle.trivial 𝒜 ℝ).IsSmoothSection (𝒜.localize h) := hC.trivial_isSmoothSection_iff.2 ⟨hA.isSmooth_localize hh, hA.isCompatible_localize h⟩
  have hcs := capi.isSmoothSection_covariantDeriv hs
  have hT := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry) ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry)
  exact (hT.isSmooth_norm_sq (hC.cotangentTensor_isOrthogonalCocycle hC.trivial_isOrthogonalCocycle) hcs).2.1

variable [MeasurableSpace X] [BorelSpace X]

theorem l2NormSq_le_sq_mul_of_norm_le [Fact IntegralPropertiesHold] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {W W' : Type} [NormedAddCommGroup W]
    [NormedAddCommGroup W'] {u : 𝒜.LocalFamily W} {v : 𝒜.LocalFamily W'} (hu : 𝒜.IsContinuous fun a x => ‖u a x‖ ^ 2)
    (hv : 𝒜.IsContinuous fun a x => ‖v a x‖ ^ 2) (C : ℝ) (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖u a x‖ ≤ C * ‖v a x‖) :
    M.l2NormSq u ≤ C ^ 2 * M.l2NormSq v := by
  have hA := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  unfold CompatibleMetric.l2NormSq
  rw [← hA.integral_const_mul]
  refine hA.integral_mono hu (isContinuous_mul (isContinuous_const _) hv) fun a x hx => ?_
  have h0 := h a x hx
  calc ‖u a x‖ ^ 2 ≤ (C * ‖v a x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
    _ = C ^ 2 * ‖v a x‖ ^ 2 := by ring

theorem l2NormSq_sub_le [Fact IntegralPropertiesHold] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {W : Type} [NormedAddCommGroup W]
    {u v : 𝒜.LocalFamily W} (huv : 𝒜.IsContinuous fun a x => ‖u a x - v a x‖ ^ 2) (hu : 𝒜.IsContinuous fun a x => ‖u a x‖ ^ 2)
    (hv : 𝒜.IsContinuous fun a x => ‖v a x‖ ^ 2) : M.l2NormSq (u - v) ≤ 2 * M.l2NormSq u + 2 * M.l2NormSq v := by
  have hA := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  unfold CompatibleMetric.l2NormSq
  rw [← hA.integral_const_mul, ← hA.integral_const_mul, ← hA.integral_add (isContinuous_mul (isContinuous_const _) hu)
    (isContinuous_mul (isContinuous_const _) hv)]
  refine hA.integral_mono huv (isContinuous_add (isContinuous_mul (isContinuous_const _) hu) (isContinuous_mul (isContinuous_const _) hv))
    fun a x _ => ?_
  have h1 := norm_sub_le (u a x) (v a x)
  have h2 : ‖u a x - v a x‖ ^ 2 ≤ (‖u a x‖ + ‖v a x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (‖u a x‖ - ‖v a x‖)]

theorem l2NormSq_le_of_norm_le_add_add [Fact IntegralPropertiesHold] {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {W W1 W2 : Type} [NormedAddCommGroup W]
    [NormedAddCommGroup W1] [NormedAddCommGroup W2] {u : 𝒜.LocalFamily W} {f1 : 𝒜.LocalFamily W1} {f2 : 𝒜.LocalFamily W2}
    (hu : 𝒜.IsContinuous fun a x => ‖u a x‖ ^ 2) (h1 : 𝒜.IsContinuous fun a x => ‖f1 a x‖ ^ 2)
    (h2 : 𝒜.IsContinuous fun a x => ‖f2 a x‖ ^ 2) (K1 K2 c : ℝ)
    (h : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖u a x‖ ≤ K1 * ‖f1 a x‖ + K2 * ‖f2 a x‖ + c) :
    M.l2NormSq u ≤ 3 * (K1 ^ 2 * M.l2NormSq f1 + K2 ^ 2 * M.l2NormSq f2 + c ^ 2 * M.frameGeometry.integral fun _ _ => 1) := by
  have hA := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  unfold CompatibleMetric.l2NormSq
  have e : (3 * (K1 ^ 2 * M.frameGeometry.integral (fun a x => ‖f1 a x‖ ^ 2) + K2 ^ 2 * M.frameGeometry.integral (fun a x => ‖f2 a x‖ ^ 2) +
      c ^ 2 * M.frameGeometry.integral fun _ _ => 1)) = M.frameGeometry.integral (fun a x => 3 * (K1 ^ 2 * ‖f1 a x‖ ^ 2 +
        K2 ^ 2 * ‖f2 a x‖ ^ 2 + c ^ 2 * 1)) := by
    rw [hA.integral_const_mul, hA.integral_add (isContinuous_add (isContinuous_mul (isContinuous_const _) h1) (isContinuous_mul (isContinuous_const _) h2))
      (isContinuous_mul (isContinuous_const _) (isContinuous_const _)), hA.integral_add (isContinuous_mul (isContinuous_const _) h1)
      (isContinuous_mul (isContinuous_const _) h2), hA.integral_const_mul, hA.integral_const_mul, hA.integral_const_mul]
  rw [e]
  refine hA.integral_mono hu (isContinuous_mul (isContinuous_const _) (isContinuous_add (isContinuous_add (isContinuous_mul (isContinuous_const _) h1)
    (isContinuous_mul (isContinuous_const _) h2)) (isContinuous_mul (isContinuous_const _) (isContinuous_const _)))) fun a x hx => ?_
  have h0 := h a x hx
  have hs : ‖u a x‖ ^ 2 ≤ (K1 * ‖f1 a x‖ + K2 * ‖f2 a x‖ + c) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
  nlinarith [sq_nonneg (K1 * ‖f1 a x‖ - K2 * ‖f2 a x‖), sq_nonneg (K1 * ‖f1 a x‖ - c),
    sq_nonneg (K2 * ‖f2 a x‖ - c)]
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem firstOrderOperator_smul (e : Frame) (Γ : Connection W) (γ : Fin 4 → W →L[ℝ] W') {f : RealFourSpace → ℝ} {u : RealFourSpace → W} {x : RealFourSpace}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) :
    covariantFirstOrderOperator e Γ γ (fun y => f y • u y) x = f x • covariantFirstOrderOperator e Γ γ u x + ∑ i, γ i (e.directionalDeriv i f x • u x) := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, fderiv_fun_smul hf hu, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_add]; abel

theorem firstOrderOperator_eq_zero_of_eventuallyEq_zero (e : Frame) (Γ : Connection W) (γ : Fin 4 → W →L[ℝ] W') {u : RealFourSpace → W} {x : RealFourSpace}
    (hu : u =ᶠ[𝓝 x] 0) : covariantFirstOrderOperator e Γ γ u x = 0 := by
  simp only [covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, hu.fderiv_eq, hu.eq_of_nhds]
  simp

theorem norm_sum_apply_directionalDeriv_smul_le (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (f : RealFourSpace → ℝ) (x : RealFourSpace) (w : W) :
    ‖∑ i, γ i (e.directionalDeriv i f x • w)‖ ≤ (∑ i, ‖γ i‖) * ‖covariantDeriv e (0 : Connection ℝ) f x‖ * ‖w‖ := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hi : |e.directionalDeriv i f x| ≤ ‖covariantDeriv e (0 : Connection ℝ) f x‖ := by
    have := PiLp.norm_apply_le (covariantDeriv e (0 : Connection ℝ) f x) i
    simpa [covariantDeriv, covariantDerivAlong] using this
  calc ‖γ i (e.directionalDeriv i f x • w)‖ ≤ ‖γ i‖ * ‖e.directionalDeriv i f x • w‖ := (γ i).le_opNorm _
    _ = ‖γ i‖ * (|e.directionalDeriv i f x| * ‖w‖) := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖γ i‖ * (‖covariantDeriv e (0 : Connection ℝ) f x‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
  (τ : GaugeFactor r s → ℝ)

theorem scaledMomentMap_add_left (v v' w : V) : P.scaledMomentMap τ (v + v') w = P.scaledMomentMap τ v w + P.scaledMomentMap τ v' w := by
  unfold QuaternionicRepresentation.scaledMomentMap; rw [← WithLp.toLp_add]; congr 1; funext a; simp
theorem scaledMomentMap_add_right (v w w' : V) : P.scaledMomentMap τ v (w + w') = P.scaledMomentMap τ v w + P.scaledMomentMap τ v w' := by
  unfold QuaternionicRepresentation.scaledMomentMap; rw [← WithLp.toLp_add]; congr 1; funext a; simp
theorem scaledMomentMap_sub_left (v v' w : V) : P.scaledMomentMap τ (v - v') w = P.scaledMomentMap τ v w - P.scaledMomentMap τ v' w := by
  unfold QuaternionicRepresentation.scaledMomentMap; rw [← WithLp.toLp_sub]; congr 1; funext a; simp
theorem scaledMomentMap_sub_right (v w w' : V) : P.scaledMomentMap τ v (w - w') = P.scaledMomentMap τ v w - P.scaledMomentMap τ v w' := by
  unfold QuaternionicRepresentation.scaledMomentMap; rw [← WithLp.toLp_sub]; congr 1; funext a; simp
theorem scaledMomentMap_smul_left (c : ℝ) (v w : V) : P.scaledMomentMap τ (c • v) w = c • P.scaledMomentMap τ v w := by
  unfold QuaternionicRepresentation.scaledMomentMap; rw [← WithLp.toLp_smul]; congr 1; funext a; simp
theorem scaledMomentMap_smul_right (c : ℝ) (v w : V) : P.scaledMomentMap τ v (c • w) = c • P.scaledMomentMap τ v w := by
  unfold QuaternionicRepresentation.scaledMomentMap; rw [← WithLp.toLp_smul]; congr 1; funext a; simp
theorem scaledMomentMap_zero_coupling (v w : V) : P.scaledMomentMap 0 v w = 0 := by
  unfold QuaternionicRepresentation.scaledMomentMap; rw [← WithLp.toLp_zero]; congr 1; funext a
  ext α; simp [InfinitesimalGaugeAlgebra.couplingScale]

theorem scaledMomentMap_polarization (v w : V) : P.scaledMomentMap τ (v + w) (v + w) - P.scaledMomentMap τ (v - w) (v - w) =
    (2 : ℝ) • (P.scaledMomentMap τ v w + P.scaledMomentMap τ w v) := by
  simp only [scaledMomentMap_add_left, scaledMomentMap_add_right, scaledMomentMap_sub_left, scaledMomentMap_sub_right, two_smul]
  abel

theorem norm_couplingScale_le (ξ : InfinitesimalGaugeAlgebra r s) : ‖InfinitesimalGaugeAlgebra.couplingScale τ ξ‖ ≤ ‖τ‖ * ‖ξ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg τ), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have h1 : (τ α.factor) ^ 2 ≤ ‖τ‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm τ α.factor) 2
  simp only [InfinitesimalGaugeAlgebra.couplingScale, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

theorem norm_scaledMomentMap_le (v w : V) : ‖P.scaledMomentMap τ v w‖ ≤ (∑ a, ‖P.polarizedMomentMap a‖) * ‖τ‖ * ‖v‖ * ‖w‖ := by
  have hs : ‖P.scaledMomentMap τ v w‖ ≤ ∑ a, ‖InfinitesimalGaugeAlgebra.couplingScale τ (P.polarizedMomentMap a v w)‖ := by
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
    simp only [QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  refine hs.trans ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  calc ‖InfinitesimalGaugeAlgebra.couplingScale τ (P.polarizedMomentMap a v w)‖ ≤ ‖τ‖ * ‖P.polarizedMomentMap a v w‖ := norm_couplingScale_le τ _
    _ ≤ ‖τ‖ * (‖P.polarizedMomentMap a‖ * ‖v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((P.polarizedMomentMap a).le_opNorm₂ v w) (norm_nonneg _)
    _ = _ := by ring
end

end LinearizationConvergence
end MonopoleEquations
