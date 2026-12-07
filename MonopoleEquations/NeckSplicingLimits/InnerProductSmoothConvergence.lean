import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeInnerProductLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_groupAction_of_mem_unitary (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (u w : V) :
    ⟪P.groupAction g u, P.groupAction g w⟫ = ⟪u, w⟫ := by
  rw [hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, Unitary.star_mul_self_of_mem hg,
    hP.groupAction_one, ContinuousLinearMap.one_apply]

theorem inner_quaternionMul_of_norm_eq_one (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {a : ℍ} (ha : ‖a‖ = 1) (u w : V) :
    ⟪P.quaternionMul a u, P.quaternionMul a w⟫ = ⟪u, w⟫ := by
  rw [hP.inner_quaternionMul_left, ← ContinuousLinearMap.mul_apply, ← hP.quaternionMul_mul, Quaternion.star_mul_self,
    Quaternion.normSq_eq_norm_mul_self, ha, mul_one, Quaternion.coe_one, hP.quaternionMul_one,
    ContinuousLinearMap.one_apply]

theorem inner_smul_groupAction_quaternionMul (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) {a : ℍ}
    (ha : ‖a‖ = 1) (c : ℝ) (u w : V) :
    ⟪c • P.groupAction g (P.quaternionMul a u), c • P.groupAction g (P.quaternionMul a w)⟫ = c ^ 2 * ⟪u, w⟫ := by
  rw [real_inner_smul_left, real_inner_smul_right, inner_groupAction_of_mem_unitary P hP hg, inner_quaternionMul_of_norm_eq_one P hP ha]; ring

theorem contDiff_det : ContDiff ℝ ∞ (fun M : RealFourSpace →L[ℝ] RealFourSpace => M.det) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have : (fun M : RealFourSpace →L[ℝ] RealFourSpace => M.det) = fun M => ∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (EuclideanSpace.proj (σ i) ∘L
        ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1)) M := by
    funext M
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
  rw [this]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ContinuousLinearMap.contDiff _)

theorem contDiffOn_inv_abs_det : ContDiffOn ℝ ∞ (fun M : RealFourSpace →L[ℝ] RealFourSpace => |M.det|⁻¹) {M | M.det ≠ 0} := by
  intro M hM
  have hM' : M.det ≠ 0 := hM
  have h1 : ContDiffAt ℝ ∞ (fun N : RealFourSpace →L[ℝ] RealFourSpace => |N.det|) M :=
    (contDiffAt_abs (n := ⊤) hM').comp M (contDiff_det.contDiffAt)
  exact (h1.inv (abs_ne_zero.2 hM')).contDiffWithinAt

theorem det_ne_zero_of_isInvertible {M : RealFourSpace →L[ℝ] RealFourSpace} (h : M.IsInvertible) : M.det ≠ 0 := by
  obtain ⟨A, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

section
variable {ι E W W' W'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [NormedSpace ℝ W''] [FiniteDimensional ℝ W'']
  {l : Ultrafilter ι} {U : Set E}

theorem tendstoSmoothLocally_congr [Fact TendstoSmoothLocallyClosureProperties] {f g : ι → E → W} {f' g' : E → W} (h : TendstoSmoothLocally (l : Filter ι) U f f')
    (he : EqOn g' f' U) (hl : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), EqOn (g n) (f n) (ball x ρ)) :
    TendstoSmoothLocally (l : Filter ι) U g g' :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι E W ℝ ℝ l U).1 f g f' g' h he hl

theorem tendstoSmoothLocally_const [Fact TendstoSmoothLocallyClosureProperties] (f' : E → W) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f' U) :
    TendstoSmoothLocally (l : Filter ι) U (fun _ => f') f' :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι E W ℝ ℝ l U).2.1 f' hU hf

theorem tendstoSmoothLocally_const_of_tendsto [Fact TendstoSmoothLocallyClosureProperties] (c : ι → W) (c' : W) (hU : IsOpen U) (hc : Tendsto c l (𝓝 c')) :
    TendstoSmoothLocally (l : Filter ι) U (fun n _ => c n) fun _ => c' :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι E W ℝ ℝ l U).2.2.1 c c' hU hc

theorem tendstoSmoothLocally_bilinear [Fact TendstoSmoothLocallyClosureProperties] {f : ι → E → W} {f' : E → W} {g : ι → E → W'} {g' : E → W'}
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (hg : TendstoSmoothLocally (l : Filter ι) U g g') (β : W →L[ℝ] W' →L[ℝ] W'') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => β (f n x) (g n x)) fun x => β (f' x) (g' x) :=
  (((Fact.out : TendstoSmoothLocallyClosureProperties) ι E W W' W'' l U).2.2.2.1 f f' g g' hf hg).2 β

theorem tendstoSmoothLocally_add [Fact TendstoSmoothLocallyClosureProperties] {f g : ι → E → W} {f' g' : E → W} (hf : TendstoSmoothLocally (l : Filter ι) U f f')
    (hg : TendstoSmoothLocally (l : Filter ι) U g g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => f n x + g n x) fun x => f' x + g' x :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι E W ℝ ℝ l U).2.2.2.2.1 f g f' g' hf hg

theorem tendstoSmoothLocally_comp [Fact TendstoSmoothLocallyClosureProperties] {f : ι → E → W} {f' : E → W} {O : Set W} {φ : ι → W → W'} {φ' : W → W'}
    (hf : TendstoSmoothLocally (l : Filter ι) U f f') (hφ : TendstoSmoothLocally (l : Filter ι) O φ φ') (hm : MapsTo f' U O) :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => φ n (f n x)) fun x => φ' (f' x) :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι E W W' ℝ l U).2.2.2.2.2.1 f f' O φ φ' hf hφ hm

theorem tendstoUniformlyOn_and_eventually_contDiffOn [Fact TendstoSmoothLocallyProperties] {f : ι → E → W} {f' : E → W} (h : TendstoSmoothLocally (l : Filter ι) U f f') {K : Set E}
    (hK : K ⊆ U) (hKc : IsCompact K) : TendstoUniformlyOn f f' l K ∧
      ∀ᶠ n in (l : Filter ι), ∃ O, IsOpen O ∧ K ⊆ O ∧ ContDiffOn ℝ ∞ (f n) O :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι E W U f f').1 l h).2.2.2.1 K hK hKc

theorem tendstoSmoothLocally_mono [Fact TendstoSmoothLocallyProperties] {f : ι → E → W} {f' : E → W} (h : TendstoSmoothLocally (l : Filter ι) U f f') {U' : Set E}
    (hU : U' ⊆ U) (ho : IsOpen U') : TendstoSmoothLocally (l : Filter ι) U' f f' :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι E W U f f').1 l h).2.2.2.2 U' hU ho
end

theorem integral_eq_of_frame_eq {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}
    (G G' : OrthonormalFrameMetric 𝒜) (h : G.frame = G'.frame) (f : 𝒜.LocalFamily ℝ) : G.integral f = G'.integral f := by
  unfold OrthonormalFrameMetric.integral OrthonormalFrameMetric.frameVolumeMeasure; rw [h]

section
variable {ι : Type} {l : Ultrafilter ι}

theorem tendstoSmoothLocally_volumeDensity [Fact TendstoSmoothLocallyClosureProperties] {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame} (he : TendstoSmoothLocally (l : Filter ι) U e e')
    (he' : e'.IsSmoothOn U) : TendstoSmoothLocally (l : Filter ι) U (fun n => (e n).volumeDensity) e'.volumeDensity := by
  have hO : IsOpen {M : RealFourSpace →L[ℝ] RealFourSpace | M.det ≠ 0} :=
    isOpen_ne_fun ContinuousLinearMap.continuous_det continuous_const
  have hφ := tendstoSmoothLocally_const (l := l) (U := {M : RealFourSpace →L[ℝ] RealFourSpace | M.det ≠ 0}) (fun M : RealFourSpace →L[ℝ] RealFourSpace => |M.det|⁻¹) hO
    contDiffOn_inv_abs_det
  exact tendstoSmoothLocally_comp (f := e) (f' := e') (φ := fun _ (M : RealFourSpace →L[ℝ] RealFourSpace) => |M.det|⁻¹) he hφ fun x hx => show (e' x).det ≠ 0 from det_ne_zero_of_isInvertible (he'.isInvertible x hx)

theorem tendstoSmoothLocally_rescalingMap [Fact TendstoSmoothLocallyClosureProperties] {e : ι → Frame} {z : ι → RealFourSpace} {lam : ι → ℝ} {pq : ℍ × ℍ} {x₀ : RealFourSpace}
    {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (hS : ShrinkingAffineChart (l : Filter ι) z lam (fun n => frameLeftRightMulConj (e n) (z n) pq) x₀ L₀) :
    TendstoSmoothLocally (l : Filter ι) univ (fun n y => rescalingMap (e n) (z n) (lam n) pq y) fun _ => x₀ := by
  have hc := tendstoSmoothLocally_const_of_tendsto (l := l) (U := (univ : Set RealFourSpace)) z x₀ isOpen_univ hS.tendsto_center
  have hd : Tendsto (fun n => lam n • frameLeftRightMulConj (e n) (z n) pq) l (𝓝 0) := by
    simpa using hS.tendsto_scale_zero.smul hS.tendsto_linearPart
  have hD := tendstoSmoothLocally_const_of_tendsto (l := l) (U := (univ : Set RealFourSpace)) (fun n => lam n • frameLeftRightMulConj (e n) (z n) pq) 0 isOpen_univ hd
  have hid := tendstoSmoothLocally_const (l := l) (U := (univ : Set RealFourSpace)) (fun y : RealFourSpace => y) isOpen_univ contDiff_id.contDiffOn
  have hB := tendstoSmoothLocally_bilinear hD hid (ContinuousLinearMap.apply ℝ RealFourSpace : RealFourSpace →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] RealFourSpace).flip
  have := tendstoSmoothLocally_add hc hB
  refine tendstoSmoothLocally_congr this (fun y _ => by simp) fun x _ => ⟨1, one_pos, Eventually.of_forall fun n y _ => ?_⟩
  simp [rescalingMap, frameLeftRightMulConj]

theorem tendstoSmoothLocally_volumeDensity_comp_rescalingMap [Fact TendstoSmoothLocallyClosureProperties] {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame} {z : ι → RealFourSpace} {lam : ι → ℝ}
    {pq : ℍ × ℍ} {x₀ : RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U)
    (hx : x₀ ∈ U) (hS : ShrinkingAffineChart (l : Filter ι) z lam (fun n => frameLeftRightMulConj (e n) (z n) pq) x₀ L₀) :
    TendstoSmoothLocally (l : Filter ι) univ (fun n y => (e n).volumeDensity (rescalingMap (e n) (z n) (lam n) pq y)) fun _ => e'.volumeDensity x₀ :=
  tendstoSmoothLocally_comp (tendstoSmoothLocally_rescalingMap hS) (tendstoSmoothLocally_volumeDensity he he') fun _ _ => hx

theorem integrable_inner_of_integrable_norm_sq {ψ ψ₂ : RealFourSpace → V} (h1 : Continuous ψ) (h2 : Continuous ψ₂)
    (i1 : Integrable fun y => ‖ψ y‖ ^ 2) (i2 : Integrable fun y => ‖ψ₂ y‖ ^ 2) :
    Integrable fun y => ⟪ψ y, ψ₂ y⟫ := by
  refine Integrable.mono' ((i1.add i2).div_const 2) (h1.inner h2).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  have := abs_real_inner_le_norm (ψ y) (ψ₂ y)
  nlinarith [sq_nonneg (‖ψ y‖ - ‖ψ₂ y‖)]

theorem exists_closedBall_eventually_abs_le [Fact TendstoSmoothLocallyProperties] {U : Set RealFourSpace} {f : ι → RealFourSpace → ℝ} {f' : RealFourSpace → ℝ}
    (h : TendstoSmoothLocally (l : Filter ι) U f f') {x₀ : RealFourSpace} (hx : x₀ ∈ U) :
    ∃ τ > 0, closedBall x₀ τ ⊆ U ∧ ∃ C, ∀ᶠ n in (l : Filter ι),
      ContinuousOn (f n) (closedBall x₀ τ) ∧ ∀ y ∈ closedBall x₀ τ, |f n y| ≤ C := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h.isOpen x₀ hx
  have hsub : closedBall x₀ (ε / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hb
  have hK : IsCompact (closedBall x₀ (ε / 2)) := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h.contDiffOn.continuousOn.mono hsub)
  obtain ⟨hu, hO⟩ := tendstoUniformlyOn_and_eventually_contDiffOn h hsub hK
  refine ⟨ε / 2, by linarith, hsub, C + 1, ?_⟩
  filter_upwards [hO, (Metric.tendstoUniformlyOn_iff.1 hu) 1 one_pos] with n ⟨O, _, hKO, hd⟩ hn
  refine ⟨hd.continuousOn.mono hKO, fun y hy => ?_⟩
  have h1 := hC y hy
  have h2 := hn y hy
  rw [Real.norm_eq_abs] at h1
  rw [Real.dist_eq] at h2
  have := abs_sub_abs_le_abs_sub (f n y) (f' y)
  rw [abs_sub_comm] at h2
  linarith
end

end BubbleTreeInnerProductLimit
end MonopoleEquations
