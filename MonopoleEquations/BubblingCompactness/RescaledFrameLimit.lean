import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledFrameLimit

theorem uniformContDiffBound_const {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (l : Filter ι) {V : Set E} (hV : IsOpen V) (k : ℕ) (c : ι → W) (C : ℝ)
    (hc : ∀ᶠ n in l, ‖c n‖ ≤ C) : UniformContDiffBound l (fun _ => V) k (fun n _ => c n) := by
  refine ⟨max C 0, hc.mono fun n hn => ⟨hV, contDiffOn_const, fun j _ y _ => ?_⟩⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero]; exact hn.trans (le_max_left _ _)
  · rw [iteratedFDeriv_const_of_ne hj.ne']; simp

theorem isInvertible_of_forall_norm_apply_eq (O : RealFourSpace →L[ℝ] RealFourSpace) (hO : ∀ v, ‖O v‖ = ‖v‖) : O.IsInvertible :=
  ⟨(LinearIsometry.toLinearIsometryEquiv ⟨O.toLinearMap, hO⟩ rfl).toContinuousLinearEquiv,
    by ext v; rfl⟩

theorem opNorm_le_one_of_norm_map_eq (O : RealFourSpace →L[ℝ] RealFourSpace) (hO : ∀ v, ‖O v‖ = ‖v‖) : ‖O‖ ≤ 1 :=
  O.opNorm_le_bound zero_le_one fun v => by rw [hO, one_mul]

theorem opNorm_inverse_le_one_of_norm_map_eq (O : RealFourSpace →L[ℝ] RealFourSpace) (hO : ∀ v, ‖O v‖ = ‖v‖) : ‖O.inverse‖ ≤ 1 :=
  O.inverse.opNorm_le_bound zero_le_one fun v => by
    rw [one_mul, ← hO, (isInvertible_of_forall_norm_apply_eq O hO).self_apply_inverse]

section
variable {ι : Type} {l : Ultrafilter ι} {e : ι → Frame} {e' : Frame} {U : Set RealFourSpace} {z : ι → RealFourSpace}
  {z' : RealFourSpace} {lam : ι → ℝ} {O : ι → RealFourSpace →L[ℝ] RealFourSpace}

theorem tendsto_apply_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] (he' : e'.IsSmoothOn U) (hz' : z' ∈ U)
    (hc : TendstoSmoothLocally (l : Filter ι) U e e') {w : ι → RealFourSpace} (hw : Tendsto w (l : Filter ι) (𝓝 z')) :
    Tendsto (fun n => e n (w n)) (l : Filter ι) (𝓝 (e' z')) := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 he'.isOpen z' hz'
  have hK : closedBall z' (δ / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hδU
  have hu := ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) U e e').1 (l : Filter ι) hc).2.2.2.1
    _ hK (isCompact_closedBall _ _)).1
  refine hu.tendsto_comp ((he'.contDiffOn.continuousOn.mono hK).continuousWithinAt (mem_closedBall_self
    (by linarith))) (tendsto_nhdsWithin_iff.2 ⟨hw, hw (closedBall_mem_nhds _ (by linarith))⟩)

theorem tendsto_inverse_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] (he' : e'.IsSmoothOn U) (hz' : z' ∈ U)
    (hc : TendstoSmoothLocally (l : Filter ι) U e e') (hz : Tendsto z (l : Filter ι) (𝓝 z')) :
    Tendsto (fun n => (e n (z n)).inverse) (l : Filter ι) (𝓝 (e' z').inverse) :=
  (((he'.isInvertible z' hz').contDiffAt_map_inverse : ContDiffAt ℝ 0 ContinuousLinearMap.inverse (e' z')
    ).continuousAt.tendsto).comp (tendsto_apply_of_tendstoSmoothLocally he' hz' hc hz)

theorem eventually_isInvertible_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] (he' : e'.IsSmoothOn U) (hz' : z' ∈ U)
    (hc : TendstoSmoothLocally (l : Filter ι) U e e') (hz : Tendsto z (l : Filter ι) (𝓝 z')) :
    ∀ᶠ n in (l : Filter ι), (e n (z n)).IsInvertible :=
  ((tendsto_apply_of_tendstoSmoothLocally he' hz' hc hz).eventually
    (ContinuousLinearEquiv.isOpen.mem_nhds (he'.isInvertible z' hz'))).mono fun _ hn => hn

theorem eventually_blowUp_mem_ball [Fact TendstoSmoothLocallyProperties] (he' : e'.IsSmoothOn U) (hz' : z' ∈ U)
    (hc : TendstoSmoothLocally (l : Filter ι) U e e') (hz : Tendsto z (l : Filter ι) (𝓝 z'))
    (hlam : Tendsto lam (l : Filter ι) (𝓝 0)) (hO : ∀ n v, ‖O n v‖ = ‖v‖) (ρ : ℝ) (hρ : 0 < ρ)
    (R : ℝ) : ∀ᶠ n in (l : Filter ι), ∀ y ∈ ball (0 : RealFourSpace) R,
      z n + lam n • e n (z n) (O n y) ∈ ball z' ρ := by
  have h1 : Tendsto (fun n => ‖z n - z'‖ + |lam n| * (‖e n (z n)‖ * |R|)) (l : Filter ι) (𝓝 0) := by
    have := ((hz.sub_const z').norm).add (hlam.abs.mul ((tendsto_apply_of_tendstoSmoothLocally he' hz' hc hz).norm.mul_const |R|))
    simpa using this
  filter_upwards [h1.eventually (gt_mem_nhds hρ)] with n hn y hy
  rw [mem_ball, dist_eq_norm]
  calc ‖z n + lam n • e n (z n) (O n y) - z'‖ ≤ ‖z n - z'‖ + ‖lam n • e n (z n) (O n y)‖ := by
        rw [show z n + lam n • e n (z n) (O n y) - z' = (z n - z') + lam n • e n (z n) (O n y) by abel]
        exact norm_add_le _ _
    _ ≤ ‖z n - z'‖ + |lam n| * (‖e n (z n)‖ * |R|) := by
        gcongr
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        calc ‖e n (z n) (O n y)‖ ≤ ‖e n (z n)‖ * ‖O n y‖ := (e n (z n)).le_opNorm _
          _ ≤ ‖e n (z n)‖ * |R| := by
            gcongr
            rw [hO]
            exact (mem_ball_zero_iff.1 hy).le.trans (le_abs_self R)
    _ < ρ := hn

theorem tendsto_rescaledFrame_flat [Fact TendstoSmoothLocallyProperties] (he' : e'.IsSmoothOn U) (hz' : z' ∈ U)
    (hc : TendstoSmoothLocally (l : Filter ι) U e e') (hz : Tendsto z (l : Filter ι) (𝓝 z'))
    (hlam : Tendsto lam (l : Filter ι) (𝓝 0)) (hO : ∀ n v, ‖O n v‖ = ‖v‖) (y : RealFourSpace) :
    Tendsto (fun n => (e n (z n) ∘L O n).inverse ∘L e n (z n + lam n • e n (z n) (O n y)) ∘L O n)
      (l : Filter ι) (𝓝 (Frame.flat y)) := by
  have hψ : Tendsto (fun n => z n + lam n • e n (z n) (O n y)) (l : Filter ι) (𝓝 z') := by
    have h0 : Tendsto (fun n => lam n • e n (z n) (O n y)) (l : Filter ι) (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_)
        (by simpa using hlam.abs.mul ((tendsto_apply_of_tendstoSmoothLocally he' hz' hc hz).norm.mul_const ‖y‖))
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
      calc ‖e n (z n) (O n y)‖ ≤ ‖e n (z n)‖ * ‖O n y‖ := (e n (z n)).le_opNorm _
        _ = _ := by rw [hO]
    simpa using hz.add h0
  have hG : Tendsto (fun n => (e n (z n)).inverse ∘L e n (z n + lam n • e n (z n) (O n y)))
      (l : Filter ι) (𝓝 (ContinuousLinearMap.id ℝ RealFourSpace)) := by
    have := ((ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace RealFourSpace).continuous₂.tendsto ((e' z').inverse, e' z')).comp
      ((tendsto_inverse_of_tendstoSmoothLocally he' hz' hc hz).prodMk_nhds (tendsto_apply_of_tendstoSmoothLocally he' hz' hc hψ))
    simpa [Function.comp_def, (he'.isInvertible z' hz').inverse_comp_self] using this
  have heq : ∀ n, (e n (z n) ∘L O n).inverse ∘L e n (z n + lam n • e n (z n) (O n y)) ∘L O n -
      Frame.flat y = (O n).inverse ∘L ((e n (z n)).inverse ∘L e n (z n + lam n • e n (z n) (O n y)) -
        ContinuousLinearMap.id ℝ RealFourSpace) ∘L O n := by
    intro n
    rw [(isInvertible_of_forall_norm_apply_eq (O n) (hO n)).inverse_comp_of_right]
    ext1 v
    simp [Frame.flat, (isInvertible_of_forall_norm_apply_eq (O n) (hO n)).inverse_apply_self]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa using (hG.sub_const (ContinuousLinearMap.id ℝ RealFourSpace)).norm)
  rw [heq]
  calc _ ≤ ‖(O n).inverse‖ * (‖(e n (z n)).inverse ∘L e n (z n + lam n • e n (z n) (O n y)) -
        ContinuousLinearMap.id ℝ RealFourSpace‖ * ‖O n‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖(e n (z n)).inverse ∘L e n (z n + lam n • e n (z n) (O n y)) -
        ContinuousLinearMap.id ℝ RealFourSpace‖ * 1) := by
        gcongr
        exacts [opNorm_inverse_le_one_of_norm_map_eq _ (hO n), opNorm_le_one_of_norm_map_eq _ (hO n)]
    _ = _ := by ring

theorem locallyUniformContDiffBounded_rescaledFrame [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] (he' : e'.IsSmoothOn U) (hz' : z' ∈ U)
    (hc : TendstoSmoothLocally (l : Filter ι) U e e') (hz : Tendsto z (l : Filter ι) (𝓝 z'))
    (hlam : Tendsto lam (l : Filter ι) (𝓝 0)) (hO : ∀ n v, ‖O n v‖ = ‖v‖) :
    LocallyUniformContDiffBounded (l : Filter ι) univ (fun n y =>
      (e n (z n) ∘L O n).inverse ∘L e n (z n + lam n • e n (z n) (O n y)) ∘L O n) := by
  intro x _ k
  refine ⟨1, one_pos, ?_⟩
  obtain ⟨ρ0, hρ0, hUB⟩ := SmoothLocalConvergenceGaugeFields.locallyUniformContDiffBounded_of_tendstoSmoothLocally hc z' hz' (k + 1)
  have hC := (Fact.out : UniformContDiffBoundClosure) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (RealFourSpace →L[ℝ] RealFourSpace) (RealFourSpace →L[ℝ] RealFourSpace) (l : Filter ι)
    (fun _ => ball x 1)
  have hinvb : ∀ᶠ n in (l : Filter ι), ‖(e n (z n) ∘L O n).inverse‖ ≤ ‖(e' z').inverse‖ + 1 := by
    filter_upwards [(tendsto_inverse_of_tendstoSmoothLocally he' hz' hc hz).norm.eventually (gt_mem_nhds (lt_add_one _))]
      with n hn
    rw [(isInvertible_of_forall_norm_apply_eq _ (hO n)).inverse_comp_of_right]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖(O n).inverse‖ * ‖(e n (z n)).inverse‖ ≤ 1 * ‖(e n (z n)).inverse‖ := by
          gcongr; exact opNorm_inverse_le_one_of_norm_map_eq _ (hO n)
      _ ≤ _ := by linarith
  have hLb : ∀ᶠ n in (l : Filter ι), ‖lam n • (e n (z n) ∘L O n)‖ ≤ 1 := by
    have : Tendsto (fun n => |lam n| * ‖e n (z n)‖) (l : Filter ι) (𝓝 0) := by
      simpa using hlam.abs.mul (tendsto_apply_of_tendstoSmoothLocally he' hz' hc hz).norm
    filter_upwards [this.eventually (gt_mem_nhds one_pos)] with n hn
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ |lam n| * ‖e n (z n)‖ := by
          gcongr
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          simpa using mul_le_mul_of_nonneg_left (opNorm_le_one_of_norm_map_eq _ (hO n)) (norm_nonneg (e n (z n)))
      _ ≤ 1 := hn.le
  have hdψ : UniformContDiffBound (l : Filter ι) (fun _ => ball x 1) k
      (fun n => fderiv ℝ (fun y => z n + lam n • e n (z n) (O n y))) := by
    refine hC.1 k (fun n _ => lam n • (e n (z n) ∘L O n)) _ (uniformContDiffBound_const _ isOpen_ball k _ 1 hLb)
      (Eventually.of_forall fun n y _ => ?_)
    have h : HasFDerivAt (fun y => z n + lam n • e n (z n) (O n y)) (lam n • (e n (z n) ∘L O n)) y :=
      ((e n (z n) ∘L O n).hasFDerivAt.const_smul (lam n)).const_add (z n)
    exact h.fderiv
  have hmaps : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (fun y => z n + lam n • e n (z n) (O n y))
      (ball x 1) ∧ MapsTo (fun y => z n + lam n • e n (z n) (O n y)) (ball x 1) (ball z' ρ0) := by
    filter_upwards [eventually_blowUp_mem_ball he' hz' hc hz hlam hO ρ0 hρ0 (‖x‖ + 1)] with n hn
    refine ⟨(by fun_prop : ContDiff ℝ ∞ fun y => z n + lam n • e n (z n) (O n y)).contDiffOn,
      fun y hy => hn y ?_⟩
    rw [mem_ball_zero_iff]
    have := mem_ball_iff_norm.1 hy
    calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
      _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
      _ < ‖x‖ + 1 := by linarith
  have hcomp : UniformContDiffBound (l : Filter ι) (fun _ => ball x 1) (k + 1)
      (fun n y => e n (z n + lam n • e n (z n) (O n y))) :=
    ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (l : Filter ι) (fun _ => ball x 1) k
      (fun n y => z n + lam n • e n (z n) (O n y))).1 (fun _ => ball z' ρ0) e hdψ hmaps hUB
  have hOb : UniformContDiffBound (l : Filter ι) (fun _ => ball x 1) (k + 1) (fun n _ => O n) :=
    uniformContDiffBound_const _ isOpen_ball _ _ 1 (Eventually.of_forall fun n => opNorm_le_one_of_norm_map_eq _ (hO n))
  have hB1 := hC.2.2.2.2.1 (k + 1) (ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace RealFourSpace) _ _ hcomp hOb
  have hI : UniformContDiffBound (l : Filter ι) (fun _ => ball x 1) (k + 1)
      (fun n _ => (e n (z n) ∘L O n).inverse) := uniformContDiffBound_const _ isOpen_ball _ _ _ hinvb
  have hB2 := hC.2.2.2.2.1 (k + 1) (ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace RealFourSpace) _ _ hI hB1
  have hF := hC.1 (k + 1) _ (fun n y =>
      (e n (z n) ∘L O n).inverse ∘L e n (z n + lam n • e n (z n) (O n y)) ∘L O n) hB2
    (Eventually.of_forall fun n y _ => rfl)
  exact hC.2.1 (k + 1) k _ _ hF (Nat.le_succ k)
    (Eventually.of_forall fun _ => ⟨isOpen_ball, subset_rfl⟩)

theorem tendstoSmoothLocally_rescaledFrame_and_mem_ball [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] (he' : e'.IsSmoothOn U) (hz' : z' ∈ U)
    (hc : TendstoSmoothLocally (l : Filter ι) U e e') (hz : Tendsto z (l : Filter ι) (𝓝 z'))
    (hlam : Tendsto lam (l : Filter ι) (𝓝 0)) (hO : ∀ n v, ‖O n v‖ = ‖v‖) :
    TendstoSmoothLocally (l : Filter ι) univ (fun n y => (e n (z n) ∘L O n).inverse ∘L
      e n (z n + lam n • e n (z n) (O n y)) ∘L O n) Frame.flat ∧
    ∀ ρ > 0, ∀ R : ℝ, ∀ᶠ n in (l : Filter ι), (e n (z n)).IsInvertible ∧
      ∀ y ∈ ball (0 : RealFourSpace) R, z n + lam n • e n (z n) (O n y) ∈ ball z' ρ :=
  ⟨SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_of_tendsto isOpen_univ (locallyUniformContDiffBounded_rescaledFrame he' hz' hc hz hlam hO)
      (fun y _ => tendsto_rescaledFrame_flat he' hz' hc hz hlam hO y),
    fun ρ hρ R => (eventually_isInvertible_of_tendstoSmoothLocally he' hz' hc hz).and (eventually_blowUp_mem_ball he' hz' hc hz hlam hO ρ hρ R)⟩

end
end RescaledFrameLimit
end MonopoleEquations
