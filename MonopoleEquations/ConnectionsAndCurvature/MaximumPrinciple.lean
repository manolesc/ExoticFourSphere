import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
open scoped ContDiff Topology
open Filter SignType
noncomputable section
namespace MonopoleEquations
namespace MaximumPrinciple

theorem fderiv_piLp_apply {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] {ι : Type}
    [Fintype ι] {g : RealFourSpace → PiLp 2 (fun _ : ι => A)} {x : RealFourSpace}
    (hg : DifferentiableAt ℝ g x) (v : RealFourSpace) (i : ι) :
    fderiv ℝ g x v i = fderiv ℝ (fun y => g y i) x v := by
  have h := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => A) i).hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  have : (fun y => g y i) = (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => A) i) ∘ g := rfl
  rw [this, h]; rfl

theorem differentiableAt_basisVector {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) (i : Fin 4) :
    DifferentiableAt ℝ (e.basisVector i) x := by
  have h1 : ContDiffAt ℝ ∞ e x := he.contDiffOn.contDiffAt (he.isOpen.mem_nhds hx)
  have h2 : DifferentiableAt ℝ e x := h1.differentiableAt (by simp)
  exact h2.clm_apply (differentiableAt_const _)

theorem covariantDeriv_zero_apply {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] (e : Frame)
    (f : RealFourSpace → A) (y : RealFourSpace) (k : Fin 4) : covariantDeriv e (0 : Connection A) f y k = fderiv ℝ f y (e.basisVector k y) := by
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv]

theorem hasFDerivAt_fderiv_apply_basisVector {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] {e : Frame}
    {U : Set RealFourSpace} {f : RealFourSpace → A} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) (hf : ContDiffAt ℝ 2 f x)
    (k : Fin 4) : HasFDerivAt (fun y => fderiv ℝ f y (e.basisVector k y))
      ((fderiv ℝ f x).comp (fderiv ℝ (e.basisVector k) x) + (fderiv ℝ (fderiv ℝ f) x).flip (e.basisVector k x)) x := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact h2.hasFDerivAt.clm_apply (differentiableAt_basisVector he hx k).hasFDerivAt

theorem divCovariantDeriv_zero_eq_sum_fderiv {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] {e : Frame} {U : Set RealFourSpace}
    {f : RealFourSpace → A} (he : e.IsSmoothOn U) (x : RealFourSpace) (hx : x ∈ U) (hf : ContDiffAt ℝ 2 f x) :
    divCovariantDeriv e (0 : Connection A) f x = ∑ i, (fderiv ℝ (fderiv ℝ f) x (e.basisVector i x) (e.basisVector i x) +
        fderiv ℝ f x (fderiv ℝ (e.basisVector i) x (e.basisVector i x) - ∑ k, e.connectionCoeff i i k x • e.basisVector k x)) := by
  have hcomp : ∀ k, (fun y => covariantDeriv e (0 : Connection A) f y k) = fun y => fderiv ℝ f y (e.basisVector k y) :=
    fun k => funext fun y => covariantDeriv_zero_apply e f y k
  have hg : DifferentiableAt ℝ (covariantDeriv e (0 : Connection A) f) x :=
    (differentiableAt_piLp (𝕜 := ℝ) 2).2 fun k => by
      rw [hcomp k]; exact (hasFDerivAt_fderiv_apply_basisVector he hx hf k).differentiableAt
  rw [divCovariantDeriv, divergence]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : fderiv ℝ (covariantDeriv e (0 : Connection A) f) x (e.basisVector i x) i =
      fderiv ℝ f x (fderiv ℝ (e.basisVector i) x (e.basisVector i x)) +
        fderiv ℝ (fderiv ℝ f) x (e.basisVector i x) (e.basisVector i x) := by
    rw [fderiv_piLp_apply hg, hcomp i, (hasFDerivAt_fderiv_apply_basisVector he hx hf i).fderiv]
    rfl
  simp only [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, PiLp.toLp_apply]
  rw [PiLp.add_apply, h1]
  simp [Connection.cotangentTensor, map_sub, map_sum, map_smul]
  abel

theorem fderiv_fderiv_apply_self_nonpos_of_isLocalMax {f : RealFourSpace → ℝ} {x : RealFourSpace} (hf : ContDiffAt ℝ 2 f x) (h : IsLocalMax f x)
    (v : RealFourSpace) : fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  by_contra hc
  push Not at hc
  set g : ℝ → ℝ := fun t => f (x + t • v) with hgdef
  have hl : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hline : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using hc.tendsto 0
  have hlin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hdg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (fderiv ℝ f (x + t • v) v) t := by
    filter_upwards [hline.eventually hl] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hlin t)
  have hD : deriv g =ᶠ[𝓝 0] fun t => fderiv ℝ f (x + t • v) v := hdg.mono fun t ht => ht.deriv
  have hd0 : deriv g 0 = 0 := by rw [hD.eq_of_nhds]; simp [h.fderiv_eq_zero]
  have hdd : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) v) (fderiv ℝ (fderiv ℝ f) x v v) (0 : ℝ) := by
    have h2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v)) (fderiv ℝ (fderiv ℝ f) x v) 0 :=
      h2.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hlin 0) (by simp)
    simpa using h3.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have hdd' : deriv (deriv g) 0 > 0 := by rw [hD.deriv_eq, hdd.deriv]; exact hc
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos hdd' hd0
  have hmax : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ g 0 := by
    filter_upwards [hline.eventually h] with t ht
    simpa [hgdef] using ht
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 (hs.and (hmax.and hdg))
  have hpos : 0 < ε / 2 := by linarith
  have hmono : StrictMonoOn g (Set.Icc 0 (ε / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (ε / 2)) ?_ ?_
    · intro t ht
      have : dist t 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2]
      exact (hall this).2.2.continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have : dist t 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2]
      have h1 := (hall this).1
      rw [sub_zero, sign_pos ht.1] at h1
      exact sign_eq_one_iff.1 h1
  have hlt : g 0 < g (ε / 2) :=
    hmono ⟨le_refl _, hpos.le⟩ ⟨hpos.le, le_refl _⟩ hpos
  have : dist (ε / 2) 0 < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith
  linarith [(hall this).2.1]

theorem covariantDeriv_eq_zero_and_div_nonpos_of_isLocalMax {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} (he : e.IsSmoothOn U) (x : RealFourSpace) (hx : x ∈ U)
    (hf : ContDiffAt ℝ 2 f x) (h : IsLocalMax f x) :
    covariantDeriv e (0 : Connection ℝ) f x = 0 ∧ divCovariantDeriv e (0 : Connection ℝ) f x ≤ 0 := by
  have h0 : fderiv ℝ f x = 0 := h.fderiv_eq_zero
  refine ⟨?_, ?_⟩
  · ext k
    rw [covariantDeriv_zero_apply, h0]; rfl
  · rw [divCovariantDeriv_zero_eq_sum_fderiv he x hx hf]
    refine Finset.sum_nonpos fun i _ => ?_
    rw [h0]
    simpa using fderiv_fderiv_apply_self_nonpos_of_isLocalMax hf h (e.basisVector i x)

end MaximumPrinciple

theorem localMaxAndSecondDerivInCoordinates : LocalMaxAndSecondDerivInCoordinates where
  covariantDeriv_eq_zero_and_nonpos_of_isLocalMax := fun he x hx hf h => MaximumPrinciple.covariantDeriv_eq_zero_and_div_nonpos_of_isLocalMax he x hx hf h
  traceSecondCovariantDeriv_eq_sum_fderiv := fun he x hx hf => MaximumPrinciple.divCovariantDeriv_zero_eq_sum_fderiv he x hx hf

instance instFactLocalMaxAndSecondDerivInCoordinates : Fact LocalMaxAndSecondDerivInCoordinates := ⟨localMaxAndSecondDerivInCoordinates⟩

end MonopoleEquations
