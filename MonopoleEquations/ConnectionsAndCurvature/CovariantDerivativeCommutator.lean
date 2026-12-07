import MonopoleEquations.ConnectionsAndCurvature.CurvatureIdentities
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CurvatureCommutatorIdentity
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
  {Γ : Connection W} {u : RealFourSpace → W} {x : RealFourSpace}

theorem covariantDerivAlong_covariantDerivAlong (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U)
    (hx : x ∈ U) (i j : Fin 4) :
    covariantDerivAlong e Γ i (covariantDerivAlong e Γ j u) x = e.directionalDeriv i (e.directionalDeriv j u) x + e.directionalDeriv i (fun y => Γ y j) x (u x) +
      Γ x j (e.directionalDeriv i u x) + Γ x i (e.directionalDeriv j u x + Γ x j (u x)) := by
  have h1 : DifferentiableAt ℝ (e.directionalDeriv j u) x := he.differentiableAt (he.contDiffOn_directionalDeriv hu j) hx
  have h2 : DifferentiableAt ℝ (fun y => Γ y j) x := he.differentiableAt (contDiffOn_coeff hΓ j) hx
  have h3 : DifferentiableAt ℝ u x := he.differentiableAt hu hx
  have h4 : DifferentiableAt ℝ (fun y => Γ y j (u y)) x := h2.clm_apply h3
  show e.directionalDeriv i (fun y => e.directionalDeriv j u y + Γ y j (u y)) x + Γ x i (e.directionalDeriv j u x + Γ x j (u x)) = _
  rw [Frame.directionalDeriv_add h1 h4, Frame.directionalDeriv_clm_apply h2 h3]
  abel

theorem secondCovariantDeriv_sub_swap_eq_curvature (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U)
    (hx : x ∈ U) (i j : Fin 4) :
    iteratedCovariantDerivTwo e Γ u x i j - iteratedCovariantDerivTwo e Γ u x j i = curvature e Γ x i j (u x) := by
  have hc : DifferentiableAt ℝ (covariantDeriv e Γ u) x := he.differentiableAt (contDiffOn_covariantDeriv he hΓ hu) hx
  rw [secondCovariantDeriv_apply hc, secondCovariantDeriv_apply hc, covariantDerivAlong_covariantDerivAlong he hΓ hu hx, covariantDerivAlong_covariantDerivAlong he hΓ hu hx]
  have hsum : ∑ k, e.connectionCoeff i j k x • covariantDerivAlong e Γ k u x - ∑ k, e.connectionCoeff j i k x • covariantDerivAlong e Γ k u x =
      ∑ k, e.structureCoeff i j k x • e.directionalDeriv k u x + ∑ k, e.structureCoeff i j k x • Γ x k (u x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_smul, e.connectionCoeff_sub_swap, ← smul_add]; rfl
  have hd : e.directionalDeriv i (e.directionalDeriv j u) x = e.directionalDeriv j (e.directionalDeriv i u) x + ∑ k, e.structureCoeff i j k x • e.directionalDeriv k u x := by
    rw [← he.directionalDeriv_commutator hu hx i j]; abel
  rw [show ∀ a b c d : W, (a - b) - (c - d) = (a - c) - (b - d) from fun _ _ _ _ => by abel, hsum, hd]
  simp only [curvature, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    map_add]
  abel

theorem curvature_antisymm (e : Frame) (Γ : Connection W) (x : RealFourSpace) (i j : Fin 4) :
    curvature e Γ x j i = -curvature e Γ x i j := by
  have : ∑ k, e.structureCoeff j i k x • Γ x k = -∑ k, e.structureCoeff i j k x • Γ x k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e.structureCoeff_swap, neg_smul]
  simp only [curvature, this]
  abel

theorem inner_directionalDeriv_apply_eq_neg_inner (he : e.IsSmoothOn U) (hΓ : Γ.IsMetricOn U) (hx : x ∈ U) (i j : Fin 4) (v w : W) :
    ⟪e.directionalDeriv i (fun y => Γ y j) x v, w⟫ = -⟪v, e.directionalDeriv i (fun y => Γ y j) x w⟫ := by
  have h2 : DifferentiableAt ℝ (fun y => Γ y j) x := he.differentiableAt (contDiffOn_coeff hΓ.contDiffOn j) hx
  have ha : ∀ z : W, e.directionalDeriv i (fun y => Γ y j z) x = e.directionalDeriv i (fun y => Γ y j) x z := fun z => by
    have := Frame.directionalDeriv_clm_apply (e := e) (L := fun y => Γ y j) (f := fun _ => z) h2
      (differentiableAt_const _) i
    simpa using this
  have hev : (fun y => ⟪Γ y j v, w⟫) =ᶠ[𝓝 x] fun y => -⟪v, Γ y j w⟫ :=
    Filter.eventually_of_mem (he.isOpen.mem_nhds hx) fun y hy => hΓ.inner_apply_eq_neg y hy j v w
  have hA : DifferentiableAt ℝ (fun y => Γ y j v) x := h2.clm_apply (differentiableAt_const _)
  have hB : DifferentiableAt ℝ (fun y => Γ y j w) x := h2.clm_apply (differentiableAt_const _)
  have h := Frame.directionalDeriv_congr (e := e) hev i
  rw [Frame.directionalDeriv_neg, Frame.directionalDeriv_inner hA (differentiableAt_const _),
    Frame.directionalDeriv_inner (differentiableAt_const _) hB] at h
  simpa [ha] using h

theorem inner_curvature_apply_eq_neg_inner (he : e.IsSmoothOn U) (hΓ : Γ.IsMetricOn U) (hx : x ∈ U) (i j : Fin 4) (v w : W) :
    ⟪curvature e Γ x i j v, w⟫ = -⟪v, curvature e Γ x i j w⟫ := by
  have s := hΓ.inner_apply_eq_neg x hx
  simp only [curvature, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, inner_directionalDeriv_apply_eq_neg_inner he hΓ hx, s]
  simp only [conj_trivial]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

theorem curvature_add {a : Connection W} (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (ha : ContDiffOn ℝ ∞ a U)
    (hx : x ∈ U) (i j : Fin 4) :
    curvature e (Γ + a) x i j = curvature e Γ x i j + curvature e a x i j +
      (Γ x i * a x j - a x j * Γ x i) - (Γ x j * a x i - a x i * Γ x j) := by
  have dG : ∀ k, DifferentiableAt ℝ (fun y => Γ y k) x := fun k => he.differentiableAt (contDiffOn_coeff hΓ k) hx
  have dA : ∀ k, DifferentiableAt ℝ (fun y => a y k) x := fun k => he.differentiableAt (contDiffOn_coeff ha k) hx
  have h1 : ∀ k l, e.directionalDeriv k (fun y => Γ y l + a y l) x = e.directionalDeriv k (fun y => Γ y l) x + e.directionalDeriv k (fun y => a y l) x :=
    fun k l => Frame.directionalDeriv_add (dG l) (dA l) k
  simp only [curvature, h1, Pi.add_apply, mul_add, add_mul, smul_add, Finset.sum_add_distrib]
  abel

end CurvatureCommutatorIdentity

theorem curvatureIdentities_holds : CurvatureIdentities where
  secondCovariantDeriv_sub_swap_eq_curvature he hΓ hu _ hx i j := CurvatureCommutatorIdentity.secondCovariantDeriv_sub_swap_eq_curvature he hΓ hu hx i j
  curvature_swap e Γ x i j := CurvatureCommutatorIdentity.curvature_antisymm e Γ x i j
  inner_curvature_apply_eq_neg he hΓ _ hx i j v w := CurvatureCommutatorIdentity.inner_curvature_apply_eq_neg_inner he hΓ hx i j v w
  curvature_add he hΓ ha _ hx i j := CurvatureCommutatorIdentity.curvature_add he hΓ ha hx i j

instance instFactCurvatureIdentities : Fact CurvatureIdentities := ⟨curvatureIdentities_holds⟩

end MonopoleEquations
