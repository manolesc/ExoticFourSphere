import MonopoleEquations.ConnectionsAndCurvature.IteratedCovariantDerivBilinearBound
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CovariantDerivBilinear
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

theorem divCovariantDeriv_bilinear_eq {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {Γ'' : Connection W''}
    {β : W →L[ℝ] W' →L[ℝ] W''} {u : RealFourSpace → W} {v : RealFourSpace → W'} (he : e.IsSmoothOn U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hΓ' : ContDiffOn ℝ ∞ Γ' U) (hβ : IsParallelBilinear U Γ Γ' Γ'' β)
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) (x : RealFourSpace) (hx : x ∈ U) :
    divCovariantDeriv e Γ'' (fun y => β (u y) (v y)) x = β (divCovariantDeriv e Γ u x) (v x) + β (u x) (divCovariantDeriv e Γ' v x) +
      (2 : ℝ) • ∑ i, β (covariantDerivAlong e Γ i u x) (covariantDerivAlong e Γ' i v x) := by
  have hU := he.isOpen
  have hcu := contDiffOn_covariantDeriv he hΓ hu
  have hcv := contDiffOn_covariantDeriv he hΓ' hv
  have hev : covariantDeriv e Γ'' (fun y => β (u y) (v y)) =ᶠ[𝓝 x]
      fun y => bilinTensorLeft β (covariantDeriv e Γ u y) (v y) + bilinTensorRight β (u y) (covariantDeriv e Γ' v y) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy =>
      covariantDeriv_bilinear_eq hβ hy (differentiableAt_of_contDiffOn hU hu hy) (differentiableAt_of_contDiffOn hU hv hy)
  have key : ∀ i, covariantDerivAlong e (Γ''.cotangentTensor e) i (covariantDeriv e Γ'' (fun y => β (u y) (v y))) x =
      (bilinTensorLeft β (covariantDerivAlong e (Γ.cotangentTensor e) i (covariantDeriv e Γ u) x) (v x) + bilinTensorLeft β (covariantDeriv e Γ u x) (covariantDerivAlong e Γ' i v x)) +
      (bilinTensorRight β (covariantDerivAlong e Γ i u x) (covariantDeriv e Γ' v x) + bilinTensorRight β (u x) (covariantDerivAlong e (Γ'.cotangentTensor e) i (covariantDeriv e Γ' v) x)) := by
    intro i
    rw [(covariantDerivAlong_congr hev i).eq_of_nhds,
      covariantDerivAlong_add (differentiableAt_bilinear_apply (bilinTensorLeft β) (differentiableAt_of_contDiffOn hU hcu hx) (differentiableAt_of_contDiffOn hU hv hx))
        (differentiableAt_bilinear_apply (bilinTensorRight β) (differentiableAt_of_contDiffOn hU hu hx) (differentiableAt_of_contDiffOn hU hcv hx)),
      covariantDerivAlong_bilinear_eq (isParallelBilinear_bilinTensorLeft hβ) hx (differentiableAt_of_contDiffOn hU hcu hx) (differentiableAt_of_contDiffOn hU hv hx),
      covariantDerivAlong_bilinear_eq (isParallelBilinear_bilinTensorRight hβ) hx (differentiableAt_of_contDiffOn hU hu hx) (differentiableAt_of_contDiffOn hU hcv hx)]
  have h1 : divCovariantDeriv e Γ'' (fun y => β (u y) (v y)) x =
      ∑ i, covariantDerivAlong e (Γ''.cotangentTensor e) i (covariantDeriv e Γ'' (fun y => β (u y) (v y))) x i := rfl
  have h2 : divCovariantDeriv e Γ u x = ∑ i, covariantDerivAlong e (Γ.cotangentTensor e) i (covariantDeriv e Γ u) x i := rfl
  have h3 : divCovariantDeriv e Γ' v x = ∑ i, covariantDerivAlong e (Γ'.cotangentTensor e) i (covariantDeriv e Γ' v) x i := rfl
  rw [h1, h2, h3]
  simp only [key, PiLp.add_apply, bilinTensorLeft_apply, bilinTensorRight_apply, covariantDeriv_apply, map_sum, sum_apply,
    Finset.sum_add_distrib, two_smul, Finset.smul_sum]
  abel

end CovariantDerivBilinear
open CovariantDerivBilinear

theorem bilinearProductRule [Fact CotangentTensorPowRebracketing] [Fact ParallelMapProperties] : BilinearProductRule where
  covariantDerivAlong_bilinear := fun hβ x hx hu hv i => covariantDerivAlong_bilinear_eq hβ hx hu hv i
  norm_iteratedCovariantDerivTensor_bilinear_le := fun k => ⟨2 ^ k, by positivity, by
    intro W W' W'' _ _ _ _ _ _ e U Γ Γ' Γ'' β u v he hΓ hΓ' hβ hu hv x hx
    exact (forall_iteratedCovariantDerivBilinearBound (Fact.out : CotangentTensorPowRebracketing) (Fact.out : ParallelMapProperties) k he hΓ hΓ' hβ hu hv).2 x hx⟩
  traceSecondCovariantDeriv_bilinear := fun he hΓ hΓ' hβ hu hv x hx => divCovariantDeriv_bilinear_eq he hΓ hΓ' hβ hu hv x hx

instance instFactBilinearProductRule [Fact CotangentTensorPowRebracketing] [Fact ParallelMapProperties] :
    Fact BilinearProductRule := ⟨bilinearProductRule⟩

end MonopoleEquations
