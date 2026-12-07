import MonopoleEquations.ThinTubeGluing.TensorChangeOfBasis
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CovariantJetEquivariance

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem iteratedCovariantDerivAlong_cons (e : Frame) (Γ : Connection W) (i : Fin 4) (I : List (Fin 4)) (u : RealFourSpace → W) (y : RealFourSpace) :
    iteratedCovariantDerivAlong e Γ (i :: I) u y = fderiv ℝ (iteratedCovariantDerivAlong e Γ I u) y (e y (EuclideanSpace.single i 1)) +
      Γ y i (iteratedCovariantDerivAlong e Γ I u y) := rfl

theorem contDiffOn_iteratedCovariantDerivAlong {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {u : RealFourSpace → W} (he : e.IsSmoothOn U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U) :
    ∀ I : List (Fin 4), ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I u) U
  | [] => hu
  | i :: I => by
    have ih := contDiffOn_iteratedCovariantDerivAlong he hΓ hu I
    have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (iteratedCovariantDerivAlong e Γ I u) y) U :=
      ih.fderiv_of_isOpen he.isOpen (by simp)
    have h2 : ContDiffOn ℝ ∞ (fun y => e y (EuclideanSpace.single i 1)) U :=
      he.contDiffOn.clm_apply contDiffOn_const
    have h3 : ContDiffOn ℝ ∞ (fun y => Γ y i) U := contDiffOn_pi.1 hΓ i
    have : iteratedCovariantDerivAlong e Γ (i :: I) u = fun y => fderiv ℝ (iteratedCovariantDerivAlong e Γ I u) y (e y (EuclideanSpace.single i 1)) +
      Γ y i (iteratedCovariantDerivAlong e Γ I u y) := rfl
    rw [this]
    exact (h1.clm_apply h2).add (h3.clm_apply ih)

theorem differentiableAt_iteratedCovariantDerivAlong {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {u : RealFourSpace → W} (he : e.IsSmoothOn U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U) (I : List (Fin 4)) {y : RealFourSpace} (hy : y ∈ U) :
    DifferentiableAt ℝ (iteratedCovariantDerivAlong e Γ I u) y :=
  ((contDiffOn_iteratedCovariantDerivAlong he hΓ hu I).contDiffAt (he.isOpen.mem_nhds hy)).differentiableAt (by simp)

theorem iteratedCovariantDerivAlong_eq_tensorChangeOfBasis {ι : Type} [Fintype ι] (e : Frame) (U : Set RealFourSpace) (ψ : RealFourSpace → RealFourSpace) (o : Fin 4 → Fin 4 → ℝ)
    (Γ Γ' : Connection W) (u : RealFourSpace → W) (u' : ι → RealFourSpace → W) (κ : ι → W →L[ℝ] W)
    (hU : IsOpen U) (hmaps : MapsTo ψ U U) (hψ : ∀ y ∈ U, DifferentiableAt ℝ ψ y)
    (hfr : ∀ y ∈ U, ∀ i, fderiv ℝ ψ y (e y (EuclideanSpace.single i 1)) =
      ∑ j, o j i • e (ψ y) (EuclideanSpace.single j 1))
    (hd : ∀ J a, ∀ y ∈ U, DifferentiableAt ℝ (iteratedCovariantDerivAlong e Γ' J (u' a)) y)
    (hΓ : ∀ y ∈ U, ∀ i a w, Γ y i (κ a w) = ∑ j, o j i • κ a (Γ' (ψ y) j w))
    (hu : ∀ y ∈ U, u y = ∑ a, κ a (u' a (ψ y))) :
    ∀ I : List (Fin 4), ∀ y ∈ U, iteratedCovariantDerivAlong e Γ I u y = tensorChangeOfBasis o I (fun J => ∑ a, κ a (iteratedCovariantDerivAlong e Γ' J (u' a) (ψ y)))
  | [], y, hy => hu y hy
  | i :: I, y, hy => by
    have ih := iteratedCovariantDerivAlong_eq_tensorChangeOfBasis e U ψ o Γ Γ' u u' κ hU hmaps hψ hfr hd hΓ hu I
    set G : RealFourSpace → W := fun z => tensorChangeOfBasis o I (fun J => ∑ a, κ a (iteratedCovariantDerivAlong e Γ' J (u' a) (ψ z))) with hG
    have hev : iteratedCovariantDerivAlong e Γ I u =ᶠ[𝓝 y] G :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => ih z hz
    have hdG : HasFDerivAt G (tensorChangeOfBasis o I (fun J => ∑ a, (κ a).comp
        ((fderiv ℝ (iteratedCovariantDerivAlong e Γ' J (u' a)) (ψ y)).comp (fderiv ℝ ψ y)))) y := by
      refine hasFDerivAt_tensorChangeOfBasis o I (fun J z => ∑ a, κ a (iteratedCovariantDerivAlong e Γ' J (u' a) (ψ z))) _ fun J => ?_
      refine HasFDerivAt.fun_sum fun a _ => ?_
      exact (κ a).hasFDerivAt.comp y
        ((hd J a (ψ y) (hmaps hy)).hasFDerivAt.comp y (hψ y hy).hasFDerivAt)
    have h1 : fderiv ℝ (iteratedCovariantDerivAlong e Γ I u) y = fderiv ℝ G y := hev.fderiv_eq
    have h2 : iteratedCovariantDerivAlong e Γ I u y = G y := ih y hy
    have ha := (tensorChangeOfBasis_map o (ContinuousLinearMap.apply ℝ W (e y (EuclideanSpace.single i 1))).toLinearMap I
      (fun J => ∑ a, (κ a).comp ((fderiv ℝ (iteratedCovariantDerivAlong e Γ' J (u' a)) (ψ y)).comp (fderiv ℝ ψ y)))).symm
    have hb := (tensorChangeOfBasis_map o (Γ y i).toLinearMap I (fun J => ∑ a, κ a (iteratedCovariantDerivAlong e Γ' J (u' a) (ψ y)))).symm
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply] at ha hb
    rw [iteratedCovariantDerivAlong_cons, h1, h2, hdG.fderiv, hG]
    simp only []
    rw [ha, hb, ← tensorChangeOfBasis_add, tensorChangeOfBasis_cons]
    simp_rw [← tensorChangeOfBasis_smul]
    rw [← tensorChangeOfBasis_sum]
    congr 1; funext J
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, hfr y hy i, map_sum, map_smul,
      hΓ y hy i, iteratedCovariantDerivAlong_cons, map_add, Finset.smul_sum, Finset.sum_add_distrib]
    simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_comm
end

end CovariantJetEquivariance
end MonopoleEquations
