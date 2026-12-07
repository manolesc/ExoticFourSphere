import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace SphereFormExactness

theorem antisymmetrize_apply (B : CotangentTensor (CotangentTensor ℝ)) (i j : Fin 4) : antisymmetrize ℝ B i j = B i j - B j i := by
  simp [antisymmetrize, cotangentTensorEntry]

theorem antisymmetrize_covariantDeriv_covariantDeriv_eq_zero (hR : CurvatureIdentities) {e : Frame} {U : Set RealFourSpace} {u : RealFourSpace → ℝ} (he : e.IsSmoothOn U)
    (hu : ContDiffOn ℝ ∞ u U) {x : RealFourSpace} (hx : x ∈ U) :
    antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (covariantDeriv e 0 u) x) = 0 := by
  have h := hR.secondCovariantDeriv_sub_swap_eq_curvature (Γ := (0 : Connection ℝ)) he contDiffOn_const hu x hx
  have hc : ∀ i j, curvature e (0 : Connection ℝ) x i j = 0 := by
    intro i j
    simp [curvature, Frame.directionalDeriv]
  ext i j
  have := h i j
  rw [hc] at this
  rw [antisymmetrize_apply]
  simpa [iteratedCovariantDerivTwo] using this

theorem antisymmetrize_cotangentTensorMap (O : RealFourSpace →L[ℝ] RealFourSpace) (B : CotangentTensor (CotangentTensor ℝ)) :
    antisymmetrize ℝ (pullbackTensorMap O (pullbackTensorMap O 1) B) = pullbackTensorMap O (pullbackTensorMap O 1) (antisymmetrize ℝ B) := by
  ext i j
  simp only [antisymmetrize_apply]
  simp [pullbackTensorMap, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem isParallel_one_pullback_zero {e : Frame} {U : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} :
    IsParallel e U ((0 : Connection ℝ).pullback ψ O) (0 : Connection ℝ) (fun _ => (1 : ℝ →L[ℝ] ℝ)) := by
  refine ⟨contDiffOn_const, fun x _ i => ?_⟩
  simp [Connection.pullback, Frame.directionalDeriv]

theorem covariantDeriv_comp_of_isLocalIsometry (hC : NaturalUnderLocalIsometry) {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} (hI : e.IsLocalIsometry U e' U' ψ O) {g : RealFourSpace → ℝ} (hg : ContDiffOn ℝ ∞ g U')
    {x : RealFourSpace} (hx : x ∈ U) :
    covariantDeriv e 0 (fun y => g (ψ y)) x = pullbackTensorMap (O x) 1 (covariantDeriv e' 0 g (ψ x)) :=
  (hC.covariantDeriv_eq_of_isParallel (κ := fun _ => (1 : ℝ →L[ℝ] ℝ)) (Γ := 0) (Γ' := 0) (u := fun y => g (ψ y)) (u' := g)
    hI isParallel_one_pullback_zero contDiffOn_const hg (fun _ _ => rfl) x hx).1

theorem covariantDeriv_cotangentTensorMap_comp_of_isLocalIsometry (hC : NaturalUnderLocalIsometry) {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} (hI : e.IsLocalIsometry U e' U' ψ O) {β : RealFourSpace → CotangentTensor ℝ}
    (hβ : ContDiffOn ℝ ∞ β U') {x : RealFourSpace} (hx : x ∈ U) :
    covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => pullbackTensorMap (O y) (1 : ℝ →L[ℝ] ℝ) (β (ψ y))) x =
      pullbackTensorMap (O x) (pullbackTensorMap (O x) (1 : ℝ →L[ℝ] ℝ)) (covariantDeriv e' (Connection.cotangentTensor 0 e') β (ψ x)) := by
  have hp := (hC.isParallel_cotangentTensorMap (Γ := (0 : Connection ℝ)) (Γ' := (0 : Connection ℝ)) hI isParallel_one_pullback_zero).1
  exact (hC.covariantDeriv_eq_of_isParallel hI hp (contDiffOn_cotangentTensor hI.target_smoothOn contDiffOn_const) hβ (fun _ _ => rfl) x hx).1

theorem fderiv_eq_zero_of_covariantDeriv_eq_zero {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {u : RealFourSpace → ℝ} {x : RealFourSpace}
    (hx : x ∈ U) (h : covariantDeriv e 0 u x = 0) : fderiv ℝ u x = 0 := by
  ext1 v
  rw [← he.frame_apply_coframe hx v, Frame.apply_eq_sum_basisVector, map_sum]
  simp only [map_smul, zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  have h1 : covariantDeriv e 0 u x i = 0 := by rw [h]; rfl
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv] at h1
  simp [h1]

theorem contDiffOn_cotangentTensorMap {U : Set RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {β : RealFourSpace → CotangentTensor ℝ}
    (hO : ContDiffOn ℝ ∞ O U) (hβ : ContDiffOn ℝ ∞ β U) :
    ContDiffOn ℝ ∞ (fun y => pullbackTensorMap (O y) (1 : ℝ →L[ℝ] ℝ) (β y)) U := by
  have h : ContDiffOn ℝ ∞ (fun y => pullbackTensorMap (O y) (1 : ℝ →L[ℝ] ℝ)) U := by
    unfold pullbackTensorMap
    exact contDiffOn_piLpCLM fun i => ContDiffOn.sum fun j _ =>
      (contDiffOn_piLp_iff.1 (hO.clm_apply (contDiffOn_const (c := EuclideanSpace.single i 1))) j).smul
        contDiffOn_const
  exact h.clm_apply hβ

theorem covariantDeriv_sub {e : Frame} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {Γ : Connection W}
    {u v : RealFourSpace → W} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    covariantDeriv e Γ (fun y => u y - v y) x = covariantDeriv e Γ u x - covariantDeriv e Γ v x := by
  ext i
  simp [covariantDeriv, covariantDerivAlong_sub hu hv]

theorem covariantDeriv_add {e : Frame} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {Γ : Connection W}
    {u v : RealFourSpace → W} {x : RealFourSpace} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    covariantDeriv e Γ (fun y => u y + v y) x = covariantDeriv e Γ u x + covariantDeriv e Γ v x := by
  ext i
  simp [covariantDeriv, covariantDerivAlong_add hu hv]

theorem contDiff_mul_of_eventuallyEq_zero {c h : RealFourSpace → ℝ} (hc : ContDiff ℝ ∞ c) (hh : ContDiffOn ℝ ∞ h {0}ᶜ)
    (h0 : c =ᶠ[𝓝 0] 0) : ContDiff ℝ ∞ (fun y => c y * h y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    have : (fun y => c y * h y) =ᶠ[𝓝 0] fun _ => 0 := h0.mono fun z hz => by simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact hc.contDiffAt.mul (hh.contDiffAt (isOpen_compl_singleton.mem_nhds hy))

end SphereFormExactness
end MonopoleEquations
