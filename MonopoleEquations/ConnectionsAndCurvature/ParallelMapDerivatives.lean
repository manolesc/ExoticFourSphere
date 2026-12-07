import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.ConnectionsAndCurvature.CurvatureIdentities
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ParallelBundleMap
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']
  {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {Γ'' : Connection W''} {κ : RealFourSpace → (W →L[ℝ] W')}
  {x : RealFourSpace}

theorem differentiableAt_of_isParallel (hU : IsOpen U) (h : IsParallel e U Γ Γ' κ) (hx : x ∈ U) : DifferentiableAt ℝ κ x :=
  (h.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem directionalDeriv_apply {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {F : RealFourSpace → (A →L[ℝ] B)} (hF : DifferentiableAt ℝ F x) (a : A) (i : Fin 4) :
    e.directionalDeriv i F x a = e.directionalDeriv i (fun y => F y a) x := by
  have := Frame.directionalDeriv_clm_apply (e := e) (i := i) hF (differentiableAt_const a)
  simp only [Frame.directionalDeriv_const, map_zero, add_zero] at this
  exact this.symm

theorem directionalDeriv_piLp_apply {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {ι : Type} [Fintype ι]
    {F : RealFourSpace → (A →L[ℝ] PiLp 2 (fun _ : ι => W'))} (hF : DifferentiableAt ℝ F x) (a : A) (i : Fin 4)
    (j : ι) : e.directionalDeriv i F x a j = e.directionalDeriv i (fun y => F y a j) x := by
  rw [directionalDeriv_apply hF, Frame.directionalDeriv_piLp_apply (hF.clm_apply (differentiableAt_const a))]

theorem covariantDerivAlong_congr_of_eventuallyEq {u v : RealFourSpace → W} (h : u =ᶠ[𝓝 x] v) (i : Fin 4) :
    covariantDerivAlong e Γ i u x = covariantDerivAlong e Γ i v x := by
  unfold covariantDerivAlong
  rw [Frame.directionalDeriv_congr h, h.self_of_nhds]

theorem covariantDerivAlong_comp_eq_of_isParallel (hU : IsOpen U) (h : IsParallel e U Γ Γ' κ) (hx : x ∈ U) {u : RealFourSpace → W}
    (hu : DifferentiableAt ℝ u x) (i : Fin 4) :
    covariantDerivAlong e Γ' i (fun y => κ y (u y)) x = κ x (covariantDerivAlong e Γ i u x) := by
  have h1 := congrArg (fun L => L (u x)) (h.frameDeriv_add_comp_eq_comp x hx i)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] at h1
  unfold covariantDerivAlong
  rw [Frame.directionalDeriv_clm_apply (differentiableAt_of_isParallel hU h hx) hu i, map_add, ← h1]
  abel

theorem cotangentTensorMap_one_eq_piLpCLM (κ : W →L[ℝ] W') : pullbackTensorMap 1 κ = piLpCLM fun j => κ ∘L piLpProj W j := by
  ext w j
  simp

theorem iteratedTensorMap_one_eq_piLpCLM (k : ℕ) (κ : W →L[ℝ] W') : iteratedTensorMap k 1 κ = piLpCLM fun I => κ ∘L piLpProj W I := by
  ext w I
  rw [iteratedTensorMap_one_apply]
  rfl

theorem isParallel_cotangentTensor (hU : IsOpen U) (h : IsParallel e U Γ Γ' κ) :
    IsParallel e U (Γ.cotangentTensor e) (Γ'.cotangentTensor e) (fun x => pullbackTensorMap 1 (κ x)) := by
  have hs : ContDiffOn ℝ ∞ (fun x => pullbackTensorMap 1 (κ x)) U := by
    simp only [cotangentTensorMap_one_eq_piLpCLM]
    exact contDiffOn_piLpCLM fun j => h.contDiffOn.clm_comp contDiffOn_const
  refine ⟨hs, fun x hx i => ?_⟩
  have hF : DifferentiableAt ℝ (fun x => pullbackTensorMap 1 (κ x)) x :=
    (hs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hk := differentiableAt_of_isParallel hU h hx
  ext w j
  have hd : e.directionalDeriv i (fun x => pullbackTensorMap 1 (κ x)) x w j = e.directionalDeriv i κ x (w j) := by
    rw [directionalDeriv_piLp_apply hF, directionalDeriv_apply hk]
    simp only [cotangentTensorMap_one_apply]
  have h1 := congrArg (fun L => L (w j)) (h.frameDeriv_add_comp_eq_comp x hx i)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] at h1
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, PiLp.add_apply, hd,
    Connection.cotangentTensor_apply, cotangentTensorMap_one_apply, map_sub, map_sum, map_smul, ← h1]
  abel

theorem isParallel_cotangentTensorPow (hU : IsOpen U) (h : IsParallel e U Γ Γ' κ) (k : ℕ) :
    IsParallel e U (Γ.cotangentTensorPow e k) (Γ'.cotangentTensorPow e k) (fun x => iteratedTensorMap k 1 (κ x)) := by
  have hs : ContDiffOn ℝ ∞ (fun x => iteratedTensorMap k 1 (κ x)) U := by
    simp only [iteratedTensorMap_one_eq_piLpCLM]
    exact contDiffOn_piLpCLM fun j => h.contDiffOn.clm_comp contDiffOn_const
  refine ⟨hs, fun x hx i => ?_⟩
  have hF : DifferentiableAt ℝ (fun x => iteratedTensorMap k 1 (κ x)) x :=
    (hs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hk := differentiableAt_of_isParallel hU h hx
  ext w I
  have hd : e.directionalDeriv i (fun x => iteratedTensorMap k 1 (κ x)) x w I = e.directionalDeriv i κ x (w I) := by
    rw [directionalDeriv_piLp_apply hF, directionalDeriv_apply hk]
    simp only [iteratedTensorMap_one_apply]
  have h1 := congrArg (fun L => L (w I)) (h.frameDeriv_add_comp_eq_comp x hx i)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] at h1
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, PiLp.add_apply, hd,
    Connection.cotangentTensorPow_apply, iteratedTensorMap_one_apply, map_sub, map_sum, map_smul, ← h1]
  abel

end ParallelBundleMap
end MonopoleEquations
