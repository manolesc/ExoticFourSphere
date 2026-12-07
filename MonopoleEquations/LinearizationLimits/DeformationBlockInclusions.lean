import MonopoleEquations.LinearizationLimits.WordSpanProjectorThickening
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationBlockInclusions
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def spinorInclusion : V →L[ℝ] DeformationDomainFiber r s V := orthogonalSumProd (ContinuousLinearMap.id ℝ V) 0
def scalarInclusion : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V := orthogonalSumProd 0 (orthogonalSumProd (ContinuousLinearMap.id ℝ _) 0)
def selfDualSummandInclusion : SelfDualTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] DeformationDomainFiber r s V := orthogonalSumProd 0 (orthogonalSumProd 0 (ContinuousLinearMap.id ℝ _))
def scalarProjection : DeformationDomainFiber r s V →L[ℝ] InfinitesimalGaugeAlgebra r s := orthogonalSumFst _ _ ∘L orthogonalSumSnd _ _

@[simp] theorem spinorInclusion_apply (v : V) : (spinorInclusion v : DeformationDomainFiber r s V) = orthogonalSumMk v 0 := rfl
@[simp] theorem scalarInclusion_apply (ξ : InfinitesimalGaugeAlgebra r s) : (scalarInclusion ξ : DeformationDomainFiber r s V) = orthogonalSumMk 0 (orthogonalSumMk ξ 0) := rfl
@[simp] theorem selfDualInclusion_apply (η : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : (selfDualSummandInclusion η : DeformationDomainFiber r s V) = orthogonalSumMk 0 (orthogonalSumMk 0 η) := rfl
@[simp] theorem scalarProjection_apply (u : DeformationDomainFiber r s V) : scalarProjection u = u.snd.fst := rfl
@[simp] theorem orthogonalSumMk_fst {W W' : Type} (u : W) (v : W') : (orthogonalSumMk u v).fst = u := rfl
@[simp] theorem orthogonalSumMk_snd {W W' : Type} (u : W) (v : W') : (orthogonalSumMk u v).snd = v := rfl
theorem orthogonalSumMk_add_orthogonalSumMk {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] (a b : W) (c d : W') :
    orthogonalSumMk a c + orthogonalSumMk b d = orthogonalSumMk (a + b) (c + d) := rfl
theorem smul_orthogonalSumMk {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] [NormedSpace ℝ W]
    [NormedSpace ℝ W'] (t : ℝ) (a : W) (c : W') : t • orthogonalSumMk a c = orthogonalSumMk (t • a) (t • c) := rfl
theorem orthogonalSumMk_zero_zero {W W' : Type} [NormedAddCommGroup W] [NormedAddCommGroup W'] :
    orthogonalSumMk (0 : W) (0 : W') = 0 := rfl
theorem orthogonalSumMk_fst_snd {W W' : Type} (u : OrthogonalSum W W') : orthogonalSumMk u.fst u.snd = u := rfl
theorem inner_scalarInclusion (ξ η : InfinitesimalGaugeAlgebra r s) : ⟪(scalarInclusion ξ : DeformationDomainFiber r s V), scalarInclusion η⟫ = ⟪ξ, η⟫ := by
  have hm : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (a b : W) (c d : W'),
      ⟪orthogonalSumMk a c, orthogonalSumMk b d⟫ = ⟪a, b⟫ + ⟪c, d⟫ :=
    fun _ _ _ _ => WithLp.prod_inner_apply _ _
  simp [hm]
theorem couplingScale_one (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.couplingScale (1 : GaugeFactor r s → ℝ) ξ = ξ := by
  ext α; simp [InfinitesimalGaugeAlgebra.couplingScale]

section
variable (p : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V)
def scalarBlock : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s := scalarProjection ∘L p ∘L (scalarInclusion : InfinitesimalGaugeAlgebra r s →L[ℝ] DeformationDomainFiber r s V)
theorem scalarBlock_apply (ξ : InfinitesimalGaugeAlgebra r s) : scalarBlock p ξ = (p (orthogonalSumMk 0 (orthogonalSumMk ξ 0))).snd.fst := rfl

variable {p}
theorem apply_scalarInclusion_eq_scalarInclusion_scalarBlock (hf : ∀ u, p (orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.couplingScale 1 u.snd.fst) 0)) = orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.couplingScale 1 (p u).snd.fst) 0))
    (ξ : InfinitesimalGaugeAlgebra r s) : p (scalarInclusion ξ) = scalarInclusion (scalarBlock p ξ) := by
  have h := hf (orthogonalSumMk 0 (orthogonalSumMk ξ 0))
  simp only [orthogonalSumMk_snd, orthogonalSumMk_fst, couplingScale_one] at h
  simpa [scalarBlock_apply] using h

theorem scalarBlock_mul_self_of_mul_self (hidem : p * p = p)
    (hf : ∀ u, p (orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.couplingScale 1 u.snd.fst) 0)) = orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.couplingScale 1 (p u).snd.fst) 0)) :
    scalarBlock p * scalarBlock p = scalarBlock p := by
  ext1 ξ
  have h2 : p (p (scalarInclusion ξ)) = p (scalarInclusion ξ) := by
    have := congrArg (fun T : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V => T (scalarInclusion ξ)) hidem
    simpa using this
  rw [ContinuousLinearMap.mul_apply]
  show scalarProjection (p (scalarInclusion (scalarBlock p ξ))) = scalarProjection (p (scalarInclusion ξ))
  rw [← apply_scalarInclusion_eq_scalarInclusion_scalarBlock hf ξ, h2]

theorem inner_scalarBlock_comm_of_symmetric (hsym : ∀ u v, ⟪p u, v⟫ = ⟪u, p v⟫)
    (hf : ∀ u, p (orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.couplingScale 1 u.snd.fst) 0)) = orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.couplingScale 1 (p u).snd.fst) 0))
    (ξ η : InfinitesimalGaugeAlgebra r s) : ⟪scalarBlock p ξ, η⟫ = ⟪ξ, scalarBlock p η⟫ := by
  rw [← inner_scalarInclusion (V := V), ← apply_scalarInclusion_eq_scalarInclusion_scalarBlock hf, hsym, apply_scalarInclusion_eq_scalarInclusion_scalarBlock hf, inner_scalarInclusion]

theorem scalarBlock_mul_couplingScale_comm (hfc : ∀ (c : GaugeFactor r s → ℝ) u, p (orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.couplingScale c u.snd.fst) 0)) =
      orthogonalSumMk 0 (orthogonalSumMk (InfinitesimalGaugeAlgebra.couplingScale c (p u).snd.fst) 0)) (c : GaugeFactor r s → ℝ) :
    scalarBlock p * InfinitesimalGaugeAlgebra.couplingScale c = InfinitesimalGaugeAlgebra.couplingScale c * scalarBlock p := by
  ext1 ξ
  have h := hfc c (orthogonalSumMk 0 (orthogonalSumMk ξ 0))
  simp only [orthogonalSumMk_snd, orthogonalSumMk_fst] at h
  simp only [ContinuousLinearMap.mul_apply, scalarBlock_apply, h, orthogonalSumMk_snd, orthogonalSumMk_fst]

theorem apply_orthogonalSumMk_fst_zero_of_sum_eq_one {n : ℕ} {β : Fin n → V →L[ℝ] V} (hsum : ∑ j, β j = 1)
    (hblk : ∀ j u, p (orthogonalSumMk (β j u.fst) 0) = orthogonalSumMk (β j (p u).fst) 0) (u : DeformationDomainFiber r s V) :
    p (orthogonalSumMk u.fst 0) = orthogonalSumMk (p u).fst 0 := by
  have e : ∀ v : V, v = ∑ j, β j v := fun v => by
    rw [← ContinuousLinearMap.sum_apply, hsum]; rfl
  rw [← spinorInclusion_apply, ← spinorInclusion_apply, e u.fst, e (p u).fst, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by simpa using hblk j u

theorem apply_eq_self_of_forall_basis_eq (h : ∀ α, scalarBlock p (InfinitesimalGaugeAlgebra.basisVector α) = InfinitesimalGaugeAlgebra.basisVector α) (ξ : InfinitesimalGaugeAlgebra r s) : scalarBlock p ξ = ξ := by
  have e := (EuclideanSpace.basisFun (GaugeAlgebraBasisIndex r s) ℝ).toBasis.sum_repr ξ
  rw [← e, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul]
  congr 1
  simpa [InfinitesimalGaugeAlgebra.basisVector] using h α
end

theorem selfDualTensor_eq_sum_single_smul {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (η : SelfDualTensor W) :
    η = ∑ k : Fin 3, WithLp.toLp 2 (fun i => (EuclideanSpace.single k (1 : ℝ) : SelfDualTensor ℝ) i • η k) := by
  ext i
  simp [EuclideanSpace.single_apply]

theorem sum_single_smul_eq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : SelfDualTensor W) (i : Fin 3) :
    ∑ k, (EuclideanSpace.single i (1 : ℝ) : SelfDualTensor ℝ) k • T k = T i := by
  simp [EuclideanSpace.single_apply]

section
variable (P : QuaternionicRepresentation r s V)
theorem domainFiberConnection_scalarInclusion (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) (ξ : InfinitesimalGaugeAlgebra r s) :
    P.domainFiberConnection e A x i (scalarInclusion ξ) = scalarInclusion (adjointConnection A x i ξ) := by
  simp [QuaternionicRepresentation.domainFiberConnection, Connection.orthogonalSum, orthogonalSumProd, orthogonalSumMk, orthogonalSumFst, orthogonalSumSnd]
theorem scalarProjection_domainFiberConnection (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) (u : DeformationDomainFiber r s V) :
    scalarProjection (P.domainFiberConnection e A x i u) = adjointConnection A x i (scalarProjection u) := by
  simp [QuaternionicRepresentation.domainFiberConnection, Connection.orthogonalSum, orthogonalSumProd, orthogonalSumFst, orthogonalSumSnd]
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
theorem positiveFieldCocycle_scalarInclusion (B : LiftedPrincipalBundle P 𝒜) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (ξ : InfinitesimalGaugeAlgebra r s) :
    B.positiveFieldCocycle a b x (scalarInclusion ξ) = scalarInclusion (B.adjointCocycle a b x ξ) := by
  simp [LiftedPrincipalBundle.positiveFieldCocycle, TransitionCocycle.orthogonalSum, orthogonalSumProd, orthogonalSumMk, orthogonalSumFst, orthogonalSumSnd]
theorem positiveFieldCocycle_orthogonalSumMk_zero (B : LiftedPrincipalBundle P 𝒜) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (v : V) :
    B.positiveFieldCocycle a b x (orthogonalSumMk v 0) = orthogonalSumMk (B.positiveActionCocycle a b x v) 0 := by
  simp [LiftedPrincipalBundle.positiveFieldCocycle, TransitionCocycle.orthogonalSum, orthogonalSumProd, orthogonalSumMk, orthogonalSumFst, orthogonalSumSnd]
theorem trivial_isOrthogonalCocycle (𝒜 : FiniteAtlas X) : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle :=
  ⟨fun _ _ => contDiffOn_const, fun _ _ _ _ _ => by simp [TransitionCocycle.trivial], fun _ _ _ => rfl,
    fun _ _ _ _ _ => by simp [TransitionCocycle.trivial]⟩
end

theorem parallel_conj_of_intertwining {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace} (hU : IsOpen U)
    {Γ : Connection W} {Γ' : Connection W'} (L1 : W →L[ℝ] W') (L2 : W' →L[ℝ] W)
    (h1 : ∀ x ∈ U, ∀ i w, L1 (Γ x i w) = Γ' x i (L1 w)) (h2 : ∀ x ∈ U, ∀ i w, Γ x i (L2 w) = L2 (Γ' x i w))
    {κ : RealFourSpace → W →L[ℝ] W} (h : IsParallel e U Γ Γ κ) :
    IsParallel e U Γ' Γ' (fun x => L1 ∘L κ x ∘L L2) := by
  let S : (W →L[ℝ] W) →L[ℝ] (W' →L[ℝ] W') :=
    (ContinuousLinearMap.compL ℝ W' W W' L1) ∘L ((ContinuousLinearMap.compL ℝ W' W W).flip L2)
  have hS : ∀ T, S T = L1 ∘L T ∘L L2 := fun T => rfl
  refine ⟨?_, fun x hx i => ?_⟩
  · have := S.contDiff.comp_contDiffOn h.contDiffOn
    simpa [Function.comp_def, hS] using this
  · have hd : DifferentiableAt ℝ κ x :=
      (h.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hder : fderiv ℝ (fun y => L1 ∘L κ y ∘L L2) x = S ∘L fderiv ℝ κ x := by
      have := (S.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      simpa [Function.comp_def, hS] using this
    have E := h.frameDeriv_add_comp_eq_comp x hx i
    ext w
    have Ew := congrArg (fun T : W →L[ℝ] W => L1 (T (L2 w))) E
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, map_add] at Ew
    simp only [Frame.directionalDeriv, hder, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] at Ew ⊢
    rw [hS, ← h1 x hx i, ← h2 x hx i w]
    simpa using Ew

theorem commute_rho_of_commute_groupAction {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {p : V →L[ℝ] V} (h : ∀ g, p * P.groupAction g = P.groupAction g * p)
    (ξ : InfinitesimalGaugeAlgebra r s) : p * P.infinitesimalAction ξ = P.infinitesimalAction ξ * p := by
  have hd : DifferentiableAt ℝ P.groupAction 1 := (hP.contDiff_groupAction.differentiable (by simp)) 1
  let L := ContinuousLinearMap.compL ℝ V V V p
  let R := (ContinuousLinearMap.compL ℝ V V V).flip p
  have hfun : (fun g => L (P.groupAction g)) = fun g => R (P.groupAction g) := funext fun g => h g
  have hL := L.hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s) hd.hasFDerivAt
  have hR := R.hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s) hd.hasFDerivAt
  have hL' : HasFDerivAt (fun g => L (P.groupAction g)) (L ∘L fderiv ℝ P.groupAction 1) 1 := hL
  have hR' : HasFDerivAt (fun g => L (P.groupAction g)) (R ∘L fderiv ℝ P.groupAction 1) 1 := hfun ▸ hR
  have := congrArg (fun T => T (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (hL'.unique hR')
  simp only [ContinuousLinearMap.mul_def]
  simpa [QuaternionicRepresentation.infinitesimalAction, L, R] using this

end DeformationBlockInclusions
end MonopoleEquations
