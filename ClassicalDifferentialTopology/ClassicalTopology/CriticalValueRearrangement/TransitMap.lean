import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.CompleteVectorFieldFlow
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem isOpen_image_of_map_nhds_eq {f : X → Y} {V : Set X} (hV : IsOpen V)
    (h : ∀ p ∈ V, map f (𝓝 p) = 𝓝 (f p)) : IsOpen (f '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  rw [← h p hp]
  exact image_mem_map (hV.mem_nhds hp)

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
def realMfderiv (ν : M → ℝ) (x : M) : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) ν x

lemma realMfderiv_apply (ν : M → ℝ) (x : M) (v : TangentSpace I x) : realMfderiv I ν x v = mfderiv I 𝓘(ℝ, ℝ) ν x v := rfl

variable [IsManifold I ∞ M]

variable (I M) in
structure CompleteVectorField where
  vectorField : (x : M) → TangentSpace I x
  contMDiff_vectorField : ContMDiff I I.tangent ∞ (fun x => (⟨x, vectorField x⟩ : TangentBundle I M))
  exists_isMIntegralCurve : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ vectorField

namespace CompleteVectorField

variable (S : CompleteVectorField I M)

lemma contMDiff_vectorField_one : ContMDiff I I.tangent 1 (fun x => (⟨x, S.vectorField x⟩ : TangentBundle I M)) :=
  S.contMDiff_vectorField.of_le (by norm_cast)

def flowMap (t : ℝ) (x : M) : M := flow S.exists_isMIntegralCurve t x

@[simp] lemma flowMap_zero (x : M) : S.flowMap 0 x = x := flow_zero x

lemma isMIntegralCurve_flowMap (x : M) : IsMIntegralCurve (fun t => S.flowMap t x) S.vectorField := isMIntegralCurve_flow x

lemma hasMFDerivAt_flow (t : ℝ) (x : M) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t => S.flowMap t x) t ((1 : ℝ →L[ℝ] ℝ).smulRight (S.vectorField (S.flowMap t x))) :=
  S.isMIntegralCurve_flowMap x t

def directionalDeriv (ν : M → ℝ) (x : M) : ℝ := realMfderiv I ν x (S.vectorField x)

lemma directionalDeriv_def (ν : M → ℝ) (x : M) : S.directionalDeriv ν x = mfderiv I 𝓘(ℝ, ℝ) ν x (S.vectorField x) := rfl

theorem hasDerivAt_comp_flow {ν : M → ℝ} (hν : MDifferentiable I 𝓘(ℝ, ℝ) ν) (x : M) (t : ℝ) :
    HasDerivAt (fun t => ν (S.flowMap t x)) (S.directionalDeriv ν (S.flowMap t x)) t :=
  hasDerivAt_flow hν x t

section

variable [I.Boundaryless] [T2Space M]

lemma flowMap_add (s t : ℝ) (x : M) : S.flowMap (s + t) x = S.flowMap s (S.flowMap t x) := flow_add S.contMDiff_vectorField_one s t x

end

section

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

lemma contMDiff_uncurry_flow : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => S.flowMap p.1 p.2) :=
  contMDiff_flow_uncurry S.contMDiff_vectorField (by norm_cast)

lemma contMDiff_flow_time (t : ℝ) : ContMDiff I I ∞ (S.flowMap t) := contMDiff_flow S.contMDiff_vectorField (by norm_cast) t

lemma mdifferentiable_flow (t : ℝ) : MDifferentiable I I (S.flowMap t) :=
  (S.contMDiff_flow_time t).mdifferentiable (by simp)

lemma mdifferentiableAt_uncurry_flow (p : ℝ × M) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M => S.flowMap p.1 p.2) p :=
  (S.contMDiff_uncurry_flow p).mdifferentiableAt (by simp)

def flowMapDiffeomorph (t : ℝ) : M ≃ₘ^∞⟮I, I⟯ M := flowDiffeomorph S.exists_isMIntegralCurve S.contMDiff_vectorField (by norm_cast) t

@[simp] lemma flowDiffeomorph_apply (t : ℝ) (x : M) : S.flowMapDiffeomorph t x = S.flowMap t x := rfl

@[simp] lemma flowDiffeomorph_symm_apply (t : ℝ) (x : M) : (S.flowMapDiffeomorph t).symm x = S.flowMap (-t) x := rfl

def mfderivFlowEquiv (t : ℝ) (x : M) : TangentSpace I x ≃L[ℝ] TangentSpace I (S.flowMap t x) :=
  (S.flowMapDiffeomorph t).mfderivToContinuousLinearEquiv (by simp) x

@[simp] lemma coe_mfderivFlowEquiv (t : ℝ) (x : M) : (S.mfderivFlowEquiv t x : TangentSpace I x →L[ℝ] TangentSpace I (S.flowMap t x)) =
    mfderiv I I (S.flowMap t) x := rfl

lemma mfderivFlowEquiv_apply (t : ℝ) (x : M) (v : TangentSpace I x) : S.mfderivFlowEquiv t x v = mfderiv I I (S.flowMap t) x v := rfl

theorem mfderiv_flow_vectorField (t : ℝ) (x : M) : mfderiv I I (S.flowMap t) x (S.vectorField x) = S.vectorField (S.flowMap t x) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) I (S.flowMap t ∘ fun s => S.flowMap s x) 0
      ((mfderiv I I (S.flowMap t) (S.flowMap 0 x)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (S.vectorField (S.flowMap 0 x)))) :=
    (S.mdifferentiable_flow t _).hasMFDerivAt.comp 0 (S.hasMFDerivAt_flow 0 x)
  rw [S.flowMap_zero] at h1
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) I (S.flowMap t ∘ fun s => S.flowMap s x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (S.vectorField (S.flowMap (0 + t) x))) := by
    have h := ((S.isMIntegralCurve_flowMap x).comp_add t) 0
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change S.flowMap t (S.flowMap s x) = S.flowMap (s + t) x
    rw [add_comm, S.flowMap_add]
  have h := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ] TangentSpace I (S.flowMap t (S.flowMap 0 x)) => L (1 : ℝ))
    (hasMFDerivAt_unique h1 h2)
  change mfderiv I I (S.flowMap t) x (((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • S.vectorField x) =
    ((1 : ℝ →L[ℝ] ℝ) (1 : ℝ)) • S.vectorField (S.flowMap (0 + t) x) at h
  rwa [ContinuousLinearMap.one_apply, one_smul, one_smul, zero_add] at h

theorem mfderiv_uncurry_flow (t : ℝ) (x : M) (v : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x)) :
    mfderiv (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M => S.flowMap p.1 p.2) (t, x) v =
      v.1 • S.vectorField (S.flowMap t x) + mfderiv I I (S.flowMap t) x v.2 := by
  rw [mfderiv_prod_eq_add_apply (S.mdifferentiableAt_uncurry_flow (t, x))]
  congr 1
  rw [(S.hasMFDerivAt_flow t x).mfderiv]
  rfl

end

def flowCompInChart (ν : M → ℝ) (x₀ : M) (v : E × ℝ) : ℝ := ν (S.flowMap v.2 ((extChartAt I x₀).symm v.1))

lemma flowCompInChart_apply (ν : M → ℝ) (x₀ : M) (v : E × ℝ) :
    S.flowCompInChart ν x₀ v = ν (S.flowMap v.2 ((extChartAt I x₀).symm v.1)) := rfl

lemma flowCompInChart_of_mem_source (ν : M → ℝ) {x₀ x : M} (hx : x ∈ (extChartAt I x₀).source) (t : ℝ) :
    S.flowCompInChart ν x₀ (extChartAt I x₀ x, t) = ν (S.flowMap t x) := by
  rw [flowCompInChart_apply, (extChartAt I x₀).left_inv hx]

lemma flowCompInChart_self (ν : M → ℝ) (x₀ : M) (t : ℝ) : S.flowCompInChart ν x₀ (extChartAt I x₀ x₀, t) = ν (S.flowMap t x₀) :=
  S.flowCompInChart_of_mem_source ν (mem_extChartAt_source x₀) t

section

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

lemma isInvertible_one_smulRight_of_ne_zero {σ : ℝ} (hσ : σ ≠ 0) : ((1 : ℝ →L[ℝ] ℝ).smulRight σ).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := (1 : ℝ →L[ℝ] ℝ).smulRight σ⁻¹) ?_ ?_
  · apply ContinuousLinearMap.ext_ring; simp [hσ]
  · apply ContinuousLinearMap.ext_ring; simp [hσ]

lemma infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp

lemma contMDiff_comp_flow_swap {ν : M → ℝ} (hν : ContMDiff I 𝓘(ℝ, ℝ) ∞ ν) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : M × ℝ => ν (S.flowMap p.2 p.1)) :=
  hν.comp (S.contMDiff_uncurry_flow.comp (contMDiff_snd.prodMk contMDiff_fst))

lemma contDiffAt_flowCompInChart {ν : M → ℝ} (hν : ContMDiff I 𝓘(ℝ, ℝ) ∞ ν) (x₀ : M) (t₀ : ℝ) :
    ContDiffAt ℝ ∞ (S.flowCompInChart ν x₀) (extChartAt I x₀ x₀, t₀) := by
  have hψ : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (extChartAt I x₀).symm id) (extChartAt I x₀ x₀, t₀) :=
    ((contMDiffOn_extChartAt_symm x₀).contMDiffAt (extChartAt_target_mem_nhds x₀)).prodMap
      contMDiffAt_id
  have h : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      ((fun p : M × ℝ => ν (S.flowMap p.2 p.1)) ∘ Prod.map (extChartAt I x₀).symm id)
      (extChartAt I x₀ x₀, t₀) :=
    (S.contMDiff_comp_flow_swap hν (x₀, t₀)).comp_of_eq hψ (by simp)
  have h' : ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ (S.flowCompInChart ν x₀) (extChartAt I x₀ x₀, t₀) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]; exact h
  exact h'.contDiffAt

lemma fderiv_flowCompInChart_comp_inr {ν : M → ℝ} (hν : ContMDiff I 𝓘(ℝ, ℝ) ∞ ν) (x₀ : M) (t₀ : ℝ) :
    fderiv ℝ (S.flowCompInChart ν x₀) (extChartAt I x₀ x₀, t₀) ∘L ContinuousLinearMap.inr ℝ E ℝ =
      (1 : ℝ →L[ℝ] ℝ).smulRight (S.directionalDeriv ν (S.flowMap t₀ x₀)) := by
  have h1 : HasFDerivAt (fun t : ℝ => S.flowCompInChart ν x₀ (extChartAt I x₀ x₀, t))
      (fderiv ℝ (S.flowCompInChart ν x₀) (extChartAt I x₀ x₀, t₀) ∘L ContinuousLinearMap.inr ℝ E ℝ) t₀ :=
    ((S.contDiffAt_flowCompInChart hν x₀ t₀).differentiableAt (by simp)).hasFDerivAt.comp t₀
      (hasFDerivAt_prodMk_right _ _)
  have h2 : HasFDerivAt (fun t : ℝ => S.flowCompInChart ν x₀ (extChartAt I x₀ x₀, t))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (S.directionalDeriv ν (S.flowMap t₀ x₀))) t₀ := by
    simp only [flowCompInChart_self]
    exact (S.hasDerivAt_comp_flow (hν.mdifferentiable (by simp)) x₀ t₀).hasFDerivAt
  exact h1.unique h2

variable {S} {ν : M → ℝ} {x₀ : M} {t₁ : ℝ}

variable (S) in
structure CrossesZeroTransversally (ν : M → ℝ) (x₀ : M) (t₁ : ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ ν
  apply_flow_eq_zero : ν (S.flowMap t₁ x₀) = 0
  directionalDeriv_ne_zero : S.directionalDeriv ν (S.flowMap t₁ x₀) ≠ 0

namespace CrossesZeroTransversally

lemma isInvertible_fderiv_flowCompInChart_comp_inr (h : S.CrossesZeroTransversally ν x₀ t₁) :
    (fderiv ℝ (S.flowCompInChart ν x₀) (extChartAt I x₀ x₀, t₁) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
  rw [S.fderiv_flowCompInChart_comp_inr h.contMDiff]; exact isInvertible_one_smulRight_of_ne_zero h.directionalDeriv_ne_zero

def implicitFunctionInChart (h : S.CrossesZeroTransversally ν x₀ t₁) : E → ℝ :=
  (S.contDiffAt_flowCompInChart h.contMDiff x₀ t₁).implicitFunction infty_ne_zero h.isInvertible_fderiv_flowCompInChart_comp_inr

def transitTime (h : S.CrossesZeroTransversally ν x₀ t₁) (x : M) : ℝ := h.implicitFunctionInChart (extChartAt I x₀ x)

def transitMap (h : S.CrossesZeroTransversally ν x₀ t₁) (x : M) : M := S.flowMap (h.transitTime x) x

lemma transitMap_def (h : S.CrossesZeroTransversally ν x₀ t₁) (x : M) : h.transitMap x = S.flowMap (h.transitTime x) x := rfl

@[simp] theorem transitTime_self (h : S.CrossesZeroTransversally ν x₀ t₁) : h.transitTime x₀ = t₁ :=
  (S.contDiffAt_flowCompInChart h.contMDiff x₀ t₁).implicitFunction_apply_self infty_ne_zero h.isInvertible_fderiv_flowCompInChart_comp_inr

@[simp] theorem transitMap_self (h : S.CrossesZeroTransversally ν x₀ t₁) : h.transitMap x₀ = S.flowMap t₁ x₀ := by
  rw [transitMap_def, transitTime_self]

end CrossesZeroTransversally

end

section

section

variable {E' : Type*}

def flowBox (σ : E' → M) (p : E' × ℝ) : M := S.flowMap p.2 (σ p.1)

lemma flowBox_apply (σ : E' → M) (p : E' × ℝ) : S.flowBox σ p = S.flowMap p.2 (σ p.1) := rfl

@[simp] lemma flowBox_zero (σ : E' → M) (e : E') : S.flowBox σ (e, 0) = σ e := S.flowMap_zero _

end

end

end CompleteVectorField

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
