import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.InnerProductDualEquiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

open scoped InnerProductSpace Topology
open Set Filter MeasureTheory Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {g : E → ℝ} {e : E → F} {V : Set E} {u u₀ : E}

section

variable [CompleteSpace F]

def innerFDeriv (e : E → F) (u : E) : F →L[ℝ] (E →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ E F ℝ).flip (fderiv ℝ e u)).comp
    (toDualContinuousLinearEquiv (E := F) : F →L[ℝ] (F →L[ℝ] ℝ))

lemma innerFDeriv_apply (e : E → F) (u : E) (c : F) :
    innerFDeriv e u c = (toDualContinuousLinearEquiv c : F →L[ℝ] ℝ).comp (fderiv ℝ e u) := rfl

@[simp] lemma innerFDeriv_apply_apply (e : E → F) (u : E) (c : F) (v : E) :
    innerFDeriv e u c v = ⟪c, fderiv ℝ e u v⟫_ℝ := rfl

lemma fderiv_add_inner_comp {g : E → ℝ} {e : E → F} {x : E} (hg : DifferentiableAt ℝ g x)
    (he : DifferentiableAt ℝ e x) (c : F) :
    fderiv ℝ (fun x => g x + ⟪c, e x⟫_ℝ) x = fderiv ℝ g x + innerFDeriv e x c :=
  (hg.hasFDerivAt.add ((toDualContinuousLinearEquiv c : F →L[ℝ] ℝ).hasFDerivAt.comp x he.hasFDerivAt)).fderiv

lemma differentiableAt_fderiv_of_contDiffOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (hV : IsOpen V) (hf : ContDiffOn ℝ 2 f V) (hu : u ∈ V) :
    DifferentiableAt ℝ (fderiv ℝ f) u :=
  ((hf.fderiv_of_isOpen (m := 1) hV (by norm_num)).differentiableOn (by simp)).differentiableAt
    (hV.mem_nhds hu)

lemma differentiableAt_of_contDiffOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (hV : IsOpen V) (hf : ContDiffOn ℝ 2 f V) (hu : u ∈ V) :
    DifferentiableAt ℝ f u :=
  (hf.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hu)

lemma differentiableAt_innerFDeriv (hV : IsOpen V) (he : ContDiffOn ℝ 2 e V) (hu : u ∈ V) :
    DifferentiableAt ℝ (innerFDeriv e) u :=
  show DifferentiableAt ℝ (fun u => ((ContinuousLinearMap.compL ℝ E F ℝ).flip (fderiv ℝ e u)).comp
    (toDualContinuousLinearEquiv (E := F) : F →L[ℝ] (F →L[ℝ] ℝ))) u from
  (((ContinuousLinearMap.compL ℝ E F ℝ).flip).differentiableAt.comp u
    (differentiableAt_fderiv_of_contDiffOn hV he hu)).clm_comp (differentiableAt_const _)

lemma continuousOn_innerFDeriv (hV : IsOpen V) (he : ContDiffOn ℝ 2 e V) : ContinuousOn (innerFDeriv e) V :=
  show ContinuousOn (fun u => ((ContinuousLinearMap.compL ℝ E F ℝ).flip (fderiv ℝ e u)).comp
    (toDualContinuousLinearEquiv (E := F) : F →L[ℝ] (F →L[ℝ] ℝ))) V from
  (((ContinuousLinearMap.compL ℝ E F ℝ).flip).continuous.comp_continuousOn
    (he.continuousOn_fderiv_of_isOpen hV (by norm_num))).clm_comp continuousOn_const

lemma fderiv_fderiv_add_inner_comp (hV : IsOpen V) (hg : ContDiffOn ℝ 2 g V)
    (he : ContDiffOn ℝ 2 e V) (hu : u ∈ V) (c : F) :
    fderiv ℝ (fderiv ℝ (fun x => g x + ⟪c, e x⟫_ℝ)) u =
      fderiv ℝ (fun x => fderiv ℝ g x + innerFDeriv e x c) u := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hV.mem_nhds hu] with x hx
  exact fderiv_add_inner_comp (differentiableAt_of_contDiffOn hV hg hx)
    (differentiableAt_of_contDiffOn hV he hx) c

end

section

variable [CompleteSpace F] (g e) (T : E →L[ℝ] F)

def innerFDerivComp (u : E) : E →L[ℝ] (E →L[ℝ] ℝ) := (innerFDeriv e u).comp T

def heightFDeriv (u : E) (c : F) : E →L[ℝ] ℝ := fderiv ℝ g u + innerFDeriv e u c

def criticalCorrection (u : E) (c : F) : E := -((innerFDerivComp e T u).inverse (heightFDeriv g e u c))

def fderivLeftInverse (u₀ : E) : F →L[ℝ] E := (innerFDerivComp e T u₀).inverse.comp (innerFDeriv e u₀)

def criticalParameterMap (u₀ : E) (a : F) : F :=
  T (criticalCorrection g e T (fderivLeftInverse e T u₀ a) (a - T (fderivLeftInverse e T u₀ a))) + (a - T (fderivLeftInverse e T u₀ a))

end

section

variable [CompleteSpace F] {T : E →L[ℝ] F} {a a' c : F} {z v : E}

lemma innerFDerivComp_apply (u z : E) : innerFDerivComp e T u z = innerFDeriv e u (T z) := rfl

lemma fderivLeftInverse_apply_map (hQ₀ : (innerFDerivComp e T u₀).IsInvertible) (z : E) : fderivLeftInverse e T u₀ (T z) = z :=
  hQ₀.inverse_apply_self z

lemma fderivLeftInverse_apply_add_sub (hQ₀ : (innerFDerivComp e T u₀).IsInvertible) (u : E) (a : F) :
    fderivLeftInverse e T u₀ (T u + (a - T (fderivLeftInverse e T u₀ a))) = u := by
  rw [map_add, map_sub, fderivLeftInverse_apply_map hQ₀, fderivLeftInverse_apply_map hQ₀, sub_self, add_zero]

lemma add_sub_sub_map_fderivLeftInverse (hQ₀ : (innerFDerivComp e T u₀).IsInvertible) (u : E) (a : F) :
    T u + (a - T (fderivLeftInverse e T u₀ a)) - T (fderivLeftInverse e T u₀ (T u + (a - T (fderivLeftInverse e T u₀ a)))) =
      a - T (fderivLeftInverse e T u₀ a) := by
  rw [fderivLeftInverse_apply_add_sub hQ₀, add_sub_cancel_left]

lemma criticalParameterMap_add_smul (hQ₀ : (innerFDerivComp e T u₀).IsInvertible) (a' : F) (v : E) (t : ℝ) :
    criticalParameterMap g e T u₀ (a' + t • T v) =
      T (criticalCorrection g e T (fderivLeftInverse e T u₀ a' + t • v) (a' - T (fderivLeftInverse e T u₀ a'))) + (a' - T (fderivLeftInverse e T u₀ a')) := by
  have h1 : fderivLeftInverse e T u₀ (a' + t • T v) = fderivLeftInverse e T u₀ a' + t • v := by
    rw [map_add, map_smul, fderivLeftInverse_apply_map hQ₀]
  have h2 : a' + t • T v - T (fderivLeftInverse e T u₀ a' + t • v) = a' - T (fderivLeftInverse e T u₀ a') := by
    rw [map_add, map_smul]; abel
  rw [criticalParameterMap, h1, h2]

lemma fderivLeftInverse_eq_criticalCorrection (hQ : (innerFDerivComp e T u).IsInvertible) (hcrit : fderiv ℝ g u + innerFDeriv e u a = 0) :
    fderivLeftInverse e T u₀ a = criticalCorrection g e T u (a - T (fderivLeftInverse e T u₀ a)) := by
  set z := fderivLeftInverse e T u₀ a
  have h1 : innerFDerivComp e T u z = -heightFDeriv g e u (a - T z) := by
    rw [innerFDerivComp_apply, heightFDeriv, map_sub, eq_neg_iff_add_eq_zero, ← hcrit]
    abel
  calc z = (innerFDerivComp e T u).inverse (innerFDerivComp e T u z) := (hQ.inverse_apply_self z).symm
    _ = criticalCorrection g e T u (a - T z) := by rw [h1, map_neg]; rfl

lemma criticalParameterMap_add_sub_eq (hQ₀ : (innerFDerivComp e T u₀).IsInvertible) (hQ : (innerFDerivComp e T u).IsInvertible)
    (hcrit : fderiv ℝ g u + innerFDeriv e u a = 0) :
    criticalParameterMap g e T u₀ (T u + (a - T (fderivLeftInverse e T u₀ a))) = a := by
  rw [criticalParameterMap, add_sub_sub_map_fderivLeftInverse hQ₀, fderivLeftInverse_apply_add_sub hQ₀, ← fderivLeftInverse_eq_criticalCorrection hQ hcrit, add_sub_cancel]

end

section

variable [CompleteSpace E] [CompleteSpace F] {T : E →L[ℝ] F} {a a' c : F} {z v : E}

omit [CompleteSpace E] in
lemma differentiableAt_innerFDerivComp (hV : IsOpen V) (he : ContDiffOn ℝ 2 e V) (hu : u ∈ V) :
    DifferentiableAt ℝ (innerFDerivComp e T) u :=
  show DifferentiableAt ℝ (fun u => (innerFDeriv e u).comp T) u from
    (differentiableAt_innerFDeriv hV he hu).clm_comp (differentiableAt_const T)

omit [CompleteSpace E] in
lemma continuousOn_innerFDerivComp (hV : IsOpen V) (he : ContDiffOn ℝ 2 e V) : ContinuousOn (innerFDerivComp e T) V :=
  show ContinuousOn (fun u => (innerFDeriv e u).comp T) V from
    (continuousOn_innerFDeriv hV he).clm_comp continuousOn_const

omit [CompleteSpace E] in
lemma differentiableAt_heightFDeriv (hV : IsOpen V) (hg : ContDiffOn ℝ 2 g V) (he : ContDiffOn ℝ 2 e V)
    (hu : u ∈ V) (c : F) : DifferentiableAt ℝ (fun x => heightFDeriv g e x c) u :=
  (differentiableAt_fderiv_of_contDiffOn hV hg hu).add
    ((differentiableAt_innerFDeriv hV he hu).clm_apply (differentiableAt_const c))

lemma differentiableAt_inverse_innerFDerivComp (hV : IsOpen V) (he : ContDiffOn ℝ 2 e V) (hu : u ∈ V)
    (hQ : (innerFDerivComp e T u).IsInvertible) : DifferentiableAt ℝ (fun x => (innerFDerivComp e T x).inverse) u :=
  ((hQ.contDiffAt_map_inverse (n := 1)).differentiableAt (by simp)).comp u
    (differentiableAt_innerFDerivComp hV he hu)

lemma differentiableAt_criticalCorrection (hV : IsOpen V) (hg : ContDiffOn ℝ 2 g V) (he : ContDiffOn ℝ 2 e V)
    (hu : u ∈ V) (hQ : (innerFDerivComp e T u).IsInvertible) (c : F) :
    DifferentiableAt ℝ (fun x => criticalCorrection g e T x c) u :=
  ((differentiableAt_inverse_innerFDerivComp hV he hu hQ).clm_apply (differentiableAt_heightFDeriv hV hg he hu c)).neg

lemma isOpen_setOf_isInvertible_innerFDerivComp (hV : IsOpen V) (he : ContDiffOn ℝ 2 e V) :
    IsOpen {u ∈ V | (innerFDerivComp e T u).IsInvertible} := by
  have : {M : E →L[ℝ] (E →L[ℝ] ℝ) | M.IsInvertible} =
      range ((↑) : (E ≃L[ℝ] (E →L[ℝ] ℝ)) → E →L[ℝ] (E →L[ℝ] ℝ)) := by
    ext M; exact Iff.rfl
  have hopen : IsOpen {M : E →L[ℝ] (E →L[ℝ] ℝ) | M.IsInvertible} := by
    rw [this]; exact ContinuousLinearEquiv.isOpen
  exact (continuousOn_innerFDerivComp hV he).isOpen_inter_preimage hV hopen

lemma fderiv_criticalCorrection_apply_eq_zero (hV : IsOpen V) (hg : ContDiffOn ℝ 2 g V) (he : ContDiffOn ℝ 2 e V)
    (hu : u ∈ V) (hQ : (innerFDerivComp e T u).IsInvertible) (ha : T (criticalCorrection g e T u c) + c = a)
    (hv : fderiv ℝ (fderiv ℝ (fun x => g x + ⟪a, e x⟫_ℝ)) u v = 0) :
    fderiv ℝ (fun x => criticalCorrection g e T x c) u v = 0 := by
  set z := criticalCorrection g e T u c
  have hQd := differentiableAt_innerFDerivComp (T := T) hV he hu
  have hLd := differentiableAt_heightFDeriv hV hg he hu c
  have hζd := differentiableAt_criticalCorrection hV hg he hu hQ c
  have hinv : ∀ᶠ x in 𝓝 u, x ∈ V ∧ (innerFDerivComp e T x).IsInvertible :=
    (isOpen_setOf_isInvertible_innerFDerivComp hV he).mem_nhds ⟨hu, hQ⟩
  have hid : (fun x => innerFDerivComp e T x (criticalCorrection g e T x c)) =ᶠ[𝓝 u] fun x => -heightFDeriv g e x c := by
    filter_upwards [hinv] with x hx
    rw [criticalCorrection, map_neg, hx.2.self_apply_inverse]
  have h1 : fderiv ℝ (fun x => innerFDerivComp e T x (criticalCorrection g e T x c)) u = fderiv ℝ (fun x => -heightFDeriv g e x c) u :=
    hid.fderiv_eq
  rw [fderiv_clm_apply hQd hζd, fderiv_fun_neg] at h1
  have hH : fderiv ℝ (fderiv ℝ (fun x => g x + ⟪a, e x⟫_ℝ)) u =
      fderiv ℝ (fun x => heightFDeriv g e x c + innerFDerivComp e T x z) u := by
    rw [fderiv_fderiv_add_inner_comp hV hg he hu]
    congr 1
    ext x w
    simp only [heightFDeriv, innerFDerivComp_apply, ← ha, map_add, ContinuousLinearMap.add_apply]
    ring
  rw [hH, fderiv_fun_add hLd (hQd.clm_apply (differentiableAt_const z)),
    fderiv_clm_apply hQd (differentiableAt_const z), fderiv_const_apply,
    ContinuousLinearMap.comp_zero, zero_add] at hv
  have h2 := congrArg (fun M : E →L[ℝ] (E →L[ℝ] ℝ) => M v) h1
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.neg_apply] at h2 hv
  have h3 : innerFDerivComp e T u (fderiv ℝ (fun x => criticalCorrection g e T x c) u v) = 0 := by
    rw [eq_sub_of_add_eq h2, ← neg_add', hv, neg_zero]
  exact (injective_iff_map_eq_zero _).1 hQ.injective _ h3

omit [CompleteSpace E] in
lemma fderiv_criticalParameterMap_apply_map (hQ₀ : (innerFDerivComp e T u₀).IsInvertible)
    (hΨd : DifferentiableAt ℝ (criticalParameterMap g e T u₀) a')
    (hζd : DifferentiableAt ℝ (fun x => criticalCorrection g e T x (a' - T (fderivLeftInverse e T u₀ a'))) (fderivLeftInverse e T u₀ a'))
    (v : E) :
    fderiv ℝ (criticalParameterMap g e T u₀) a' (T v) =
      T (fderiv ℝ (fun x => criticalCorrection g e T x (a' - T (fderivLeftInverse e T u₀ a'))) (fderivLeftInverse e T u₀ a') v) := by
  set u := fderivLeftInverse e T u₀ a'
  set b := a' - T u
  have hline₁ : HasDerivAt (fun t : ℝ => a' + t • T v) (T v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (T v)).const_add a'
  have hline₂ : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have h1 : HasDerivAt (fun t : ℝ => criticalParameterMap g e T u₀ (a' + t • T v))
      (fderiv ℝ (criticalParameterMap g e T u₀) a' (T v)) 0 :=
    hΨd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline₁ (by simp)
  have h2 : HasDerivAt (fun t : ℝ => T (criticalCorrection g e T (u + t • v) b) + b)
      (T (fderiv ℝ (fun x => criticalCorrection g e T x b) u v)) 0 :=
    ((T : E →L[ℝ] F).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hζd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline₂ (by simp)) rfl).add_const b
  have heq : (fun t : ℝ => criticalParameterMap g e T u₀ (a' + t • T v)) =
      fun t : ℝ => T (criticalCorrection g e T (u + t • v) b) + b :=
    funext fun t => criticalParameterMap_add_smul hQ₀ a' v t
  rw [heq] at h1
  exact h1.unique h2

lemma differentiableAt_criticalParameterMap (hV : IsOpen V) (hg : ContDiffOn ℝ 2 g V) (he : ContDiffOn ℝ 2 e V)
    (hu : fderivLeftInverse e T u₀ a ∈ V) (hQ : (innerFDerivComp e T (fderivLeftInverse e T u₀ a)).IsInvertible) :
    DifferentiableAt ℝ (criticalParameterMap g e T u₀) a := by
  have hS : DifferentiableAt ℝ (fderivLeftInverse e T u₀) a := (fderivLeftInverse e T u₀).differentiableAt
  have hR : DifferentiableAt ℝ (fun x => x - T (fderivLeftInverse e T u₀ x)) a :=
    differentiableAt_id.sub ((T : E →L[ℝ] F).differentiableAt.comp a hS)
  have hinv : DifferentiableAt ℝ (fun x => (innerFDerivComp e T (fderivLeftInverse e T u₀ x)).inverse) a := by
    have := DifferentiableAt.comp (G := (E →L[ℝ] ℝ) →L[ℝ] E) a
      (differentiableAt_inverse_innerFDerivComp hV he hu hQ) hS
    simpa only [Function.comp_def] using this
  have hg' : DifferentiableAt ℝ (fun x => fderiv ℝ g (fderivLeftInverse e T u₀ x)) a := by
    have := (differentiableAt_fderiv_of_contDiffOn hV hg hu).comp a hS
    simpa only [Function.comp_def] using this
  have he' : DifferentiableAt ℝ (fun x => innerFDeriv e (fderivLeftInverse e T u₀ x)) a := by
    have := DifferentiableAt.comp (G := F →L[ℝ] E →L[ℝ] ℝ) a (differentiableAt_innerFDeriv hV he hu) hS
    simpa only [Function.comp_def] using this
  have hL : DifferentiableAt ℝ (fun x => heightFDeriv g e (fderivLeftInverse e T u₀ x) (x - T (fderivLeftInverse e T u₀ x))) a :=
    hg'.add (he'.clm_apply hR)
  have hζ : DifferentiableAt ℝ (fun x => criticalCorrection g e T (fderivLeftInverse e T u₀ x) (x - T (fderivLeftInverse e T u₀ x))) a :=
    (hinv.clm_apply hL).neg
  have hTζ : DifferentiableAt ℝ (fun x => T (criticalCorrection g e T (fderivLeftInverse e T u₀ x) (x - T (fderivLeftInverse e T u₀ x)))) a := by
    have := (T : E →L[ℝ] F).differentiableAt.comp a hζ
    simpa only [Function.comp_def] using this
  exact hTζ.add hR

end

section

variable [CompleteSpace F] [FiniteDimensional ℝ E]

lemma isInvertible_innerFDerivComp_self (hinj : Injective (fderiv ℝ e u₀)) :
    (innerFDerivComp e (fderiv ℝ e u₀) u₀).IsInvertible := by
  set T := fderiv ℝ e u₀
  have hQinj : Injective (innerFDerivComp e T u₀) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have h : innerFDerivComp e T u₀ z z = 0 := by rw [hz]; rfl
    rw [innerFDerivComp_apply, innerFDeriv_apply_apply, real_inner_self_eq_norm_sq] at h
    have hTz : T z = 0 := by simpa using h
    exact (injective_iff_map_eq_zero _).1 hinj z hTz
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans
      (LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ))
  refine ⟨(LinearMap.linearEquivOfInjective (innerFDerivComp e T u₀ : E →ₗ[ℝ] (E →L[ℝ] ℝ)) hQinj
    hdim).toContinuousLinearEquiv, ?_⟩
  ext z w
  rfl

end

section

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma det_eq_zero_of_apply_eq_zero {M : F →L[ℝ] F} {w : F} (hw : w ≠ 0)
    (h : M w = 0) : M.det = 0 := by
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
  exact ⟨w, by simpa using h, hw⟩

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

theorem exists_nhds_ae_forall_isNondegenerate_add_inner_comp (hV : IsOpen V)
    (hg : ContDiffOn ℝ 2 g V) (he : ContDiffOn ℝ 2 e V) (hu₀ : u₀ ∈ V)
    (hinj : Injective (fderiv ℝ e u₀)) :
    ∃ V₁ : Set E, IsOpen V₁ ∧ u₀ ∈ V₁ ∧ V₁ ⊆ V ∧
      ∀ᵐ a ∂μ, ∀ u ∈ V₁, fderiv ℝ (fun x => g x + ⟪a, e x⟫_ℝ) u = 0 →
        IsNondegenerate (fderiv ℝ (fderiv ℝ (fun x => g x + ⟪a, e x⟫_ℝ)) u) := by
  set T := fderiv ℝ e u₀ with hT
  have hQ₀ : (innerFDerivComp e T u₀).IsInvertible := isInvertible_innerFDerivComp_self hinj
  set V₁ : Set E := {u ∈ V | (innerFDerivComp e T u).IsInvertible} with hV₁
  refine ⟨V₁, isOpen_setOf_isInvertible_innerFDerivComp hV he, ⟨hu₀, hQ₀⟩, fun u hu => hu.1, ?_⟩
  set s : Set F := {a | fderivLeftInverse e T u₀ a ∈ V₁ ∧ (fderiv ℝ (criticalParameterMap g e T u₀) a).det = 0} with hs
  have hnull : μ (criticalParameterMap g e T u₀ '' s) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ (criticalParameterMap g e T u₀))
      (fun a ha => (differentiableAt_criticalParameterMap hV hg he ha.1.1 ha.1.2).hasFDerivAt.hasFDerivWithinAt)
      (fun a ha => ha.2)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with a ha u hu hcrit
  by_contra hdeg
  obtain ⟨v, hv, hv0⟩ : ∃ v, (∀ w, fderiv ℝ (fderiv ℝ (fun x => g x + ⟪a, e x⟫_ℝ)) u v w = 0) ∧
      v ≠ 0 := by
    simpa [IsNondegenerate] using hdeg
  have hHv : fderiv ℝ (fderiv ℝ (fun x => g x + ⟪a, e x⟫_ℝ)) u v = 0 :=
    ContinuousLinearMap.ext hv
  have hcrit' : fderiv ℝ g u + innerFDeriv e u a = 0 := by
    rwa [fderiv_add_inner_comp (differentiableAt_of_contDiffOn hV hg hu.1)
      (differentiableAt_of_contDiffOn hV he hu.1)] at hcrit
  set b := a - T (fderivLeftInverse e T u₀ a) with hb
  set a' := T u + b with ha'
  have hSa' : fderivLeftInverse e T u₀ a' = u := fderivLeftInverse_apply_add_sub hQ₀ u a
  have hb' : a' - T (fderivLeftInverse e T u₀ a') = b := add_sub_sub_map_fderivLeftInverse hQ₀ u a
  have hab : T (criticalCorrection g e T u b) + b = a := by rw [hb, ← fderivLeftInverse_eq_criticalCorrection hu.2 hcrit', add_sub_cancel]
  refine ha ⟨a', ⟨by rw [hSa']; exact hu, ?_⟩, criticalParameterMap_add_sub_eq hQ₀ hu.2 hcrit'⟩
  have hζ0 : fderiv ℝ (fun x => criticalCorrection g e T x b) u v = 0 :=
    fderiv_criticalCorrection_apply_eq_zero hV hg he hu.1 hu.2 hab hHv
  have hΨd : DifferentiableAt ℝ (criticalParameterMap g e T u₀) a' :=
    differentiableAt_criticalParameterMap hV hg he (by rw [hSa']; exact hu.1) (by rw [hSa']; exact hu.2)
  have hζd : DifferentiableAt ℝ (fun x => criticalCorrection g e T x (a' - T (fderivLeftInverse e T u₀ a'))) (fderivLeftInverse e T u₀ a') := by
    rw [hb', hSa']; exact differentiableAt_criticalCorrection hV hg he hu.1 hu.2 b
  have key : fderiv ℝ (criticalParameterMap g e T u₀) a' (T v) = 0 := by
    rw [fderiv_criticalParameterMap_apply_map hQ₀ hΨd hζd v, hb', hSa', hζ0, map_zero]
  exact det_eq_zero_of_apply_eq_zero ((map_ne_zero_iff T hinj).2 hv0) key

theorem ae_forall_isNondegenerate_add_inner_comp_of_isAddLeftInvariant (hV : IsOpen V)
    (hg : ContDiffOn ℝ 2 g V) (he : ContDiffOn ℝ 2 e V) (hinj : ∀ u ∈ V, Injective (fderiv ℝ e u)) :
    ∀ᵐ a ∂μ, ∀ u ∈ V, fderiv ℝ (fun x => g x + ⟪a, e x⟫_ℝ) u = 0 →
      IsNondegenerate (fderiv ℝ (fderiv ℝ (fun x => g x + ⟪a, e x⟫_ℝ)) u) := by
  choose! V₁ hV₁o hV₁m hV₁V hV₁ using fun u₀ (hu₀ : u₀ ∈ V) =>
    exists_nhds_ae_forall_isNondegenerate_add_inner_comp μ hV hg he hu₀ (hinj u₀ hu₀)
  obtain ⟨t, htV, htc, hcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := V₁) (s := V) fun u hu => mem_nhdsWithin_of_mem_nhds ((hV₁o u hu).mem_nhds (hV₁m u hu))
  have hae : ∀ᵐ a ∂μ, ∀ u₀ ∈ t, ∀ u ∈ V₁ u₀, fderiv ℝ (fun x => g x + ⟪a, e x⟫_ℝ) u = 0 →
      IsNondegenerate (fderiv ℝ (fderiv ℝ (fun x => g x + ⟪a, e x⟫_ℝ)) u) :=
    (ae_ball_iff htc).2 fun u₀ hu₀ => hV₁ u₀ (htV hu₀)
  filter_upwards [hae] with a ha u hu
  obtain ⟨u₀, hu₀, hu'⟩ := mem_iUnion₂.1 (hcover hu)
  exact ha u₀ hu₀ u hu'

theorem ae_forall_isNondegenerate_add_inner_comp (hV : IsOpen V) (hg : ContDiffOn ℝ 2 g V)
    (he : ContDiffOn ℝ 2 e V) (hinj : ∀ u ∈ V, Injective (fderiv ℝ e u)) :
    ∀ᵐ a ∂(volume : Measure F), ∀ u ∈ V, fderiv ℝ (fun x => g x + ⟪a, e x⟫_ℝ) u = 0 →
      IsNondegenerate (fderiv ℝ (fderiv ℝ (fun x => g x + ⟪a, e x⟫_ℝ)) u) :=
  ae_forall_isNondegenerate_add_inner_comp_of_isAddLeftInvariant volume hV hg he hinj

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
