import MonopoleEquations.NeckMetricEstimates.ComplexSecondDeriv
open scoped RealInnerProductSpace ContDiff Topology ComplexConjugate
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace HolomorphicMapRealForm
open ComplexStructureNormalizer

theorem sum_sum_norm_mul_sub_mul_sq {n : ℕ} (a d : Fin n → ℂ) : ∑ i, ∑ j, ‖a i * d j - a j * d i‖ ^ 2 =
    2 * (∑ i, ‖a i‖ ^ 2) * (∑ j, ‖d j‖ ^ 2) - 2 * ‖∑ i, d i * conj (a i)‖ ^ 2 := by
  have key : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * conj z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  apply Complex.ofReal_injective
  push_cast
  simp only [key, map_sum, map_mul, map_sub, Complex.conj_conj]
  have e : ∀ i j, (a i * d j - a j * d i) * (conj (a i) * conj (d j) - conj (a j) * conj (d i)) =
      (a i * conj (a i)) * (d j * conj (d j)) + (a j * conj (a j)) * (d i * conj (d i)) -
      (d i * conj (a i)) * (conj (d j) * a j) - (d j * conj (a j)) * (conj (d i) * a i) :=
    fun i j => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i, ∑ j, (a i * conj (a i)) * (d j * conj (d j)) =
      (∑ i, a i * conj (a i)) * (∑ j, d j * conj (d j)) := by rw [Finset.sum_mul_sum]
  have h2 : ∑ i, ∑ j, (a j * conj (a j)) * (d i * conj (d i)) =
      (∑ i, a i * conj (a i)) * (∑ j, d j * conj (d j)) := by rw [Finset.sum_comm, Finset.sum_mul_sum]
  have h3 : ∑ i, ∑ j, (d i * conj (a i)) * (conj (d j) * a j) =
      (∑ i, d i * conj (a i)) * (∑ j, conj (d j) * a j) := by rw [Finset.sum_mul_sum]
  have h4 : ∑ i, ∑ j, (d j * conj (a j)) * (conj (d i) * a i) =
      (∑ i, d i * conj (a i)) * (∑ j, conj (d j) * a j) := by rw [Finset.sum_comm, Finset.sum_mul_sum]
  rw [h1, h2, h3, h4]; ring

variable [Fact ComplexSecondDerivCalculus]

theorem isSmoothNear_finset_sum {ι : Type} (s : Finset ι) {u : ι → RealFourSpace → ℝ} {x : RealFourSpace} (hs : ∀ i, IsSmoothNear (u i) x) :
    IsSmoothNear (fun y => ∑ i ∈ s, u i y) x := by
  have : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, ContDiffAt ℝ ∞ (u i) y :=
    (Filter.eventually_all_finset s).2 fun i _ => hs i
  filter_upwards [this] with y hy
  exact ContDiffAt.sum hy

theorem complexSecondDeriv_finset_sum {ι : Type} [DecidableEq ι] (s : Finset ι) {u : ι → RealFourSpace → ℝ} {x : RealFourSpace}
    (hs : ∀ i, IsSmoothNear (u i) x) : complexSecondDeriv (fun y => ∑ i ∈ s, u i y) x = ∑ i ∈ s, complexSecondDeriv (u i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using complexSecondDeriv_const 0 x
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_add_sub (hs a) (isSmoothNear_finset_sum s hs)).1, ih]

theorem inner_complexSecondDeriv_log_sum_norm_sq {n : ℕ} {h : Fin n → ℂ × ℂ → ℂ} {x : RealFourSpace} (hh : ∀ i, AnalyticAt ℂ (h i) (realFourSpaceToComplexPair x))
    (h0 : ∃ i, h i (realFourSpaceToComplexPair x) ≠ 0) : IsSmoothNear (fun y => Real.log (∑ i, ‖h i (realFourSpaceToComplexPair y)‖ ^ 2)) x ∧
    ∀ v, ⟪complexSecondDeriv (fun y => Real.log (∑ i, ‖h i (realFourSpaceToComplexPair y)‖ ^ 2)) x v, v⟫ =
      (∑ i, ∑ j, ‖h i (realFourSpaceToComplexPair x) * fderiv ℂ (h j) (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair v) -
        h j (realFourSpaceToComplexPair x) * fderiv ℂ (h i) (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair v)‖ ^ 2) / (∑ i, ‖h i (realFourSpaceToComplexPair x)‖ ^ 2) ^ 2 := by
  have LA : ComplexSecondDerivCalculus := Fact.out
  set S : RealFourSpace → ℝ := fun y => ∑ i, ‖h i (realFourSpaceToComplexPair y)‖ ^ 2 with hSdef
  have hu : ∀ i, IsSmoothNear (fun y => ‖h i (realFourSpaceToComplexPair y)‖ ^ 2) x := fun i => by
    filter_upwards [isSmoothNear_scalarAnalytic_comp_toComplexPair (hh i)] with y hy
    exact (contDiff_norm_sq ℝ).contDiffAt.comp y hy
  have hS : IsSmoothNear S x := isSmoothNear_finset_sum Finset.univ hu
  have hpos : 0 < S x := by
    obtain ⟨i, hi⟩ := h0
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩
  have hlog : IsSmoothNear Real.log (S x) := by
    filter_upwards [eventually_ne_nhds hpos.ne'] with t ht
    exact Real.contDiffAt_log.2 ht
  have hsmooth : IsSmoothNear (Real.log ∘ S) x := by
    filter_upwards [hS, hS.self_of_nhds.continuousAt.eventually (lt_mem_nhds hpos)] with y hy hp
    exact (Real.contDiffAt_log.2 hp.ne').comp y hy
  refine ⟨hsmooth, fun v => ?_⟩
  set a : Fin n → ℂ := fun i => h i (realFourSpaceToComplexPair x) with ha
  set d : Fin n → ℂ := fun i => fderiv ℂ (h i) (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair v) with hd
  have HS : HasFDerivAt S (∑ i, (2 : ℕ) • (innerSL ℝ (h i (realFourSpaceToComplexPair x))).comp
      (((fderiv ℂ (h i) (realFourSpaceToComplexPair x)).restrictScalars ℝ).comp (complexPairCLE.symm : RealFourSpace →L[ℝ] (ℂ × ℂ)))) x :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_comp_realFourSpaceToComplexPair (hh i).differentiableAt).norm_sq
  have hα : ∀ w, fderiv ℝ S x w = 2 * (∑ i, fderiv ℂ (h i) (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair w) * conj (a i)).re := by
    intro w; rw [HS.fderiv]
    simp [Complex.inner, Finset.mul_sum, Complex.re_sum, a, complexPairCLE_symm_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hQ : ⟪complexSecondDeriv S x v, v⟫ = ∑ i, 2 * ‖d i‖ ^ 2 := by
    rw [complexSecondDeriv_finset_sum Finset.univ hu, ContinuousLinearMap.sum_apply, sum_inner]
    exact Finset.sum_congr rfl fun i _ => inner_complexSecondDeriv_norm_sq (hh i) v
  have hcomp := LA.complexSecondDeriv_comp (χ := Real.log) hS hlog
  rw [show (fun y => Real.log (∑ i, ‖h i (realFourSpaceToComplexPair y)‖ ^ 2)) = Real.log ∘ S from rfl, hcomp]
  rw [Real.deriv_log', show deriv (Inv.inv : ℝ → ℝ) (S x) = -((S x) ^ 2)⁻¹ from deriv_inv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left,
    real_inner_smul_left, hQ, LA.inner_complexSymmProduct_apply, hα, realFourSpaceToComplexPair_complexStructure, map_smul, smul_eq_mul]
  set W := ∑ i, d i * conj (a i) with hW
  have hIW : ∑ i, Complex.I * fderiv ℂ (h i) (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair v) * conj (a i) = Complex.I * W := by
    rw [hW, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
  have hSx : S x = ∑ i, ‖a i‖ ^ 2 := rfl
  rw [hIW, Complex.I_mul_re, show (∑ i, ∑ j, ‖h i (realFourSpaceToComplexPair x) * fderiv ℂ (h j) (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair v) -
        h j (realFourSpaceToComplexPair x) * fderiv ℂ (h i) (realFourSpaceToComplexPair x) (realFourSpaceToComplexPair v)‖ ^ 2) = ∑ i, ∑ j, ‖a i * d j - a j * d i‖ ^ 2 from rfl,
    sum_sum_norm_mul_sub_mul_sq, ← hSx, ← Finset.mul_sum, Complex.sq_norm, Complex.normSq_apply]
  field_simp
  ring

end HolomorphicMapRealForm
end MonopoleEquations
