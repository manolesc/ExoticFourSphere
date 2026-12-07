import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeIteratedDerivBounds
open PlanarFieldEquations

theorem natCast_le_top (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem norm_le_one_of_mem_unitary {a : GaugeAmbientAlgebra 2 2} (h : a ∈ unitary (GaugeAmbientAlgebra 2 2)) : ‖a‖ ≤ 1 := by
  rw [MonopoleEquations.mem_unitary_iff] at h
  rw [norm_prod_le_iff, pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
  exact ⟨fun a => (h.1 a).le, fun b => (h.2 b).le⟩

theorem contDiffOn_gaugeTransformComponent {U : Set ℂ} {g : ℂ → GaugeAmbientAlgebra 2 2} {c : ℂ → GaugeAlgebra} (hU : IsOpen U) (hg : IsSmoothUnitaryGauge U g)
    (hc : ContDiffOn ℝ ∞ c U) (v : ℂ) : ContDiffOn ℝ ∞ (gaugeTransformComponent g c v) U := by
  have h1 : ContDiffOn ℝ ∞ (fun w => InfinitesimalGaugeAlgebra.adjointAction (g w) (c w)) U :=
    (InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp_contDiffOn hg.contDiffOn).clm_apply hc
  have h2 : ContDiffOn ℝ ∞ (fun w => fderiv ℝ g w v) U :=
    (hg.contDiffOn.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_apply contDiffOn_const
  have h3 : ContDiffOn ℝ ∞ (fun w => star (g w)) U :=
    (MonopoleEquations.QuaternionStarNorm.starContinuousLinearMap : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2).contDiff.comp_contDiffOn hg.contDiffOn
  exact h1.sub (InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp_contDiffOn (h2.mul h3))

theorem fderiv_apply_eq_mul_sub_gaugeTransformComponent_mul {U : Set ℂ} {g : ℂ → GaugeAmbientAlgebra 2 2} (hU : IsOpen U) (hg : IsSmoothUnitaryGauge U g) {w : ℂ} (hw : w ∈ U)
    (c : ℂ → GaugeAlgebra) (v : ℂ) :
    fderiv ℝ g w v = g w * InfinitesimalGaugeAlgebra.toGaugeAlgebra (c w) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransformComponent g c v w) * g w := by
  have hk : HasFDerivAt g (fderiv ℝ g w) w :=
    ((hg.contDiffOn.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have hu : ∀ᶠ y in 𝓝 w, g y ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    Filter.mem_of_superset (hU.mem_nhds hw) fun y hy => hg.mem_unitary y hy
  have hs := (star_fderiv_mul_star_eq_neg_of_unitary hk hu v).1
  have h1 : star (g w) * g w = 1 := (Unitary.mem_iff.1 (hg.mem_unitary w hw)).1
  simp only [gaugeTransformComponent, map_sub, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg hs, sub_mul, mul_assoc, h1, mul_one]
  abel

theorem eq_reCLM_smulRight_add_imCLM_smulRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℂ →L[ℝ] E) :
    L = Complex.reCLM.smulRight (L 1) + Complex.imCLM.smulRight (L Complex.I) := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply]
  conv_lhs => rw [← Complex.re_add_im x]
  rw [map_add, show (x.re : ℂ) = x.re • (1 : ℂ) by simp,
    show (x.im : ℂ) * Complex.I = x.im • Complex.I by simp [Complex.real_smul], map_smul, map_smul]

theorem norm_iteratedFDeriv_clm_comp_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℂ → E} {x : ℂ} {n : ℕ} (hf : ContDiffAt ℝ n f x) :
    ‖iteratedFDeriv ℝ n (fun y => L (f y)) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ n f x‖ := by
  rw [show (fun y => L (f y)) = L ∘ f from rfl, L.iteratedFDeriv_comp_left hf le_rfl]
  exact L.norm_compContinuousMultilinearMap_le _

theorem norm_iteratedFDeriv_mul_le_sum_choose {U : Set ℂ} (hU : IsOpen U) {f h : ℂ → GaugeAmbientAlgebra 2 2} (hf : ContDiffOn ℝ ∞ f U)
    (hh : ContDiffOn ℝ ∞ h U) {z : ℂ} (hz : z ∈ U) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y * h y) z‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (n - i) h z‖ := by
  have := norm_iteratedFDerivWithin_mul_le hf hh hU.uniqueDiffOn hz (natCast_le_top n)
  have e : ∀ (φ : ℂ → GaugeAmbientAlgebra 2 2) (i : ℕ), iteratedFDerivWithin ℝ i φ U z = iteratedFDeriv ℝ i φ z :=
    fun φ i => iteratedFDerivWithin_of_isOpen i hU hz
  simpa only [e] using this

theorem norm_iteratedFDeriv_mul_le_two_pow_mul {U : Set ℂ} (hU : IsOpen U) {f h : ℂ → GaugeAmbientAlgebra 2 2} (hf : ContDiffOn ℝ ∞ f U)
    (hh : ContDiffOn ℝ ∞ h U) {z : ℂ} (hz : z ∈ U) (n : ℕ) {α β : ℝ} (hα : 0 ≤ α) (_hβ : 0 ≤ β)
    (hfb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f z‖ ≤ α) (hhb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i h z‖ ≤ β) :
    ‖iteratedFDeriv ℝ n (fun y => f y * h y) z‖ ≤ 2 ^ n * α * β := by
  refine (norm_iteratedFDeriv_mul_le_sum_choose hU hf hh hz n).trans ?_
  have hs : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f z‖ *
      ‖iteratedFDeriv ℝ (n - i) h z‖ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * α * β := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have c0 : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hfb i hi') c0) (hhb _ (Nat.sub_le _ _))
      (norm_nonneg _) (mul_nonneg c0 hα)
  refine hs.trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 2
  exact_mod_cast Nat.sum_range_choose n

noncomputable def dyadicProductConstant (Q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => dyadicProductConstant Q n + Q * 2 ^ n * dyadicProductConstant Q n

theorem dyadicProductConstant_nonneg {Q : ℝ} (hQ : 0 ≤ Q) (n : ℕ) : 0 ≤ dyadicProductConstant Q n := by
  induction n with
  | zero => simp [dyadicProductConstant]
  | succ n ih => simp only [dyadicProductConstant]; positivity

theorem dyadicProductConstant_le_succ {Q : ℝ} (hQ : 0 ≤ Q) (n : ℕ) : dyadicProductConstant Q n ≤ dyadicProductConstant Q (n + 1) := by
  have := dyadicProductConstant_nonneg hQ n
  simp only [dyadicProductConstant]; nlinarith [mul_nonneg (mul_nonneg hQ (pow_nonneg (zero_le_two (α := ℝ)) n)) this]

end GaugeIteratedDerivBounds
end MonopoleEquations
