import MonopoleEquations.BubbleTreeModels.BubbleTreeConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion Uniformity
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyMeasureConvergence

theorem tendsto_integral_mul_of_uniform_approx {ι : Type} {l : Filter ι} {Θ F : ι → RealFourSpace → ℝ} {ψ β : RealFourSpace → ℝ} {L Lb : ℝ}
    (hF : ∀ᶠ n in l, ∀ w, 0 ≤ F n w)
    (hU : ∀ ε > 0, ∀ᶠ n in l, ∀ w, |Θ n w - ψ w| ≤ ε * β w)
    (hI1 : ∀ᶠ n in l, Integrable (fun w => Θ n w * F n w))
    (hI2 : ∀ᶠ n in l, Integrable (fun w => ψ w * F n w))
    (hI3 : ∀ᶠ n in l, Integrable (fun w => β w * F n w))
    (hψ : Tendsto (fun n => ∫ w, ψ w * F n w) l (𝓝 L))
    (hβ : Tendsto (fun n => ∫ w, β w * F n w) l (𝓝 Lb)) :
    Tendsto (fun n => ∫ w, Θ n w * F n w) l (𝓝 L) := by
  have hd : Tendsto (fun n => (∫ w, Θ n w * F n w) - ∫ w, ψ w * F n w) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set c : ℝ := |Lb| + 1 with hc
    have hc0 : 0 < c := by positivity
    have hb : ∀ᶠ n in l, (∫ w, β w * F n w) < c :=
      hβ.eventually (gt_mem_nhds (by rw [hc]; linarith [le_abs_self Lb]))
    filter_upwards [hF, hU (ε / (2 * c)) (by positivity), hI1, hI2, hI3, hb] with n hFn hUn h1 h2 h3 hbn
    rw [Real.dist_eq, sub_zero, ← integral_sub h1 h2]
    have hm : (∫ w, ‖Θ n w * F n w - ψ w * F n w‖) ≤ ∫ w, ε / (2 * c) * (β w * F n w) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun w => norm_nonneg _)
        (h3.const_mul _) (Eventually.of_forall fun w => ?_)
      have := hUn w
      have hf := hFn w
      simp only [Real.norm_eq_abs]
      rw [← sub_mul, abs_mul, abs_of_nonneg hf, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right this hf
    rw [integral_const_mul] at hm
    have hI : 0 ≤ ∫ w, β w * F n w := by
      have := hm.trans' (integral_nonneg fun w => norm_nonneg _)
      by_contra hneg
      push Not at hneg
      have : ε / (2 * c) * ∫ w, β w * F n w < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
      linarith
    calc |∫ w, (Θ n w * F n w - ψ w * F n w)| ≤ ∫ w, ‖Θ n w * F n w - ψ w * F n w‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ε / (2 * c) * ∫ w, β w * F n w := hm
      _ ≤ ε / (2 * c) * c := mul_le_mul_of_nonneg_left hbn.le (by positivity)
      _ < ε := by field_simp; linarith
  have := hd.add hψ
  simp only [sub_add_cancel, zero_add] at this
  exact this

theorem forall_eventually_abs_sub_le_of_tendsto_prod {ι : Type} {l : Filter ι} {Θ : ι → RealFourSpace → ℝ} {ψ : RealFourSpace → ℝ} {K : Set RealFourSpace}
    (hK : IsCompact K) (hψ : Continuous ψ)
    (h : ∀ x ∈ K, Tendsto (fun q : ι × RealFourSpace => Θ q.1 q.2) (l ×ˢ 𝓝 x) (𝓝 (ψ x))) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ w ∈ K, |Θ n w - ψ w| ≤ ε := by
  have hloc : TendstoLocallyUniformlyOn Θ ψ l K := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x hx
    have h1 : Tendsto (fun y : ι × RealFourSpace => (ψ y.2, Θ y.1 y.2)) (l ×ˢ 𝓝 x) (𝓝 (ψ x, ψ x)) :=
      ((hψ.tendsto x).comp tendsto_snd).prodMk_nhds (h x hx)
    exact ((h1.mono_left (Filter.prod_mono le_rfl nhdsWithin_le_nhds))).mono_right
      (nhds_le_uniformity (ψ x))
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 hloc
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with n hn w hw
  have := hn w hw
  rw [Real.dist_eq, abs_sub_comm] at this
  exact this.le

theorem continuous_mul_of_tsupport_subset {f h : RealFourSpace → ℝ} {U : Set RealFourSpace} (hU : IsOpen U) (hf : Continuous f)
    (hs : tsupport f ⊆ U) (hh : ContinuousOn h U) : Continuous (fun x => f x * h x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hf.continuousAt.mul (hh.continuousAt (hU.mem_nhds hx))
  · have hx' : x ∉ tsupport f := fun h => hx (hs h)
    have h0 : (fun y => f y * h y) =ᶠ[𝓝 x] fun _ => 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hx').mono fun y hy => by simp [hy]
    exact continuousAt_const.congr h0.symm

theorem integral_comp_add_linearEquiv (L : RealFourSpace ≃L[ℝ] RealFourSpace) (c : RealFourSpace) (f : RealFourSpace → ℝ) :
    ∫ w, f (c + L w) = |(L : RealFourSpace →L[ℝ] RealFourSpace).det|⁻¹ * ∫ u, f u := by
  have hdet : LinearMap.det (L : RealFourSpace →ₗ[ℝ] RealFourSpace) ≠ 0 := by
    exact (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  have h1 : ∫ w, f (c + L w) = ∫ u, f (c + u) ∂(Measure.map (L : RealFourSpace →ₗ[ℝ] RealFourSpace) volume) := by
    have := integral_map_equiv (μ := (volume : Measure RealFourSpace))
      L.toHomeomorph.toMeasurableEquiv (fun u => f (c + u))
    simpa using this.symm
  rw [h1, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet, integral_smul_measure,
    integral_add_left_eq_self (μ := volume) f c, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv,
    smul_eq_mul]
  rfl

theorem sum_factorNormSq {r s : ℕ} (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : ∑ f, factorNormSq f w = ‖w‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [factorNormSq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp only [factorInner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_ite_eq]
  simp [sq]

open Classical in
theorem continuous_ite_chart_of_tsupport_subset {X : Type} [TopologicalSpace X] [T2Space X] (φ : OpenPartialHomeomorph X RealFourSpace)
    {Ψ : RealFourSpace → ℝ} (hΨ : Continuous Ψ) (hc : HasCompactSupport Ψ) (hs : tsupport Ψ ⊆ φ.target) :
    Continuous (fun p => if p ∈ φ.source then Ψ (φ p) else 0) := by
  classical
  set K' := φ.symm '' tsupport Ψ
  have hK' : IsClosed K' := (hc.isCompact.image_of_continuousOn (φ.continuousOn_symm.mono hs)).isClosed
  have hKs : K' ⊆ φ.source := by
    rintro _ ⟨x, hx, rfl⟩; exact φ.map_target (hs hx)
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p ∈ φ.source
  · refine (hΨ.continuousAt.comp (φ.continuousAt hp)).congr ?_
    filter_upwards [φ.open_source.mem_nhds hp] with q hq
    simp [hq]
  · have hpK : p ∉ K' := fun h => hp (hKs h)
    have h0 : (fun q => if q ∈ φ.source then Ψ (φ q) else 0) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hK'.isOpen_compl.mem_nhds hpK] with q hq
      split_ifs with hq'
      · by_contra hne
        exact hq ⟨φ q, subset_tsupport _ hne, φ.left_inv hq'⟩
      · rfl
    exact continuousAt_const.congr h0.symm

end EnergyMeasureConvergence
end MonopoleEquations
