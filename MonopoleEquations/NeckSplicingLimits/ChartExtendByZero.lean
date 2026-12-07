import MonopoleEquations.NeckSplicingLimits.BubbleTreeConvergenceData
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PointMassConcentration

section
variable {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {l : Ultrafilter ι}

theorem uniformContDiffBound_const_of_tendsto (tn : ι → ℝ) (t' : ℝ) (ht : Tendsto tn (l : Filter ι) (𝓝 t')) (x : RealFourSpace) (ρ : ℝ)
    (k : ℕ) : UniformContDiffBound (l : Filter ι) (fun _ => ball x ρ) k (fun n (_ : RealFourSpace) => tn n) := by
  refine ⟨|t'| + 1, ?_⟩
  have h1 : ∀ᶠ n in (l : Filter ι), tn n ∈ ball t' 1 := ht (ball_mem_nhds _ one_pos)
  filter_upwards [h1] with n hn
  refine ⟨isOpen_ball, contDiffOn_const, fun j _ y _ => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero]
    rw [mem_ball, Real.dist_eq] at hn
    have := abs_sub_abs_le_abs_sub (tn n) t'
    rw [Real.norm_eq_abs]; linarith
  · rw [iteratedFDeriv_const_of_ne hj.ne']
    simp only [Pi.zero_apply, norm_zero]; positivity

theorem tendstoSmoothLocally_param_of_contDiffOn [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] [Fact UniformContDiffBoundClosure] {U : Set RealFourSpace} (hU : IsOpen U)
    (F : ℝ × RealFourSpace → W) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) (tn : ι → ℝ) (t' : ℝ)
    (ht : Tendsto tn (l : Filter ι) (𝓝 t')) :
    TendstoSmoothLocally (l : Filter ι) U (fun n y => F (tn n, y)) (fun y => F (t', y)) := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  refine ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U (fun n y => F (tn n, y)) (fun y => F (t', y))).2.2 l hU ?_ ?_
  · intro x hx k
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
    refine ⟨ε / 2, by positivity, ?_⟩
    have hK : closedBall x (ε / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hεU
    have hid : UniformContDiffBound (l : Filter ι) (fun _ => ball x (ε / 2)) k (fun _ (y : RealFourSpace) => y) :=
      ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace RealFourSpace RealFourSpace l (fun _ => ball x (ε / 2)) k (fun _ y => y)).2.2 univ
        (closedBall x (ε / 2)) (fun y => y) isOpen_univ (isCompact_closedBall _ _) (subset_univ _)
        contDiffOn_id (.of_forall fun _ => ⟨isOpen_ball, ball_subset_closedBall⟩)
    have hp : UniformContDiffBound (l : Filter ι) (fun _ => ball x (ε / 2)) k (fun n (y : RealFourSpace) => (tn n, y)) :=
      ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace ℝ RealFourSpace ℝ l (fun _ => ball x (ε / 2))).2.2.2.2.2.1 k _ _
        (uniformContDiffBound_const_of_tendsto tn t' ht x _ k) hid
    have h1 : ∀ᶠ n in (l : Filter ι), tn n ∈ closedBall t' 1 :=
      ht (closedBall_mem_nhds _ one_pos)
    exact ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace (ℝ × RealFourSpace) W l (fun _ => ball x (ε / 2)) k
      (fun n y => (tn n, y))).2.1 (univ ×ˢ U) (closedBall t' 1 ×ˢ closedBall x (ε / 2)) F hO
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      (prod_mono (subset_univ _) hK) hF hp
      (h1.mono fun n hn y hy => ⟨hn, ball_subset_closedBall hy⟩)
  · intro x hx
    have hc : ContinuousAt F (t', x) :=
      hF.continuousOn.continuousAt (hO.mem_nhds ⟨trivial, hx⟩)
    exact hc.tendsto.comp (ht.prodMk_nhds tendsto_const_nhds)

end

theorem sum_factorNormSq_eq_norm_sq {r s : ℕ} (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : ∑ f, factorNormSq f w = ‖w‖ ^ 2 := by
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
theorem continuous_extendByZero_of_tsupport_subset_target {X : Type} [TopologicalSpace X] [T2Space X] (φ : OpenPartialHomeomorph X RealFourSpace)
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

variable {r s : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [MeasurableSpace X]
  {𝒜 : FiniteAtlas X}

theorem isContinuous_mul {f h : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hh : 𝒜.IsContinuous h) : 𝒜.IsContinuous fun b x => f b x * h b x :=
  ⟨fun b b' x hx => by show f b x * h b x = f b' _ * h b' _; rw [hf.1 b b' x hx, hh.1 b b' x hx],
    fun b => (hf.2 b).mul (hh.2 b)⟩

theorem isContinuous_sum {κ : Type} (s : Finset κ) {f : κ → 𝒜.LocalFamily ℝ} (hf : ∀ i, 𝒜.IsContinuous (f i)) :
    𝒜.IsContinuous fun b x => ∑ i ∈ s, f i b x :=
  ⟨fun b b' x hx => Finset.sum_congr rfl fun i _ => (hf i).1 b b' x hx,
    fun b => continuousOn_finsetSum _ fun i _ => (hf i).2 b⟩

open Classical in
def chartExtendByZero (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) (Ψ : RealFourSpace → ℝ) : X → ℝ :=
  fun q => if q ∈ (𝒜.chart a).source then Ψ (𝒜.chart a q) else 0

theorem continuous_chartExtendByZero (a : Fin 𝒜.numCharts) {Ψ : RealFourSpace → ℝ} (hΨ : Continuous Ψ) (hc : HasCompactSupport Ψ)
    (hs : tsupport Ψ ⊆ 𝒜.chartTarget a) : Continuous (chartExtendByZero 𝒜 a Ψ) := continuous_extendByZero_of_tsupport_subset_target (𝒜.chart a) hΨ hc hs

theorem sum_integral_chartExtendByZero_mul_factorNormSq (hA : 𝒜.IsAdmissible) (G : OrthonormalFrameMetric 𝒜) (hG : G.IntegralProperties) (a : Fin 𝒜.numCharts) {Ψ : RealFourSpace → ℝ} (hΨ : Continuous Ψ)
    (hc : HasCompactSupport Ψ) (hs : tsupport Ψ ⊆ 𝒜.chartTarget a) (w : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))
    (hw : ∀ f, 𝒜.IsContinuous fun b x => factorNormSq f (w b x)) :
    ∑ f, G.integral (fun b x => 𝒜.localize (chartExtendByZero 𝒜 a Ψ) b x * factorNormSq f (w b x)) =
      ∫ u, Ψ u * (‖w a u‖ ^ 2 * (G.frame a).volumeDensity u) := by
  classical
  have hL : 𝒜.IsContinuous (𝒜.localize (chartExtendByZero 𝒜 a Ψ)) := hA.continuous_localize (continuous_chartExtendByZero a hΨ hc hs)
  have hcf : ∀ f, 𝒜.IsContinuous fun b x => 𝒜.localize (chartExtendByZero 𝒜 a Ψ) b x * factorNormSq f (w b x) := fun f => isContinuous_mul hL (hw f)
  rw [← hG.integral_finset_sum Finset.univ fun f _ => hcf f]
  have he : (fun b x => ∑ f ∈ Finset.univ, 𝒜.localize (chartExtendByZero 𝒜 a Ψ) b x * factorNormSq f (w b x)) =
      fun b x => 𝒜.localize (chartExtendByZero 𝒜 a Ψ) b x * ‖w b x‖ ^ 2 := by
    funext b x; rw [← Finset.mul_sum, sum_factorNormSq_eq_norm_sq]
  have hcF : 𝒜.IsContinuous fun b x => 𝒜.localize (chartExtendByZero 𝒜 a Ψ) b x * ‖w b x‖ ^ 2 := by
    rw [← he]; exact isContinuous_sum _ hcf
  rw [he, hG.int_eq_setIntegral_chart_of_isCompact a hcF hc.isCompact hs]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := 𝒜.chartTarget a) (μ := volume)
      (f := fun u => Ψ u * (‖w a u‖ ^ 2 * (G.frame a).volumeDensity u))]
    · refine setIntegral_congr_fun (hA.isOpen_chartTarget a).measurableSet fun x hx => ?_
      have hx' : (𝒜.chart a).symm x ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hx
      simp only [FiniteAtlas.localize, Function.comp_apply, chartExtendByZero, if_pos hx', (𝒜.chart a).right_inv hx]
      ring
    · intro x hx
      have : Ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
      simp [this]
  · intro q hq
    have hq0 : chartExtendByZero 𝒜 a Ψ q = 0 := by
      unfold chartExtendByZero
      split_ifs with h
      · by_contra hne
        exact hq ⟨𝒜.chart a q, subset_tsupport _ hne, (𝒜.chart a).left_inv h⟩
      · rfl
    have hmem := hA.mem_chart_chartIndex_source q
    simp only [FiniteAtlas.globalize, FiniteAtlas.localize, Function.comp_apply, (𝒜.chart (𝒜.chartIndex q)).left_inv hmem, hq0, zero_mul]

end PointMassConcentration
end MonopoleEquations
