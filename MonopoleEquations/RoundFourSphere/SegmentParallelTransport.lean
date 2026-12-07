import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SegmentParallelTransport
variable {r s : ℕ}

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
theorem contract_smul_left (c : ℝ) (u : RealFourSpace) (a : CotangentTensor W) : contract (c • u) a = c • contract u a := by
  simp [contract, Finset.smul_sum, smul_smul]
theorem contract_sub_right (u : RealFourSpace) (a a' : CotangentTensor W) : contract u (a - a') = contract u a - contract u a' := by
  simp [contract, smul_sub, Finset.sum_sub_distrib]
theorem norm_contract_le (u : RealFourSpace) (a : CotangentTensor W) : ‖contract u a‖ ≤ ‖u‖ * ‖a‖ := by
  calc ‖contract u a‖ ≤ ∑ m, ‖u m‖ * ‖a m‖ := by
        unfold contract
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [norm_smul]
    _ ≤ √(∑ m, ‖u m‖ ^ 2) * √(∑ m, ‖a m‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = ‖u‖ * ‖a‖ := by rw [EuclideanSpace.norm_eq, PiLp.norm_eq_of_L2]
end

def segmentPotential (A : GaugePotential r s) (x y : RealFourSpace) : ℝ → InfinitesimalGaugeAlgebra r s := fun σ => contract (y - x) (A (x + σ • (y - x)))
theorem segmentParallelTransport_eq_parallelTransport (A : GaugePotential r s) (x y : RealFourSpace) : segmentParallelTransport A x y = parallelTransport (segmentPotential A x y) := rfl

theorem segmentPotential_affine_reparam (A : GaugePotential r s) (x y : RealFourSpace) (a c : ℝ) :
    segmentPotential A (x + a • (y - x)) (x + (a + c) • (y - x)) = fun σ => c • segmentPotential A x y (a + c * σ) := by
  funext σ
  have h1 : (x + (a + c) • (y - x)) - (x + a • (y - x)) = c • (y - x) := by module
  have h2 : x + a • (y - x) + σ • (c • (y - x)) = x + (a + c * σ) • (y - x) := by module
  simp only [segmentPotential, h1, h2, contract_smul_left]

theorem continuousOn_comp_segment_param (A : GaugePotential r s) (x y : RealFourSpace) (hA : ContinuousOn A (segment ℝ x y)) :
    ContinuousOn (fun σ : ℝ => A (x + σ • (y - x))) (Icc 0 1) := by
  refine hA.comp (by fun_prop) ?_
  intro σ hσ
  rw [segment_eq_image']
  exact ⟨σ, hσ, rfl⟩

theorem continuousOn_segmentPotential (A : GaugePotential r s) (x y : RealFourSpace) (hA : ContinuousOn A (segment ℝ x y)) :
    ContinuousOn (segmentPotential A x y) (Icc 0 1) := by
  have h := continuousOn_comp_segment_param A x y hA
  unfold segmentPotential contract
  refine continuousOn_finsetSum _ fun m _ => ?_
  exact ContinuousOn.smul (f := fun _ : ℝ => (y - x) m) continuousOn_const
    ((PiLp.continuous_apply 2 _ m).comp_continuousOn h)

theorem parallelTransport_affine_reparam [Fact OrderedExponentialProperties] (b : ℝ → InfinitesimalGaugeAlgebra r s) (hb : ContinuousOn b (Icc 0 1)) (T : ℝ → GaugeAmbientAlgebra r s)
    (hT : IsParallelTransportSolution b T) (a c : ℝ) (h0 : a ∈ Icc (0 : ℝ) 1) (h1 : a + c ∈ Icc (0 : ℝ) 1) :
    parallelTransport (fun σ => c • b (a + c * σ)) = T (a + c) * star (T a) := by
  have H := ((Fact.out : OrderedExponentialProperties) r s b hb).2.1 T hT
  have hm : MapsTo (fun σ : ℝ => a + c * σ) (Icc 0 1) (Icc 0 1) := by
    intro σ hσ
    have : a + c * σ = (1 - σ) * a + σ * (a + c) := by ring
    show a + c * σ ∈ _
    rw [this]
    exact convex_Icc (0 : ℝ) 1 h0 h1 (by linarith [hσ.2]) hσ.1 (by ring)
  have := H.2.2.2 (fun σ => a + c * σ) (fun _ => c) hm continuousOn_const (fun σ _ => by
    simpa using ((hasDerivAt_id σ).const_mul c).const_add a |>.hasDerivWithinAt)
  simpa using this

theorem exists_isParallelTransportSolution [Fact OrderedExponentialProperties] (A : GaugePotential r s) (x y : RealFourSpace) (hA : ContinuousOn A (segment ℝ x y)) :
    ∃ T, IsParallelTransportSolution (segmentPotential A x y) T := ((Fact.out : OrderedExponentialProperties) r s _ (continuousOn_segmentPotential A x y hA)).1

theorem segmentParallelTransport_eq_solution_one [Fact OrderedExponentialProperties] (A : GaugePotential r s) (x y : RealFourSpace) (hA : ContinuousOn A (segment ℝ x y))
    (T : ℝ → GaugeAmbientAlgebra r s) (hT : IsParallelTransportSolution (segmentPotential A x y) T) : segmentParallelTransport A x y = T 1 :=
  (((Fact.out : OrderedExponentialProperties) r s _ (continuousOn_segmentPotential A x y hA)).2.1 T hT).1

theorem mem_unitary_of_isParallelTransportSolution [Fact OrderedExponentialProperties] (A : GaugePotential r s) (x y : RealFourSpace) (hA : ContinuousOn A (segment ℝ x y))
    (T : ℝ → GaugeAmbientAlgebra r s) (hT : IsParallelTransportSolution (segmentPotential A x y) T) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    T t ∈ unitary (GaugeAmbientAlgebra r s) :=
  (((Fact.out : OrderedExponentialProperties) r s _ (continuousOn_segmentPotential A x y hA)).2.1 T hT).2.1 t ht

theorem segmentParallelTransport_mem_unitary [Fact OrderedExponentialProperties] (A : GaugePotential r s) (x y : RealFourSpace) (hA : ContinuousOn A (segment ℝ x y)) :
    segmentParallelTransport A x y ∈ unitary (GaugeAmbientAlgebra r s) := by
  obtain ⟨T, hT⟩ := exists_isParallelTransportSolution A x y hA
  rw [segmentParallelTransport_eq_solution_one A x y hA T hT]
  exact mem_unitary_of_isParallelTransportSolution A x y hA T hT 1 ⟨zero_le_one, le_rfl⟩

theorem segmentParallelTransport_start_eq [Fact OrderedExponentialProperties] (A : GaugePotential r s) (x y : RealFourSpace) (hA : ContinuousOn A (segment ℝ x y))
    (T : ℝ → GaugeAmbientAlgebra r s) (hT : IsParallelTransportSolution (segmentPotential A x y) T) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    segmentParallelTransport A x (x + t • (y - x)) = T t := by
  have e : segmentParallelTransport A x (x + t • (y - x)) = segmentParallelTransport A (x + (0 : ℝ) • (y - x)) (x + (0 + t) • (y - x)) := by
    simp
  rw [e, segmentParallelTransport_eq_parallelTransport, segmentPotential_affine_reparam, parallelTransport_affine_reparam _ (continuousOn_segmentPotential A x y hA) T hT 0 t ⟨le_rfl, zero_le_one⟩
    (by simpa using ht)]
  simp [hT.1]

theorem segmentParallelTransport_end_eq [Fact OrderedExponentialProperties] (A : GaugePotential r s) (x y : RealFourSpace) (hA : ContinuousOn A (segment ℝ x y))
    (T : ℝ → GaugeAmbientAlgebra r s) (hT : IsParallelTransportSolution (segmentPotential A x y) T) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    segmentParallelTransport A (x + t • (y - x)) y = T 1 * star (T t) := by
  have e : x + (t + (1 - t)) • (y - x) = y := by simp
  have e' : segmentParallelTransport A (x + t • (y - x)) y = segmentParallelTransport A (x + t • (y - x)) (x + (t + (1 - t)) • (y - x)) := by
    rw [e]
  rw [e', segmentParallelTransport_eq_parallelTransport, segmentPotential_affine_reparam, parallelTransport_affine_reparam _ (continuousOn_segmentPotential A x y hA) T hT t (1 - t) ht (by simp)]
  simp

theorem segmentParallelTransport_swap [Fact OrderedExponentialProperties] (A : GaugePotential r s) (x y : RealFourSpace) (hA : ContinuousOn A (segment ℝ x y)) :
    segmentParallelTransport A y x = star (segmentParallelTransport A x y) := by
  obtain ⟨T, hT⟩ := exists_isParallelTransportSolution A x y hA
  have e1 : x + (1 : ℝ) • (y - x) = y := by simp
  have e2 : x + (1 + -1 : ℝ) • (y - x) = x := by simp
  have e : segmentParallelTransport A y x = segmentParallelTransport A (x + (1 : ℝ) • (y - x)) (x + (1 + -1 : ℝ) • (y - x)) := by rw [e1, e2]
  rw [e, segmentParallelTransport_eq_parallelTransport, segmentPotential_affine_reparam, parallelTransport_affine_reparam _ (continuousOn_segmentPotential A x y hA) T hT 1 (-1) ⟨zero_le_one, le_rfl⟩
    (by norm_num), segmentParallelTransport_eq_solution_one A x y hA T hT]
  norm_num [hT.1]

theorem segmentParallelTransport_self [Fact OrderedExponentialProperties] (A : GaugePotential r s) (x : RealFourSpace) : segmentParallelTransport A x x = 1 := by
  have : segmentPotential A x x = 0 := by funext σ; simp [segmentPotential, contract]
  rw [segmentParallelTransport_eq_parallelTransport, this]
  exact ((Fact.out : OrderedExponentialProperties) r s 0 continuousOn_const).2.2.2.2.1

theorem segmentParallelTransport_eq_mul_of_mem_segment [Fact OrderedExponentialProperties] (A : GaugePotential r s) (x y : RealFourSpace) (hA : ContinuousOn A (segment ℝ x y))
    (w : RealFourSpace) (hw : w ∈ segment ℝ x y) : segmentParallelTransport A x y = segmentParallelTransport A w y * segmentParallelTransport A x w := by
  rw [segment_eq_image'] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  obtain ⟨T, hT⟩ := exists_isParallelTransportSolution A x y hA
  rw [segmentParallelTransport_end_eq A x y hA T hT t ht, segmentParallelTransport_start_eq A x y hA T hT t ht, segmentParallelTransport_eq_solution_one A x y hA T hT, mul_assoc,
    Unitary.star_mul_self_of_mem (mem_unitary_of_isParallelTransportSolution A x y hA T hT t ht), mul_one]

theorem segmentParallelTransport_groupoid_of_convex [Fact OrderedExponentialProperties] (U : Set RealFourSpace) (A : GaugePotential r s) (hc : Convex ℝ U) (hA : ContinuousOn A U) :
    ∀ x ∈ U, ∀ y ∈ U, segmentParallelTransport A x y ∈ unitary (GaugeAmbientAlgebra r s) ∧ segmentParallelTransport A y x = star (segmentParallelTransport A x y) ∧ segmentParallelTransport A x x = 1 ∧
    ∀ w ∈ segment ℝ x y, segmentParallelTransport A x y = segmentParallelTransport A w y * segmentParallelTransport A x w := by
  intro x hx y hy
  have h := hA.mono (hc.segment_subset hx hy)
  exact ⟨segmentParallelTransport_mem_unitary A x y h, segmentParallelTransport_swap A x y h, segmentParallelTransport_self A x, segmentParallelTransport_eq_mul_of_mem_segment A x y h⟩

theorem contDiffOn_segmentParallelTransport [Fact ParallelTransportContDiff] (U : Set RealFourSpace) (A : GaugePotential r s) (hU : IsOpen U) (hc : Convex ℝ U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (fun w : RealFourSpace × RealFourSpace => segmentParallelTransport A w.1 w.2) (U ×ˢ U) := by
  let O : Set (ℝ × (RealFourSpace × RealFourSpace)) := (fun p => p.2.1 + p.1 • (p.2.2 - p.2.1)) ⁻¹' U
  have hO : IsOpen O := hU.preimage (by fun_prop)
  have hsub : Icc (0 : ℝ) 1 ×ˢ (U ×ˢ U) ⊆ O := by
    rintro ⟨σ, x, y⟩ ⟨hσ, hx, hy⟩
    show x + σ • (y - x) ∈ U
    exact hc.segment_subset hx hy (by rw [segment_eq_image']; exact ⟨σ, hσ, rfl⟩)
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × (RealFourSpace × RealFourSpace) => A (p.2.1 + p.1 • (p.2.2 - p.2.1))) O :=
    hA.comp (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × (RealFourSpace × RealFourSpace) => p.2.1 + p.1 • (p.2.2 - p.2.1))).contDiffOn
      (fun p hp => hp)
  have hb : ContDiffOn ℝ ∞
      (fun p : ℝ × (RealFourSpace × RealFourSpace) => contract (p.2.2 - p.2.1) (A (p.2.1 + p.1 • (p.2.2 - p.2.1)))) O := by
    unfold contract
    refine ContDiffOn.sum fun m _ => ?_
    refine ContDiffOn.smul (f := fun p : ℝ × (RealFourSpace × RealFourSpace) => (p.2.2 - p.2.1) m)
      (g := fun p : ℝ × (RealFourSpace × RealFourSpace) => (A (p.2.1 + p.1 • (p.2.2 - p.2.1))) m) ?_ ?_
    · exact ((PiLp.proj 2 (fun _ : Fin 4 => ℝ) m).contDiff.comp
        (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × (RealFourSpace × RealFourSpace) => p.2.2 - p.2.1)).contDiffOn
    · exact (PiLp.proj 2 (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s) m).contDiff.comp_contDiffOn h1
  have HS := ((Fact.out : ParallelTransportContDiff) r s).2 (RealFourSpace × RealFourSpace) (U ×ˢ U) O _ (hU.prod hU) hO hsub hb
  exact HS

theorem hasLineDerivAt_segmentParallelTransport [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] (U : Set RealFourSpace) (A : GaugePotential r s) (hU : IsOpen U)
    (hc : Convex ℝ U) (hA : ContDiffOn ℝ ∞ A U) (x : RealFourSpace) (hx : x ∈ U) (u : RealFourSpace) :
    HasLineDerivAt ℝ (segmentParallelTransport A x) (-InfinitesimalGaugeAlgebra.toGaugeAlgebra (∑ m, u m • A x m)) x u := by
  let f : ℝ → GaugeAmbientAlgebra r s := fun t => segmentParallelTransport A x (x + t • u)
  have hF := contDiffOn_segmentParallelTransport U A hU hc hA
  have hdiff : DifferentiableAt ℝ f 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun w : RealFourSpace × RealFourSpace => segmentParallelTransport A w.1 w.2) (x, x + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]
      exact hF.contDiffAt (prod_mem_nhds (hU.mem_nhds hx) (hU.mem_nhds hx))
    exact (h1.differentiableAt (by simp)).comp (0 : ℝ)
      (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => (x, x + t • u)) 0)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (hU.preimage (by fun_prop : Continuous fun t : ℝ => x + t • u)) 0 (by simpa using hx)
  have hε : 0 < δ / 2 := half_pos hδ
  have hyU : x + (δ / 2) • u ∈ U := hball (by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hε]; linarith)
  have hAc : ContinuousOn A (segment ℝ x (x + (δ / 2) • u)) :=
    hA.continuousOn.mono (hc.segment_subset hx hyU)
  obtain ⟨T, hT⟩ := exists_isParallelTransportSolution A x _ hAc
  have hyx : x + (δ / 2) • u - x = (δ / 2) • u := by simp
  have heq : ∀ t ∈ Icc 0 (δ / 2), f t = T (t / (δ / 2)) := by
    intro t ht
    have ht' : t / (δ / 2) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hε.le, (div_le_one hε).mpr ht.2⟩
    rw [← segmentParallelTransport_start_eq A x _ hAc T hT _ ht', hyx, smul_smul, div_mul_cancel₀ _ hε.ne']
  have hT0 := hT.2 0 ⟨le_rfl, zero_le_one⟩
  have hb0 : segmentPotential A x (x + (δ / 2) • u) 0 = (δ / 2) • ∑ m, u m • A x m := by
    simp only [segmentPotential, zero_smul, add_zero, hyx, contract_smul_left]; rfl
  have hh : HasDerivWithinAt (fun t : ℝ => t / (δ / 2)) (1 / (δ / 2)) (Icc 0 (δ / 2)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const (δ / 2)).hasDerivWithinAt
  have hm : MapsTo (fun t : ℝ => t / (δ / 2)) (Icc 0 (δ / 2)) (Icc 0 1) :=
    fun t ht => ⟨div_nonneg ht.1 hε.le, (div_le_one hε).mpr ht.2⟩
  have hT0' : HasDerivWithinAt T (-(InfinitesimalGaugeAlgebra.toGaugeAlgebra (segmentPotential A x (x + (δ / 2) • u) 0)) * T 0) (Icc 0 1)
      ((fun t : ℝ => t / (δ / 2)) 0) := by
    simp only [zero_div]; exact hT0
  have hg := hT0'.scomp (0 : ℝ) hh hm
  have hf' := hg.congr (fun t ht => heq t ht) (heq 0 ⟨le_rfl, hε.le⟩)
  have hu := (uniqueDiffOn_Icc hε 0 ⟨le_rfl, hε.le⟩).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hf'
  have hd := hdiff.hasDerivAt
  rw [hu, hb0, hT.1, mul_one, map_smul, smul_neg, smul_smul, one_div, inv_mul_cancel₀ hε.ne',
    one_smul] at hd
  exact hd

theorem norm_segmentParallelTransport_sub_le [Fact OrderedExponentialProperties] (A A' : GaugePotential r s) (x y : RealFourSpace) (hA : ContinuousOn A (segment ℝ x y))
    (hA' : ContinuousOn A' (segment ℝ x y)) :
    ‖segmentParallelTransport A x y - segmentParallelTransport A' x y‖ ≤ 2 * ∫ σ in (0 : ℝ)..1,
      ‖y - x‖ * ‖A (x + σ • (y - x)) - A' (x + σ • (y - x))‖ := by
  have hb := continuousOn_segmentPotential A x y hA
  have hb' := continuousOn_segmentPotential A' x y hA'
  have H := ((Fact.out : OrderedExponentialProperties) r s _ hb).2.2.2.1 _ hb'
  have hc : ContinuousOn (fun σ : ℝ => ‖y - x‖ * ‖A (x + σ • (y - x)) - A' (x + σ • (y - x))‖)
      (Icc 0 1) := continuousOn_const.mul ((continuousOn_comp_segment_param A x y hA).sub (continuousOn_comp_segment_param A' x y hA')).norm
  have hc2 : ContinuousOn (fun σ => ‖segmentPotential A x y σ - segmentPotential A' x y σ‖) (Icc 0 1) := (hb.sub hb').norm
  have I1 : (∫ σ in (0 : ℝ)..1, ‖segmentPotential A x y σ - segmentPotential A' x y σ‖) ≤
      ∫ σ in (0 : ℝ)..1, ‖y - x‖ * ‖A (x + σ • (y - x)) - A' (x + σ • (y - x))‖ :=
    intervalIntegral.integral_mono_on zero_le_one (hc2.intervalIntegrable_of_Icc zero_le_one)
      (hc.intervalIntegrable_of_Icc zero_le_one) (fun σ _ => by
        rw [segmentPotential, segmentPotential, ← contract_sub_right]; exact norm_contract_le _ _)
  have I2 : 0 ≤ ∫ σ in (0 : ℝ)..1, ‖y - x‖ * ‖A (x + σ • (y - x)) - A' (x + σ • (y - x))‖ :=
    intervalIntegral.integral_nonneg zero_le_one (fun σ _ => by positivity)
  rw [segmentParallelTransport_eq_parallelTransport, segmentParallelTransport_eq_parallelTransport]
  linarith

theorem contract_gaugeTransform (g : RealFourSpace → GaugeAmbientAlgebra r s) (A' : GaugePotential r s) (v p : RealFourSpace) :
    contract v (gaugeTransform Frame.flat g A' p) =
      InfinitesimalGaugeAlgebra.adjointAction (g p) (contract v (A' p)) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g p v * star (g p)) := by
  have hv : fderiv ℝ g p v = ∑ m, v m • fderiv ℝ g p (EuclideanSpace.single m 1) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v]
    simp [map_sum, map_smul]
  rw [hv]
  simp only [contract, gaugeTransform, Frame.directionalDeriv, Frame.basisVector, Frame.flat, PiLp.toLp_apply,
    ContinuousLinearMap.id_apply, smul_sub, Finset.sum_sub_distrib, map_sum, map_smul,
    Finset.sum_mul, smul_mul_assoc]

theorem segmentParallelTransport_gaugeTransform [Fact OrderedExponentialProperties] (A' : GaugePotential r s) (x y : RealFourSpace) (hA' : ContinuousOn A' (segment ℝ x y))
    (O : Set RealFourSpace) (g : RealFourSpace → GaugeAmbientAlgebra r s) (hO : IsOpen O) (hs : segment ℝ x y ⊆ O) (hg : IsSmoothUnitaryOn g O) :
    segmentParallelTransport (gaugeTransform Frame.flat g A') x y = g y * segmentParallelTransport A' x y * star (g x) := by
  have hl : ∀ σ ∈ Icc (0 : ℝ) 1, x + σ • (y - x) ∈ O :=
    fun σ hσ => hs (by rw [segment_eq_image']; exact ⟨σ, hσ, rfl⟩)
  have hb := continuousOn_segmentPotential A' x y hA'
  have H := ((Fact.out : OrderedExponentialProperties) r s _ hb).2.2.2.2.2 (fun σ => g (x + σ • (y - x)))
    (fun σ => fderiv ℝ g (x + σ • (y - x)) (y - x)) ?_ ?_
  · have e : (fun σ => InfinitesimalGaugeAlgebra.adjointAction (g (x + σ • (y - x))) (segmentPotential A' x y σ) -
        InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g (x + σ • (y - x)) (y - x) * star (g (x + σ • (y - x))))) =
        segmentPotential (gaugeTransform Frame.flat g A') x y := by
      funext σ; simp only [segmentPotential, contract_gaugeTransform]
    rw [e] at H
    rw [segmentParallelTransport_eq_parallelTransport, segmentParallelTransport_eq_parallelTransport, H]
    simp
  · intro σ hσ
    refine ⟨hg.mem_unitary _ (hl σ hσ), ?_⟩
    have hd : DifferentiableAt ℝ g (x + σ • (y - x)) :=
      (hg.contDiffOn.differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hl σ hσ))
    have hl' : HasDerivAt (fun σ : ℝ => x + σ • (y - x)) (y - x) σ := by
      simpa using ((hasDerivAt_id σ).smul_const (y - x)).const_add x
    exact (hd.hasFDerivAt.comp_hasDerivAt σ hl').hasDerivWithinAt
  · have hf := hg.contDiffOn.continuousOn_fderiv_of_isOpen hO (by simp)
    have : ContinuousOn (fun σ : ℝ => fderiv ℝ g (x + σ • (y - x))) (Icc 0 1) :=
      hf.comp (by fun_prop) (fun σ hσ => hl σ hσ)
    exact this.clm_apply continuousOn_const

end SegmentParallelTransport
theorem parallelTransportProperties_holds [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] : SegmentTransportProperties := by
  intro r s U A hU hc hA
  exact ⟨SegmentParallelTransport.segmentParallelTransport_groupoid_of_convex U A hc hA.continuousOn, SegmentParallelTransport.contDiffOn_segmentParallelTransport U A hU hc hA,
    fun x hx u => SegmentParallelTransport.hasLineDerivAt_segmentParallelTransport U A hU hc hA x hx u, fun A' x y hA1 hA2 =>
      ⟨SegmentParallelTransport.norm_segmentParallelTransport_sub_le A A' x y hA1 hA2, fun O g hO hs hg => SegmentParallelTransport.segmentParallelTransport_gaugeTransform A' x y hA2 O g hO hs hg⟩⟩

instance instFactParallelTransportProperties [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] : Fact SegmentTransportProperties :=
  ⟨parallelTransportProperties_holds⟩

end MonopoleEquations
