import MonopoleEquations.BubbleTreeModels.DensityAtomFamily
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace DensityAtomFamilyConvergence
variable {ι : Type} {r s : ℕ}

theorem eventually_forall_mem_of_isCompact {l : Filter ι} {K : Set RealFourSpace} (hK : IsCompact K) {P : ι → RealFourSpace → Prop}
    (hP : ∀ y ∈ K, ∀ᶠ z : ι × RealFourSpace in l ×ˢ 𝓝 y, P z.1 z.2) : ∀ᶠ x in l, ∀ y ∈ K, P x y := by
  simp only [← eventually_iSup, ← hK.prod_nhdsSet_eq_biSup] at hP
  exact hP.curry.mono fun _ h => h.self_of_nhdsSet

theorem exists_eventually_le_of_tendsto_prod_nhds {l : Filter ι} {K : Set RealFourSpace} (hK : IsCompact K) {F : ι → RealFourSpace → ℝ} {F0 : RealFourSpace → ℝ}
    (hF : ∀ u ∈ K, Tendsto (fun z : ι × RealFourSpace => F z.1 z.2) (l ×ˢ 𝓝 u) (𝓝 (F0 u)))
    (hc : ContinuousOn F0 K) : ∃ C, ∀ᶠ x in l, ∀ u ∈ K, F x u ≤ C := by
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨C0 + 1, eventually_forall_mem_of_isCompact hK fun u hu => ?_⟩
  have : F0 u < C0 + 1 := by
    have := (le_abs_self (F0 u)).trans (by simpa using hC0 u hu); linarith
  filter_upwards [(hF u hu).eventually (gt_mem_nhds this)] with z hz using hz.le

theorem eventually_abs_sub_lt_of_tendsto_prod_nhds {l : Filter ι} {K : Set RealFourSpace} (hK : IsCompact K) {F : ι → RealFourSpace → ℝ} {F0 : RealFourSpace → ℝ}
    (hF : ∀ u ∈ K, Tendsto (fun z : ι × RealFourSpace => F z.1 z.2) (l ×ˢ 𝓝 u) (𝓝 (F0 u)))
    (hc : ∀ u ∈ K, ContinuousAt F0 u) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in l, ∀ u ∈ K, |F x u - F0 u| < ε := by
  refine eventually_forall_mem_of_isCompact hK fun u hu => ?_
  have : Tendsto (fun z : ι × RealFourSpace => F z.1 z.2 - F0 z.2) (l ×ˢ 𝓝 u) (𝓝 (F0 u - F0 u)) :=
    (hF u hu).sub ((hc u hu).tendsto.comp tendsto_snd)
  rw [sub_self] at this
  filter_upwards [this.eventually (Metric.ball_mem_nhds 0 hε)] with z hz
  simpa [Real.dist_eq] using hz

theorem norm_iteratedFDeriv_zero_sub {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f g : RealFourSpace → W) (u : RealFourSpace) :
    ‖iteratedFDeriv ℝ 0 f u - iteratedFDeriv ℝ 0 g u‖ = ‖f u - g u‖ := by
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]

theorem norm_iteratedFDeriv_one_sub {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f g : RealFourSpace → W) (u : RealFourSpace) :
    ‖iteratedFDeriv ℝ 1 f u - iteratedFDeriv ℝ 1 g u‖ = ‖fderiv ℝ f u - fderiv ℝ g u‖ := by
  have e : ∀ h : RealFourSpace → W, iteratedFDeriv ℝ 1 h u =
      (continuousMultilinearCurryFin1 ℝ RealFourSpace W).symm (fderiv ℝ h u) := fun h => by
    ext m; simp [continuousMultilinearCurryFin1_symm_apply]
  rw [e f, e g, ← map_sub, LinearIsometryEquiv.norm_map]

theorem tendsto_and_fderiv_of_iteratedFDerivTwoDistBoundedOnCompacts {d : ℕ} {D : Set (StandardInnerSpace d)} {O : Set RealFourSpace} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : StandardInnerSpace d → RealFourSpace → W} (h : IteratedFDerivTwoDistBoundedOnCompacts D O f) (hO : IsOpen O) {x0 : StandardInnerSpace d} (hx0 : x0 ∈ D) {u0 : RealFourSpace}
    (hu0 : u0 ∈ O) (hc : ContDiffOn ℝ 1 (f x0) O) :
    Tendsto (fun z : StandardInnerSpace d × RealFourSpace => f z.1 z.2) (𝓝[D] x0 ×ˢ 𝓝 u0) (𝓝 (f x0 u0)) ∧
    Tendsto (fun z : StandardInnerSpace d × RealFourSpace => fderiv ℝ (f z.1) z.2) (𝓝[D] x0 ×ˢ 𝓝 u0) (𝓝 (fderiv ℝ (f x0) u0)) := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO u0 hu0
  have hL : closedBall u0 (ε / 2) ⊆ O := (closedBall_subset_ball (half_lt_self hε)).trans hb
  obtain ⟨C, hC⟩ := h _ hL (isCompact_closedBall _ _)
  have ev : ∀ᶠ z : StandardInnerSpace d × RealFourSpace in 𝓝[D] x0 ×ˢ 𝓝 u0, z ∈ D ×ˢ closedBall u0 (ε / 2) :=
    prod_mem_prod self_mem_nhdsWithin (closedBall_mem_nhds u0 (half_pos hε))
  have hd : Tendsto (fun z : StandardInnerSpace d × RealFourSpace => C * dist z.1 x0) (𝓝[D] x0 ×ˢ 𝓝 u0) (𝓝 0) := by
    have : Tendsto (fun z : StandardInnerSpace d × RealFourSpace => z.1) (𝓝[D] x0 ×ˢ 𝓝 u0) (𝓝 x0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have h2 := (this.dist (tendsto_const_nhds (x := x0))).const_mul C
    simpa using h2
  have hO0 : O ∈ 𝓝 u0 := hO.mem_nhds hu0
  constructor
  · have h1 : Tendsto (fun z : StandardInnerSpace d × RealFourSpace => f z.1 z.2 - f x0 z.2) (𝓝[D] x0 ×ˢ 𝓝 u0) (𝓝 0) :=
      squeeze_zero_norm' (ev.mono fun z hz => by
        have := hC z.1 hz.1 x0 hx0 z.2 hz.2 0 (by norm_num)
        rwa [norm_iteratedFDeriv_zero_sub] at this) hd
    have h2 : Tendsto (fun z : StandardInnerSpace d × RealFourSpace => f x0 z.2) (𝓝[D] x0 ×ˢ 𝓝 u0) (𝓝 (f x0 u0)) :=
      (hc.continuousOn.continuousAt hO0).tendsto.comp tendsto_snd
    simpa using h1.add h2
  · have h1 : Tendsto (fun z : StandardInnerSpace d × RealFourSpace => fderiv ℝ (f z.1) z.2 - fderiv ℝ (f x0) z.2)
        (𝓝[D] x0 ×ˢ 𝓝 u0) (𝓝 0) :=
      squeeze_zero_norm' (ev.mono fun z hz => by
        have := hC z.1 hz.1 x0 hx0 z.2 hz.2 1 (by norm_num)
        rwa [norm_iteratedFDeriv_one_sub] at this) hd
    have h2 : Tendsto (fun z : StandardInnerSpace d × RealFourSpace => fderiv ℝ (f x0) z.2) (𝓝[D] x0 ×ˢ 𝓝 u0)
        (𝓝 (fderiv ℝ (f x0) u0)) :=
      ((hc.continuousOn_fderiv_of_isOpen hO le_rfl).continuousAt hO0).tendsto.comp tendsto_snd
    simpa using h1.add h2

theorem det_ne_zero_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (h : L.IsInvertible) : L.det ≠ 0 := by
  obtain ⟨M, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero

theorem eventually_abs_setIntegral_sub_le {l : Filter ι} {K : Set RealFourSpace} (hK : IsCompact K) {F : ι → RealFourSpace → ℝ} {F0 : RealFourSpace → ℝ}
    (hF : ∀ u ∈ K, Tendsto (fun z : ι × RealFourSpace => F z.1 z.2) (l ×ˢ 𝓝 u) (𝓝 (F0 u)))
    (hc : ∀ u ∈ K, ContinuousAt F0 u) (hi : ∀ᶠ x in l, IntegrableOn (F x) K) (hi0 : IntegrableOn F0 K)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in l, |(∫ u in K, F x u) - ∫ u in K, F0 u| ≤ ε * (volume : Measure RealFourSpace).real K := by
  filter_upwards [eventually_abs_sub_lt_of_tendsto_prod_nhds hK hF hc ε hε, hi] with x hx hix
  rw [← integral_sub hix hi0]
  have := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure RealFourSpace)) (s := K)
    (f := fun u : RealFourSpace => F x u - F0 u) hK.measure_lt_top fun u hu => by
      rw [Real.norm_eq_abs]; exact (hx u hu).le
  rwa [Real.norm_eq_abs] at this

theorem frame_continuousAt_of_contDiffOn {O : Set RealFourSpace} (hO : IsOpen O) {e : ℝ → Frame}
    (he : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) (univ ×ˢ O))
    (hinv : ∀ t, ∀ u ∈ O, (e t u).IsInvertible) {t0 : ℝ} {u0 : RealFourSpace} (hu0 : u0 ∈ O) :
    ContinuousAt (fun z : ℝ × RealFourSpace => e z.1 z.2) (t0, u0) ∧
    (∀ i, ContinuousAt (fun z : ℝ × RealFourSpace => (e z.1).basisVector i z.2) (t0, u0)) ∧
    (∀ i j k, ContinuousAt (fun z : ℝ × RealFourSpace => (e z.1).structureCoeff i j k z.2) (t0, u0)) ∧
    ContinuousAt (fun z : ℝ × RealFourSpace => (e z.1).volumeDensity z.2) (t0, u0) := by
  have hU : IsOpen (univ ×ˢ O) := (isOpen_univ (X := ℝ)).prod hO
  have hmem : ((t0, u0) : ℝ × RealFourSpace) ∈ univ ×ˢ O := ⟨trivial, hu0⟩
  have hE : ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) (t0, u0) := he.contDiffAt (hU.mem_nhds hmem)
  have c0 := hE.continuousAt
  have hvec : ∀ i, ContDiffAt ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).basisVector i z.2) (t0, u0) := fun i =>
    hE.clm_apply contDiffAt_const
  have hD : ∀ j, ContinuousAt (fun z : ℝ × RealFourSpace => fderiv ℝ ((e z.1).basisVector j) z.2) (t0, u0) := fun j => by
    have h1 : ContDiffAt ℝ ∞ (Function.uncurry fun (z : ℝ × RealFourSpace) (u : RealFourSpace) => (e z.1).basisVector j u)
        ((t0, u0), u0) := by
      have : ContDiffAt ℝ ∞ (fun w : (ℝ × RealFourSpace) × RealFourSpace => (w.1.1, w.2)) ((t0, u0), u0) := by fun_prop
      exact (hvec j).comp ((t0, u0), u0) this
    exact (ContDiffAt.fderiv (m := 0) h1 contDiffAt_snd (by simp)).continuousAt
  have hbr : ∀ i j, ContinuousAt (fun z : ℝ × RealFourSpace =>
      VectorField.lieBracket ℝ ((e z.1).basisVector i) ((e z.1).basisVector j) z.2) (t0, u0) := fun i j => by
    simp only [VectorField.lieBracket]
    exact ((hD j).clm_apply (hvec i).continuousAt).sub ((hD i).clm_apply (hvec j).continuousAt)
  have hinvc : ContinuousAt (fun z : ℝ × RealFourSpace => (e z.1 z.2).inverse) (t0, u0) := by
    obtain ⟨M, hM⟩ := hinv t0 u0 hu0
    have := (contDiffAt_map_inverse (n := 0) M).continuousAt
    rw [hM] at this
    exact ContinuousAt.comp (g := ContinuousLinearMap.inverse) (f := fun z : ℝ × RealFourSpace => e z.1 z.2)
      (x := (t0, u0)) this c0
  refine ⟨c0, fun i => (hvec i).continuousAt, fun i j k => ?_, ?_⟩
  · simp only [Frame.structureCoeff, Frame.coframe]
    exact (PiLp.continuous_apply 2 _ k).continuousAt.comp (hinvc.clm_apply (hbr i j))
  · simp only [Frame.volumeDensity]
    exact ((ContinuousLinearMap.continuous_det.continuousAt.comp c0).abs).inv₀
      (abs_ne_zero.2 (det_ne_zero_of_isInvertible (hinv t0 u0 hu0)))

def curvatureInFrame (V : Fin 4 → RealFourSpace) (c : Fin 4 → Fin 4 → Fin 4 → ℝ) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s))
    (dA : RealFourSpace →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)) :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
    dA (V i) j - dA (V j) i + InfinitesimalGaugeAlgebra.bracket (a i) (a j) - ∑ k, c i j k • a k

theorem continuous_curvatureInFrame : Continuous fun p : (Fin 4 → RealFourSpace) × (Fin 4 → Fin 4 → Fin 4 → ℝ) × CotangentTensor (InfinitesimalGaugeAlgebra r s) ×
    (RealFourSpace →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) => curvatureInFrame p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold curvatureInFrame
  fun_prop

theorem fieldStrength_eq_curvatureInFrame (e : Frame) (A : GaugePotential r s) (u : RealFourSpace) (hA : DifferentiableAt ℝ A u) :
    fieldStrength e A u = curvatureInFrame (fun i => e.basisVector i u) (fun i j k => e.structureCoeff i j k u) (A u) (fderiv ℝ A u) := by
  have h : ∀ j, fderiv ℝ (fun y => A y j) u = (PiLp.proj 2 (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s) j).comp
      (fderiv ℝ A u) := fun j => by
    have := ((PiLp.proj 2 (fun _ : Fin 4 => InfinitesimalGaugeAlgebra r s) j).hasFDerivAt (x := A u)).comp u hA.hasFDerivAt
    exact this.fderiv
  unfold fieldStrength curvatureInFrame Frame.directionalDeriv
  simp only [h]
  rfl

theorem tendsto_fieldStrength {α : Type} {L : Filter α} {e : α → Frame} {A : α → GaugePotential r s} {u : α → RealFourSpace}
    {e0 : Frame} {A0 : GaugePotential r s} {u0 : RealFourSpace} (hd : ∀ᶠ a in L, DifferentiableAt ℝ (A a) (u a))
    (hd0 : DifferentiableAt ℝ A0 u0) (hv : ∀ i, Tendsto (fun a => (e a).basisVector i (u a)) L (𝓝 (e0.basisVector i u0)))
    (hc : ∀ i j k, Tendsto (fun a => (e a).structureCoeff i j k (u a)) L (𝓝 (e0.structureCoeff i j k u0)))
    (hA : Tendsto (fun a => A a (u a)) L (𝓝 (A0 u0)))
    (hdA : Tendsto (fun a => fderiv ℝ (A a) (u a)) L (𝓝 (fderiv ℝ A0 u0))) :
    Tendsto (fun a => fieldStrength (e a) (A a) (u a)) L (𝓝 (fieldStrength e0 A0 u0)) := by
  have hp : Tendsto (fun a => ((fun i => (e a).basisVector i (u a)), (fun i j k => (e a).structureCoeff i j k (u a)),
      A a (u a), fderiv ℝ (A a) (u a))) L
      (𝓝 ((fun i => e0.basisVector i u0), (fun i j k => e0.structureCoeff i j k u0), A0 u0, fderiv ℝ A0 u0)) :=
    (tendsto_pi_nhds.2 hv).prodMk_nhds ((tendsto_pi_nhds.2 fun i =>
      tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => hc i j k).prodMk_nhds (hA.prodMk_nhds hdA))
  have h2 := (continuous_curvatureInFrame (r := r) (s := s)).continuousAt.tendsto.comp hp
  rw [fieldStrength_eq_curvatureInFrame _ _ _ hd0]
  exact h2.congr' (hd.mono fun a h => (fieldStrength_eq_curvatureInFrame _ _ _ h).symm)

theorem tendsto_antiSelfDualEnergyDensity_of_tendsto_fieldStrength {α : Type} {L : Filter α} {e : α → Frame} {A : α → GaugePotential r s} {u : α → RealFourSpace}
    {e0 : Frame} {A0 : GaugePotential r s} {u0 : RealFourSpace}
    (h : Tendsto (fun a => fieldStrength (e a) (A a) (u a)) L (𝓝 (fieldStrength e0 A0 u0))) :
    Tendsto (fun a => antiSelfDualEnergyDensity (e a) (A a) (u a)) L (𝓝 (antiSelfDualEnergyDensity e0 A0 u0)) := by
  unfold antiSelfDualEnergyDensity antiSelfDualFieldStrength
  exact ((((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.tendsto _).comp h).norm).pow 2

end DensityAtomFamilyConvergence
end MonopoleEquations
