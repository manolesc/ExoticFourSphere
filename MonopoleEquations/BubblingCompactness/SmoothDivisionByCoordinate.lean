import Mathlib
import MonopoleEquations.RoundFourSphere.WeightedSectionStatements
open scoped ContDiff Topology Interval
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace ParametricIntervalIntegral

section
variable {H A : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

def partialFDerivSnd (F : ℝ × H → A) (p : ℝ × H) : H →L[ℝ] A := fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ ℝ H

theorem hasFDerivAt_partialFDerivSnd {F : ℝ × H → A} {O : Set (ℝ × H)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) {t : ℝ} {x : H} (h : (t, x) ∈ O) :
    HasFDerivAt (fun y => F (t, y)) (partialFDerivSnd F (t, x)) x := by
  have hd : DifferentiableAt ℝ F (t, x) :=
    (hF.contDiffAt (hO.mem_nhds h)).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

theorem contDiffOn_partialFDerivSnd {F : ℝ × H → A} {O : Set (ℝ × H)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) : ContDiffOn ℝ ∞ (partialFDerivSnd F) O :=
  (hF.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_comp contDiffOn_const

theorem hasFDerivAt_intervalIntegral {F : ℝ × H → A} {O : Set (ℝ × H)} {U : Set H} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) (hUO : Icc (0:ℝ) 1 ×ˢ U ⊆ O) {x : H} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, F (t, y)) (∫ t in (0:ℝ)..1, partialFDerivSnd F (t, x)) x := by
  obtain ⟨u, v, -, hv, hu, hxv, huv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hO
    (by rintro ⟨t, y⟩ ⟨ht, hy⟩; rw [mem_singleton_iff] at hy; subst hy; exact hUO ⟨ht, hx⟩)
  obtain ⟨ε, hε, hεv⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hxv rfl))
  have hK : Icc (0:ℝ) 1 ×ˢ Metric.closedBall x ε ⊆ O := fun p hp => huv ⟨hu hp.1, hεv hp.2⟩
  have hKc : IsCompact (Icc (0:ℝ) 1 ×ˢ Metric.closedBall x ε) :=
    isCompact_Icc.prod (isCompact_closedBall x ε)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn ((contDiffOn_partialFDerivSnd hO hF).continuousOn.mono hK)
  have hcont : ∀ y ∈ Metric.closedBall x ε, ContinuousOn (fun t : ℝ => F (t, y)) (Icc 0 1) :=
    fun y hy => hF.continuousOn.comp (Continuous.continuousOn (by fun_prop))
      (fun t ht => hK ⟨ht, hy⟩)
  have hcont' : ContinuousOn (fun t : ℝ => partialFDerivSnd F (t, x)) (Icc 0 1) :=
    (contDiffOn_partialFDerivSnd hO hF).continuousOn.comp (Continuous.continuousOn (by fun_prop))
      (fun t ht => hK ⟨ht, Metric.mem_closedBall_self hε.le⟩)
  have hI : Ι (0:ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => F (t, y)) (F' := fun y t => partialFDerivSnd F (t, y)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x hε) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [Metric.closedBall_mem_nhds x hε] with y hy
    exact ((hcont y hy).mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact (hcont x (Metric.mem_closedBall_self hε.le)).intervalIntegrable_of_Icc zero_le_one
  · exact (hcont'.mono hI).aestronglyMeasurable measurableSet_uIoc
  · exact Filter.Eventually.of_forall fun t ht y hy => hC _ ⟨hI ht, hy⟩
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t ht y hy => hasFDerivAt_partialFDerivSnd hO hF (hK ⟨hI ht, hy⟩)

theorem contDiffOn_intervalIntegral_nat (n : ℕ) : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] {F : ℝ × H → A} {O : Set (ℝ × H)} {U : Set H}, IsOpen O → IsOpen U →
    ContDiffOn ℝ ∞ F O → Icc (0:ℝ) 1 ×ˢ U ⊆ O →
    ContDiffOn ℝ n (fun y => ∫ t in (0:ℝ)..1, F (t, y)) U := by
  induction n with
  | zero =>
    intro A _ _ _ F O U hO hU hF hUO
    exact contDiffOn_zero.2 fun x hx =>
      (hasFDerivAt_intervalIntegral hO hF hUO hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro A _ _ _ F O U hO hU hF hUO
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hasFDerivAt_intervalIntegral hO hF hUO hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih hO hU (contDiffOn_partialFDerivSnd hO hF) hUO).congr fun x hx =>
      (hasFDerivAt_intervalIntegral hO hF hUO hx).fderiv

theorem contDiffOn_intervalIntegral {F : ℝ × H → A} {O : Set (ℝ × H)} {U : Set H} (hO : IsOpen O)
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F O) (hUO : Icc (0:ℝ) 1 ×ˢ U ⊆ O) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in (0:ℝ)..1, F (t, y)) U :=
  contDiffOn_infty.2 fun n => contDiffOn_intervalIntegral_nat n hO hU hF hUO
end

end ParametricIntervalIntegral
open ParametricIntervalIntegral

theorem smoothDivisionByCoordinate : SmoothDivisionByCoordinate := by
  intro W _ _ _ χ f hχ hf hχf
  let L : RealFourSpace →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
  have hL : ∀ w : RealFourSpace, L w = w 0 := fun w => rfl
  let e0 : RealFourSpace := EuclideanSpace.single 0 1
  let e1 : RealFourSpace := EuclideanSpace.single 1 1
  have hLe0 : L e0 = 1 := by simp [hL, e0]
  have hz : ∀ v : RealFourSpace, L v = 0 → χ v = 0 := by
    intro v hv
    by_cases h : v = 0
    · subst h
      have hc : Tendsto (fun t : ℝ => χ (t • e1)) (𝓝[≠] 0) (𝓝 (χ 0)) := by
        have : Tendsto (fun t : ℝ => χ (t • e1)) (𝓝 0) (𝓝 (χ ((0:ℝ) • e1))) :=
          ((hχ.continuous.comp (continuous_id.smul continuous_const)).tendsto 0)
        rw [zero_smul] at this; exact this.mono_left nhdsWithin_le_nhds
      have h0 : ∀ t : ℝ, t ≠ 0 → χ (t • e1) = 0 := by
        intro t ht
        have hne : t • e1 ≠ 0 := by
          intro h; apply ht
          have := congrArg (fun v : RealFourSpace => v 1) h
          simpa [e1] using this
        rw [hχf _ hne]; simp [e1]
      exact tendsto_nhds_unique hc (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun t ht => (h0 t ht).symm))
    · rw [hχf v h, ← hL, hv, zero_smul]
  have hd : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (m := ∞) (by simp)
  let γ : ℝ × RealFourSpace → RealFourSpace := fun p => p.2 + (p.1 - 1) • (L p.2 • e0)
  have hγ : ContDiff ℝ ∞ γ :=
    contDiff_snd.add ((contDiff_fst.sub contDiff_const).smul
      ((L.contDiff.comp contDiff_snd).smul contDiff_const))
  let F : ℝ × RealFourSpace → W := fun p => fderiv ℝ χ (γ p) e0
  have hF : ContDiff ℝ ∞ F := (hd.comp hγ).clm_apply contDiff_const
  let f' : RealFourSpace → W := fun w => ∫ t in (0:ℝ)..1, F (t, w)
  have hf' : ContDiff ℝ ∞ f' := contDiffOn_univ.1
    (contDiffOn_intervalIntegral isOpen_univ isOpen_univ hF.contDiffOn (subset_univ _))
  have hmain : ∀ w, L w • f' w = χ w := by
    intro w
    have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => χ (γ (t, w))) (L w • F (t, w)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => γ (t, w)) ((1 : ℝ) • (L w • e0)) t :=
        (((hasDerivAt_id t).sub_const 1).smul_const (L w • e0)).const_add w
      have h2 := (hχ.differentiable (by simp) (γ (t, w))).hasFDerivAt.comp_hasDerivAt t h1
      simpa [F, map_smul, Function.comp_def] using h2
    have hI : IntervalIntegrable (fun t : ℝ => L w • F (t, w)) volume 0 1 :=
      (Continuous.intervalIntegrable (by
        exact continuous_const.smul (hF.continuous.comp (continuous_id.prodMk continuous_const))) 0 1)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) hI
    rw [intervalIntegral.integral_smul] at this
    have hγ1 : γ (1, w) = w := by simp [γ]
    have hγ0 : χ (γ (0, w)) = 0 := hz _ (by simp [γ, hLe0])
    rw [hγ1, hγ0, sub_zero] at this
    exact this
  refine ⟨f', hf', fun w hw => ?_⟩
  have hw : w ≠ 0 := hw
  have hoff : ∀ v : RealFourSpace, L v ≠ 0 → f' v = f v := by
    intro v hv
    have hv0 : v ≠ 0 := by rintro rfl; exact hv (map_zero L)
    apply smul_right_injective W hv
    simp only
    rw [hmain v, hχf v hv0, hL]
  by_cases h : L w = 0
  · let c : ℝ → RealFourSpace := fun s => w + s • e0
    have hc : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
    have hc0 : c 0 = w := by simp [c]
    have hcL : ∀ s, L (c s) = s := by intro s; simp [c, h, hLe0]
    have t1 : Tendsto (fun s => f' (c s)) (𝓝[≠] 0) (𝓝 (f' w)) := by
      have := (hf'.continuous.comp hc).tendsto 0
      simp only [Function.comp_def, hc0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun s => f (c s)) (𝓝[≠] 0) (𝓝 (f w)) := by
      have hfa : ContinuousAt f w := hf.continuousAt (isOpen_compl_singleton.mem_nhds hw)
      have := hfa.tendsto.comp ((hc.tendsto 0).trans (by rw [hc0]))
      exact this.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique t1 (t2.congr' (eventually_nhdsWithin_of_forall fun s hs =>
      (hoff _ (by rw [hcL]; exact hs)).symm))
  · exact hoff w h

instance instFactSmoothDivisionByCoordinate : Fact SmoothDivisionByCoordinate := ⟨smoothDivisionByCoordinate⟩

end MonopoleEquations
