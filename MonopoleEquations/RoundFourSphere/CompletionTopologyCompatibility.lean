import MonopoleEquations.RoundFourSphere.ModuliChartStatements
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConnectionSectionTopology

section
variable {ι W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W']

theorem tendstoSmoothLocally_sub_zero {l : Filter ι} {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hg : ContDiff ℝ ∞ g) (h : TendstoSmoothLocally l univ f g) : TendstoSmoothLocally l univ (fun n y => f n y - g y) 0 := by
  refine ⟨isOpen_univ, contDiffOn_const, fun x _ k => ?_⟩
  obtain ⟨ρ, hρ, H⟩ := h.tendsto_iteratedFDeriv x (mem_univ x) k
  refine ⟨ρ, hρ, fun ε hε => (H ε hε).mono fun n hn => ⟨((hf n).sub hg).contDiffOn, fun j hj y hy => ?_⟩⟩
  have e1 : iteratedFDeriv ℝ j (fun y => f n y - g y) y =
      iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y :=
    iteratedFDeriv_sub_apply ((hf n).contDiffAt.of_le (by exact_mod_cast le_top))
      (hg.contDiffAt.of_le (by exact_mod_cast le_top))
  have e2 : iteratedFDeriv ℝ j (0 : RealFourSpace → W) y = 0 := by
    rw [show (0 : RealFourSpace → W) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]; rfl
  rw [e1, e2, sub_zero]
  exact hn.2 j hj y hy

theorem tendstoSmoothLocally_clm_apply_zero {l : Filter ι} (F : RealFourSpace → W →L[ℝ] W') (hF : ContDiff ℝ ∞ F) {g : ι → RealFourSpace → W}
    (hg : ∀ n, ContDiff ℝ ∞ (g n)) (h : TendstoSmoothLocally l univ g 0) :
    TendstoSmoothLocally l univ (fun n y => F y (g n y)) 0 := by
  have e0 : ∀ (j : ℕ) (y : RealFourSpace), iteratedFDeriv ℝ j (0 : RealFourSpace → W) y = 0 := fun j y => by
    rw [show (0 : RealFourSpace → W) = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]; rfl
  have e0' : ∀ (j : ℕ) (y : RealFourSpace), iteratedFDeriv ℝ j (0 : RealFourSpace → W') y = 0 := fun j y => by
    rw [show (0 : RealFourSpace → W') = fun _ => 0 from rfl, iteratedFDeriv_fun_zero]; rfl
  refine ⟨isOpen_univ, contDiffOn_const, fun x _ k => ?_⟩
  obtain ⟨ρ, hρ, H⟩ := h.tendsto_iteratedFDeriv x (mem_univ x) k
  have hc : ∀ i : ℕ, ∃ M, ∀ y ∈ closedBall x ρ, ‖iteratedFDeriv ℝ i F y‖ ≤ M := fun i =>
    (isCompact_closedBall x ρ).exists_bound_of_continuousOn
      (hF.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose M hM using hc
  set Mt : ℝ := ∑ i ∈ Finset.range (k + 1), |M i| with hMt
  have hMt0 : 0 ≤ Mt := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hMi : ∀ i ≤ k, ∀ y ∈ ball x ρ, ‖iteratedFDeriv ℝ i F y‖ ≤ Mt := fun i hi y hy =>
    (hM i y (ball_subset_closedBall hy)).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
  refine ⟨ρ, hρ, fun ε hε => ?_⟩
  have hK : (0 : ℝ) < 2 ^ k * (Mt + 1) := by positivity
  refine (H (ε / (2 ^ k * (Mt + 1))) (div_pos hε hK)).mono fun n hn =>
    ⟨(hF.clm_apply (hg n)).contDiffOn, fun j hj y hy => ?_⟩
  rw [e0', sub_zero]
  set B := ContinuousLinearMap.id ℝ (W →L[ℝ] W')
  have hB := B.norm_iteratedFDeriv_le_of_bilinear hF (hg n) y (n := j) (by exact_mod_cast le_top)
  have hB1 : ‖B‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  set ε' := ε / (2 ^ k * (Mt + 1))
  have hε' : 0 ≤ ε' := (div_pos hε hK).le
  have hterm : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i F y‖ *
      ‖iteratedFDeriv ℝ (j - i) (g n) y‖ ≤ (j.choose i : ℝ) * Mt * ε' := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := hMi i (hij.trans hj) y hy
    have h2 := hn.2 (j - i) ((Nat.sub_le j i).trans hj) y hy
    rw [e0, sub_zero] at h2
    gcongr
  have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Mt * ε' = 2 ^ j * Mt * ε' := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 2
    exact_mod_cast Nat.sum_range_choose j
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i F y‖ *
      ‖iteratedFDeriv ℝ (j - i) (g n) y‖ := Finset.sum_nonneg fun i _ => by positivity
  calc ‖iteratedFDeriv ℝ j (fun y => F y (g n y)) y‖
      ≤ ‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i F y‖ *
        ‖iteratedFDeriv ℝ (j - i) (g n) y‖ := hB
    _ ≤ 1 * (2 ^ j * Mt * ε') := by
        gcongr
        exact (Finset.sum_le_sum hterm).trans hsum.le
    _ ≤ 2 ^ k * (Mt + 1) * ε' := by
        rw [one_mul]
        have : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
        gcongr
        linarith
    _ = ε := by simp only [ε']; field_simp
end


section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {T : InversionChartPair X} {r s : ℕ} {v : TwoChartConnection r s}

def conformalInl (r s : ℕ) (y : RealFourSpace) : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] ConfigurationFibre r s ZeroDimensionalInnerProductSpace :=
  roundConformalFactor y • orthogonalSumProd (ContinuousLinearMap.id ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s))) 0

theorem roundConformalFactor_pos (y : RealFourSpace) : 0 < roundConformalFactor y := by unfold roundConformalFactor; positivity

theorem contDiff_roundConformalFactor : ContDiff ℝ ∞ roundConformalFactor := by
  unfold roundConformalFactor; exact (contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2

theorem contDiff_conformalInl : ContDiff ℝ ∞ (conformalInl r s) := by
  unfold conformalInl; exact contDiff_roundConformalFactor.smul contDiff_const

theorem zeroDimensionalInnerProductSpace_eq (a b : ZeroDimensionalInnerProductSpace) : a = b := by ext i; exact i.elim0

theorem zeroRepresentation_valid (r s : ℕ) : (zeroRepresentation r s).IsQuaternionicUnitary := by
  have hE : ∀ f g : ZeroDimensionalInnerProductSpace →L[ℝ] ZeroDimensionalInnerProductSpace, f = g := fun f g => ContinuousLinearMap.ext fun _ => zeroDimensionalInnerProductSpace_eq _ _
  have hI : ∀ a b : ZeroDimensionalInnerProductSpace, ⟪a, b⟫ = 0 := fun a b => by rw [zeroDimensionalInnerProductSpace_eq a 0, inner_zero_left]
  refine ⟨hE _ _, fun _ _ => hE _ _, fun _ _ _ => by rw [hI, hI], ?_, hE _ _, fun _ _ => hE _ _,
    fun _ _ _ => by rw [hI, hI], fun _ _ => hE _ _⟩
  exact contDiff_const

theorem configurationFibre_eq_inl_fst (w : ConfigurationFibre r s ZeroDimensionalInnerProductSpace) : w = orthogonalSumProd (ContinuousLinearMap.id ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s))) 0 w.fst := by
  rw [WithLp.ext_iff]
  refine Prod.ext ?_ (zeroDimensionalInnerProductSpace_eq _ _)
  simp [orthogonalSumProd]

theorem section_originChart_eq_conformalInl_sub (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) (y : RealFourSpace) :
    u.1 T.originChartIndex y = conformalInl r s y ((Γ.connectionOfSection u).potential y - v.potential y) := by
  have h : (Γ.connectionOfSection u).potential y - v.potential y = (roundConformalFactor y)⁻¹ • (u.1 T.originChartIndex y).fst := by
    show v.potential y + (roundConformalFactor y)⁻¹ • (u.1 T.originChartIndex y).fst - v.potential y = _
    abel
  rw [h, conformalInl, smul_apply, map_smul, smul_smul, mul_inv_cancel₀ (roundConformalFactor_pos y).ne',
    one_smul]
  exact configurationFibre_eq_inl_fst _

theorem section_infinityChart_eq_conformalInl_sub (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) (y : RealFourSpace) :
    u.1 T.infinityChartIndex y = conformalInl r s y ((Γ.connectionOfSection u).potentialAtInfinity y - v.potentialAtInfinity y) := by
  have h : (Γ.connectionOfSection u).potentialAtInfinity y - v.potentialAtInfinity y = (roundConformalFactor y)⁻¹ • (u.1 T.infinityChartIndex y).fst := by
    show v.potentialAtInfinity y + (roundConformalFactor y)⁻¹ • (u.1 T.infinityChartIndex y).fst - v.potentialAtInfinity y = _
    abel
  rw [h, conformalInl, smul_apply, map_smul, smul_smul, mul_inv_cancel₀ (roundConformalFactor_pos y).ne',
    one_smul]
  exact configurationFibre_eq_inl_fst _

theorem contDiff_smoothConfigSections_apply (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) (a : Fin T.toFiniteAtlas.numCharts) : ContDiff ℝ ∞ (u.1 a) := by
  have h := u.2.1.1 a
  have hU : T.toFiniteAtlas.chartTarget a = univ := T.chart_target_eq_univ a
  rw [hU] at h
  exact contDiffOn_univ.1 h

theorem eq_originChartIndex_or_eq_infinityChartIndex (T : InversionChartPair X) (a : Fin T.toFiniteAtlas.numCharts) : a = T.originChartIndex ∨ a = T.infinityChartIndex := by
  rcases a with ⟨k, hk⟩
  have hk' : k < 2 := hk
  interval_cases k
  · left; rfl
  · right; rfl

theorem contDiff_connectionOfSection_potential (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) : ContDiff ℝ ∞ (Γ.connectionOfSection u).potential := by
  have h : (Γ.connectionOfSection u).potential = fun y => v.potential y + (roundConformalFactor y)⁻¹ • orthogonalSumFst _ _ (u.1 T.originChartIndex y) := rfl
  rw [h]
  exact hv.contDiff_potential.add ((contDiff_roundConformalFactor.inv fun y => (roundConformalFactor_pos y).ne').smul
    (contDiff_const.clm_apply (contDiff_smoothConfigSections_apply Γ u T.originChartIndex)))

theorem contDiff_connectionOfSection_potentialAtInfinity (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) (u : Γ.smoothConfigSections) : ContDiff ℝ ∞ (Γ.connectionOfSection u).potentialAtInfinity := by
  have h : (Γ.connectionOfSection u).potentialAtInfinity = fun y => v.potentialAtInfinity y + (roundConformalFactor y)⁻¹ • orthogonalSumFst _ _ (u.1 T.infinityChartIndex y) := rfl
  rw [h]
  exact hv.contDiff_potentialAtInfinity.add ((contDiff_roundConformalFactor.inv fun y => (roundConformalFactor_pos y).ne').smul
    (contDiff_const.clm_apply (contDiff_smoothConfigSections_apply Γ u T.infinityChartIndex)))

theorem configCocycle_valid [Fact BundleCocyclesOrthogonal] (Γ : AntiSelfDualGaugeSystem v T) : Γ.bundleData.bundle.configCocycle.IsOrthogonalCocycle :=
  ((Fact.out : BundleCocyclesOrthogonal) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) (zeroRepresentation_valid r s) Γ.bundleData.bundle).1

def inverseConformalFst (r s : ℕ) (y : RealFourSpace) : ConfigurationFibre r s ZeroDimensionalInnerProductSpace →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s) := (roundConformalFactor y)⁻¹ • orthogonalSumFst _ _

theorem contDiff_inverseConformalFst : ContDiff ℝ ∞ (inverseConformalFst r s) := by
  unfold inverseConformalFst; exact (contDiff_roundConformalFactor.inv fun y => (roundConformalFactor_pos y).ne').smul contDiff_const

theorem connectionOfSection_potential_sub (Γ : AntiSelfDualGaugeSystem v T) (u u' : Γ.smoothConfigSections) :
    (fun y => (Γ.connectionOfSection u).potential y - (Γ.connectionOfSection u').potential y) = fun y => inverseConformalFst r s y ((u - u').1 T.originChartIndex y) := by
  funext y
  show v.potential y + (roundConformalFactor y)⁻¹ • (u.1 T.originChartIndex y).fst - (v.potential y + (roundConformalFactor y)⁻¹ • (u'.1 T.originChartIndex y).fst) = _
  simp only [inverseConformalFst, smul_apply, Submodule.coe_sub, Pi.sub_apply, map_sub]
  change _ = (roundConformalFactor y)⁻¹ • (u.1 T.originChartIndex y).fst - (roundConformalFactor y)⁻¹ • (u'.1 T.originChartIndex y).fst
  abel

theorem connectionOfSection_potentialAtInfinity_sub (Γ : AntiSelfDualGaugeSystem v T) (u u' : Γ.smoothConfigSections) :
    (fun y => (Γ.connectionOfSection u).potentialAtInfinity y - (Γ.connectionOfSection u').potentialAtInfinity y) = fun y => inverseConformalFst r s y ((u - u').1 T.infinityChartIndex y) := by
  funext y
  show v.potentialAtInfinity y + (roundConformalFactor y)⁻¹ • (u.1 T.infinityChartIndex y).fst - (v.potentialAtInfinity y + (roundConformalFactor y)⁻¹ • (u'.1 T.infinityChartIndex y).fst) = _
  simp only [inverseConformalFst, smul_apply, Submodule.coe_sub, Pi.sub_apply, map_sub]
  change _ = (roundConformalFactor y)⁻¹ • (u.1 T.infinityChartIndex y).fst - (roundConformalFactor y)⁻¹ • (u'.1 T.infinityChartIndex y).fst
  abel

set_option maxHeartbeats 1600000 in
theorem exists_norm_iteratedFDeriv_connectionOfSection_sub_le [Fact HigherNormJetBoundAndConvergence] [Fact BundleCocyclesOrthogonal] (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) (L : Set RealFourSpace) (hL : IsCompact L) :
    ∃ C, ∀ u u' : Γ.smoothConfigSections, ∀ y ∈ L, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (Γ.connectionOfSection u).potential y - iteratedFDeriv ℝ j (Γ.connectionOfSection u').potential y‖ ≤ C * ‖Γ.toConfigCompletion u - Γ.toConfigCompletion u'‖ ∧
      ‖iteratedFDeriv ℝ j (Γ.connectionOfSection u).potentialAtInfinity y - iteratedFDeriv ℝ j (Γ.connectionOfSection u').potentialAtInfinity y‖ ≤ C * ‖Γ.toConfigCompletion u - Γ.toConfigCompletion u'‖ := by
  have hJ := ((Fact.out : HigherNormJetBoundAndConvergence) X T _ Γ.bundleData.bundle.configCocycle Γ.scaledSystem.configScale (configCocycle_valid Γ) Γ.isGeodesic.configScale_isEquivalentToCoordinateNorm).1
  obtain ⟨C0, h0⟩ := hJ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (inverseConformalFst r s) T.originChartIndex L contDiff_inverseConformalFst hL
  obtain ⟨C1, h1⟩ := hJ (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (inverseConformalFst r s) T.infinityChartIndex L contDiff_inverseConformalFst hL
  refine ⟨max C0 C1, fun u u' y hy j hj => ?_⟩
  have hι8 : ∀ w : Γ.smoothConfigSections, ‖Γ.scaledSystem.configScale.toCompletedLevel 8 w‖ = ‖Γ.toConfigCompletion w‖ := fun w => rfl
  have hι : ‖Γ.toConfigCompletion u - Γ.toConfigCompletion u'‖ = ‖Γ.scaledSystem.configScale.toCompletedLevel 8 (u - u')‖ := by rw [hι8, map_sub]
  have hjt : ((j : ℕ) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  constructor
  · have e : iteratedFDeriv ℝ j (Γ.connectionOfSection u).potential y - iteratedFDeriv ℝ j (Γ.connectionOfSection u').potential y =
        iteratedFDeriv ℝ j (fun y => inverseConformalFst r s y ((u - u').1 T.originChartIndex y)) y := by
      rw [← connectionOfSection_potential_sub]
      exact (iteratedFDeriv_sub_apply ((contDiff_connectionOfSection_potential hv Γ u).contDiffAt.of_le hjt)
        ((contDiff_connectionOfSection_potential hv Γ u').contDiffAt.of_le hjt)).symm
    rw [e, hι]
    exact (h0 (u - u') y hy j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have e : iteratedFDeriv ℝ j (Γ.connectionOfSection u).potentialAtInfinity y - iteratedFDeriv ℝ j (Γ.connectionOfSection u').potentialAtInfinity y =
        iteratedFDeriv ℝ j (fun y => inverseConformalFst r s y ((u - u').1 T.infinityChartIndex y)) y := by
      rw [← connectionOfSection_potentialAtInfinity_sub]
      exact (iteratedFDeriv_sub_apply ((contDiff_connectionOfSection_potentialAtInfinity hv Γ u).contDiffAt.of_le hjt)
        ((contDiff_connectionOfSection_potentialAtInfinity hv Γ u').contDiffAt.of_le hjt)).symm
    rw [e, hι]
    exact (h1 (u - u') y hy j hj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem tendsto_toConfigCompletion_of_tendstoSmoothLocally [Fact HigherNormJetBoundAndConvergence] [Fact BundleCocyclesOrthogonal] (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) {ι : Type} (l : Filter ι)
    (u : ι → Γ.smoothConfigSections) (h0 : TendstoSmoothLocally l univ (fun n => (Γ.connectionOfSection (u n)).potential) v.potential)
    (h1 : TendstoSmoothLocally l univ (fun n => (Γ.connectionOfSection (u n)).potentialAtInfinity) v.potentialAtInfinity) :
    Tendsto (fun n => Γ.toConfigCompletion (u n)) l (𝓝 0) := by
  refine ((Fact.out : HigherNormJetBoundAndConvergence) X T _ Γ.bundleData.bundle.configCocycle Γ.scaledSystem.configScale (configCocycle_valid Γ) Γ.isGeodesic.configScale_isEquivalentToCoordinateNorm).2 ι l u ?_ (7 + 1)
  intro a
  rcases eq_originChartIndex_or_eq_infinityChartIndex T a with rfl | rfl
  · have e : (fun n => (u n).1 T.originChartIndex) = fun n y => conformalInl r s y ((Γ.connectionOfSection (u n)).potential y - v.potential y) := by
      funext n y; exact section_originChart_eq_conformalInl_sub Γ (u n) y
    rw [e]
    exact tendstoSmoothLocally_clm_apply_zero (conformalInl r s) contDiff_conformalInl (fun n => (contDiff_connectionOfSection_potential hv Γ (u n)).sub hv.contDiff_potential)
      (tendstoSmoothLocally_sub_zero (fun n => contDiff_connectionOfSection_potential hv Γ (u n)) hv.contDiff_potential h0)
  · have e : (fun n => (u n).1 T.infinityChartIndex) = fun n y => conformalInl r s y ((Γ.connectionOfSection (u n)).potentialAtInfinity y - v.potentialAtInfinity y) := by
      funext n y; exact section_infinityChart_eq_conformalInl_sub Γ (u n) y
    rw [e]
    exact tendstoSmoothLocally_clm_apply_zero (conformalInl r s) contDiff_conformalInl (fun n => (contDiff_connectionOfSection_potentialAtInfinity hv Γ (u n)).sub hv.contDiff_potentialAtInfinity)
      (tendstoSmoothLocally_sub_zero (fun n => contDiff_connectionOfSection_potentialAtInfinity hv Γ (u n)) hv.contDiff_potentialAtInfinity h1)

theorem exists_smooth_section_lift_of_isSmoothCurve [Fact ZeroSetCorrespondence] [Fact ContDiffFamilyBilinearAndSection] [Fact BundleCocyclesOrthogonal] (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T)
    (w : ℝ → TwoChartConnection r s) (hw : v.IsSmoothCurve w) :
    ∃ u : ℝ → Γ.smoothConfigSections, (∀ t, Γ.connectionOfSection (u t) = w t) ∧ u 0 = 0 ∧ ContDiff ℝ ∞ fun t => Γ.toConfigCompletion (u t) := by
  obtain ⟨hz0, -, -, hsurj, hinj, -⟩ := (Fact.out : ZeroSetCorrespondence) X T r s v hv Γ
  choose u hu using fun t => hsurj (w t) (hw.isSmoothAntiSelfDual_and_clutchingMap_eq t).1 (hw.isSmoothAntiSelfDual_and_clutchingMap_eq t).2
  refine ⟨u, hu, hinj _ _ (by rw [hu 0, hw.apply_zero, hz0]), ?_⟩
  have hk := configCocycle_valid Γ
  have hc := Γ.isGeodesic.configScale_isEquivalentToCoordinateNorm
  refine ((Fact.out : ContDiffFamilyBilinearAndSection) X T.toFiniteAtlas _ Γ.bundleData.bundle.configCocycle hk _ Γ.bundleData.bundle.configCocycle hk _ Γ.bundleData.bundle.configCocycle hk Γ.scaledSystem.configScale Γ.scaledSystem.configScale Γ.scaledSystem.configScale
    hc hc hc).2 u ?_ (7 + 1)
  intro a
  rcases eq_originChartIndex_or_eq_infinityChartIndex T a with rfl | rfl
  · have e : (fun z : ℝ × RealFourSpace => (u z.1).1 T.originChartIndex z.2) =
        fun z => conformalInl r s z.2 ((w z.1).potential z.2 - v.potential z.2) := by
      funext z; rw [section_originChart_eq_conformalInl_sub Γ (u z.1) z.2, hu z.1]
    rw [e]
    exact ((contDiff_conformalInl.comp contDiff_snd).clm_apply (hw.contDiff_potential.sub (hv.contDiff_potential.comp contDiff_snd))).contDiffOn
  · have e : (fun z : ℝ × RealFourSpace => (u z.1).1 T.infinityChartIndex z.2) =
        fun z => conformalInl r s z.2 ((w z.1).potentialAtInfinity z.2 - v.potentialAtInfinity z.2) := by
      funext z; rw [section_infinityChart_eq_conformalInl_sub Γ (u z.1) z.2, hu z.1]
    rw [e]
    exact ((contDiff_conformalInl.comp contDiff_snd).clm_apply (hw.contDiff_potentialAtInfinity.sub (hv.contDiff_potentialAtInfinity.comp contDiff_snd))).contDiffOn

end

end ConnectionSectionTopology

open ConnectionSectionTopology in
theorem completionTopologyCompatible_holds [Fact HigherNormJetBoundAndConvergence] [Fact ZeroSetCorrespondence] [Fact ContDiffFamilyBilinearAndSection] [Fact BundleCocyclesOrthogonal] : CompletionTopologyCompatible := by
  intro X _ _ _ _ _ _ _ T r s v hv Γ
  exact ⟨fun L hL => exists_norm_iteratedFDeriv_connectionOfSection_sub_le hv Γ L hL, fun ι l u h0 h1 => tendsto_toConfigCompletion_of_tendstoSmoothLocally hv Γ l u h0 h1,
    fun w hw => exists_smooth_section_lift_of_isSmoothCurve hv Γ w hw⟩

instance instFactCompletionTopologyCompatible [Fact HigherNormJetBoundAndConvergence] [Fact ZeroSetCorrespondence]
    [Fact ContDiffFamilyBilinearAndSection] [Fact BundleCocyclesOrthogonal] : Fact CompletionTopologyCompatible := ⟨completionTopologyCompatible_holds⟩
end MonopoleEquations
