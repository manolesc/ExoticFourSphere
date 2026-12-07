import MonopoleEquations.BubblingCompactness.RadialGaugeStatements
import MonopoleEquations.BubblingCompactness.ContractionGaugeExistence
open scoped ContDiff Topology Quaternion
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace HomotopyGaugeIntegral
open HomotopyPullbackPotential
variable {r s : ℕ}

theorem sum_smul_gaugeTransform_flat (g₀ : RealFourSpace → GaugeAmbientAlgebra r s) (A : GaugePotential r s) (y p : RealFourSpace) :
    ∑ n, p n • gaugeTransform Frame.flat g₀ A y n =
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g₀ y * toAmbientOneForm (A y) p * star (g₀ y) - fderiv ℝ g₀ y p * star (g₀ y)) := by
  have h2 : fderiv ℝ g₀ y p = ∑ n, p n • fderiv ℝ g₀ y (EuclideanSpace.single n 1) := by
    conv_lhs => rw [eq_sum_smul_single p]
    simp [map_sum, map_smul]
  have h3 : ∀ n, gaugeTransform Frame.flat g₀ A y n = InfinitesimalGaugeAlgebra.adjointAction (g₀ y) (A y n) -
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g₀ y (EuclideanSpace.single n 1) * star (g₀ y)) := fun n => rfl
  rw [toAmbientOneForm_apply, h2]
  simp only [h3, adjointAction_eq, smul_sub, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    map_sub, map_sum, map_smul, Finset.sum_sub_distrib]

theorem integral_adjointAction_fieldStrength_eq_sub {U Ω : Set RealFourSpace} {H : ℝ × RealFourSpace → RealFourSpace} {A : GaugePotential r s} {g : ℝ × RealFourSpace → GaugeAmbientAlgebra r s} (hU : IsOpen U)
    (hΩ : IsOpen Ω) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H (univ ×ˢ U))
    (hHΩ : MapsTo H (univ ×ˢ U) Ω) (hgU : IsSmoothUnitaryOn g (Ioo (-1 : ℝ) 2 ×ˢ U))
    (hgd : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x ∈ U, HasDerivAt (fun t => g (t, x))
      (g (t, x) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (pullbackTimeComponent H A (t, x))) t) (v : ℝ × RealFourSpace) {x : RealFourSpace} (hx : x ∈ U) :
    ∫ t in (0 : ℝ)..1, InfinitesimalGaugeAlgebra.adjointAction (g (t, x)) (∑ m, ∑ n,
        (fderiv ℝ H (t, x) (1, 0) m * fderiv ℝ H (t, x) v n) • fieldStrength Frame.flat A (H (t, x)) m n) =
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (gaugedPullbackComponent g H A v (1, x)) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (gaugedPullbackComponent g H A v (0, x)) := by
  have hUU : IsOpen (univ ×ˢ U : Set (ℝ × RealFourSpace)) := isOpen_univ.prod hU
  have hO : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ U) := isOpen_Ioo.prod hU
  have hOU : Ioo (-1 : ℝ) 2 ×ˢ U ⊆ univ ×ˢ U := prod_mono (subset_univ _) subset_rfl
  have hgA : ∀ z ∈ Ioo (-1 : ℝ) 2 ×ˢ U, ContDiffAt ℝ ∞ g z :=
    fun z hz => hgU.contDiffOn.contDiffAt (hO.mem_nhds hz)
  have hHA : ∀ z ∈ (univ ×ˢ U : Set (ℝ × RealFourSpace)), ContDiffAt ℝ ∞ H z :=
    fun z hz => hH.contDiffAt (hUU.mem_nhds hz)
  have hAA : ∀ y ∈ Ω, DifferentiableAt ℝ A y :=
    fun y hy => (hA.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have hgu : ∀ z ∈ Ioo (-1 : ℝ) 2 ×ˢ U,
      (fun w => fderiv ℝ g w (1, 0)) =ᶠ[𝓝 z] fun w => g w * InfinitesimalGaugeAlgebra.toGaugeAlgebra (pullbackTimeComponent H A w) := by
    intro z hz
    filter_upwards [hO.mem_nhds hz] with w hw
    obtain ⟨w1, w2⟩ := w
    have h1 := hgd w1 hw.1 w2 hw.2
    have h2 : HasDerivAt (fun t => g (t, w2)) (fderiv ℝ g (w1, w2) (1, 0)) w1 :=
      ((hgA _ hw).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt w1
        ((hasDerivAt_id' w1).prodMk (hasDerivAt_const w1 w2))
    exact h2.unique h1
  have hmem : ∀ t ∈ uIcc (0 : ℝ) 1, (t, x) ∈ Ioo (-1 : ℝ) 2 ×ˢ U := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hx⟩
  have hψ := contDiffOn_gaugedPullbackComponent (A := A) v hU hO hOU hA hH hHΩ hgU.contDiffOn
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => gaugedPullbackComponent g H A v (t, x))
      (fderiv ℝ (gaugedPullbackComponent g H A v) (t, x) (1, 0)) t := by
    intro t ht
    exact ((hψ.differentiableOn (by simp)).differentiableAt
      (hO.mem_nhds (hmem t ht))).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have hcont : ContinuousOn (fun t => fderiv ℝ (gaugedPullbackComponent g H A v) (t, x) (1, 0)) (uIcc 0 1) :=
    ((hψ.continuousOn_fderiv_of_isOpen hO one_le_infty).clm_apply continuousOn_const).comp
      (Continuous.continuousOn (by fun_prop)) hmem
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hkey : ∀ t ∈ uIcc (0 : ℝ) 1, InfinitesimalGaugeAlgebra.adjointAction (g (t, x)) (∑ m, ∑ n,
      (fderiv ℝ H (t, x) (1, 0) m * fderiv ℝ H (t, x) v n) • fieldStrength Frame.flat A (H (t, x)) m n) =
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ (gaugedPullbackComponent g H A v) (t, x) (1, 0)) := by
    intro t ht
    rw [adjointAction_eq, fderiv_gaugedPullbackComponent_time v ((hgA _ (hmem t ht)).of_le two_le_infty)
      ((hHA _ (hOU (hmem t ht))).of_le two_le_infty) (hAA _ (hHΩ (hOU (hmem t ht))))
      (hgu _ (hmem t ht))]
  rw [intervalIntegral.integral_congr hkey,
    ContinuousLinearMap.intervalIntegral_comp_comm _ hcont.intervalIntegrable, hftc, map_sub]

end HomotopyGaugeIntegral

open HomotopyPullbackPotential HomotopyGaugeIntegral in
theorem existsGaugeAlongHomotopy [Fact ParallelTransportExists] : ExistsGaugeAlongHomotopy := by
  intro r s U Ω Ω₀ H A g₀ hU hΩ hΩ₀ hΩΩ hA hg₀ hH hHΩ hH01
  have hUU : IsOpen (univ ×ˢ U : Set (ℝ × RealFourSpace)) := isOpen_univ.prod hU
  have hO : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ U) := isOpen_Ioo.prod hU
  obtain ⟨P, hPU, hP0, hPd⟩ :=
    (Fact.out : ParallelTransportExists) r s U (pullbackTimeComponent H A) hU (contDiffOn_pullbackTimeComponent hU hA hH hHΩ)
  have hπ : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => H (0, z.2)) (Ioo (-1 : ℝ) 2 ×ˢ U) :=
    hH.comp (f := fun z : ℝ × RealFourSpace => ((0 : ℝ), z.2)) (by fun_prop) fun z hz => ⟨mem_univ _, hz.2⟩
  have hc : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => g₀ (H (0, z.2))) (Ioo (-1 : ℝ) 2 ×ˢ U) :=
    hg₀.contDiffOn.comp hπ fun z hz => (hH01 z.2 hz.2).1
  set G : ℝ × RealFourSpace → GaugeAmbientAlgebra r s := fun z => g₀ (H (0, z.2)) * P z with hG
  have hGU : IsSmoothUnitaryOn G (Ioo (-1 : ℝ) 2 ×ˢ U) :=
    ⟨hc.mul hPU.contDiffOn, fun z hz => mul_mem (hg₀.mem_unitary _ (hH01 z.2 hz.2).1) (hPU.mem_unitary z hz)⟩
  have hGd : ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x ∈ U, HasDerivAt (fun t => G (t, x))
      (G (t, x) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (pullbackTimeComponent H A (t, x))) t := by
    intro t ht x hx
    have h := (hPd t ht x hx).const_mul (g₀ (H (0, x)))
    rw [← mul_assoc] at h
    exact h
  have hG0 : ∀ x ∈ U, G (0, x) = g₀ (H (0, x)) := fun x hx => by simp [hG, hP0 x hx]
  refine ⟨G, hGU, hG0, hGd, fun x hx i => ?_⟩
  set v : ℝ × RealFourSpace := (0, EuclideanSpace.single i 1) with hv
  have hx0 : ((0 : ℝ), x) ∈ Ioo (-1 : ℝ) 2 ×ˢ U := ⟨⟨by norm_num, by norm_num⟩, hx⟩
  have hx1 : ((1 : ℝ), x) ∈ Ioo (-1 : ℝ) 2 ×ˢ U := ⟨⟨by norm_num, by norm_num⟩, hx⟩
  have hGA : ∀ z ∈ Ioo (-1 : ℝ) 2 ×ˢ U, DifferentiableAt ℝ G z := fun z hz =>
    (hGU.contDiffOn.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hHA : ∀ t, DifferentiableAt ℝ H (t, x) := fun t =>
    (hH.contDiffAt (hUU.mem_nhds ⟨mem_univ t, hx⟩)).differentiableAt (by simp)
  have hH1 : fderiv ℝ H (1, x) v = EuclideanSpace.single i 1 := by
    rw [hv, fderiv_apply_zero_prod_eq (hHA 1)]
    have : (fun y => H (1, y)) =ᶠ[𝓝 x] fun y => y := by
      filter_upwards [hU.mem_nhds hx] with y hy using (hH01 y hy).2
    rw [this.fderiv_eq, fderiv_fun_id]; simp
  have hG1 : fderiv ℝ G (1, x) v = fderiv ℝ (fun y => G (1, y)) x (EuclideanSpace.single i 1) := by
    rw [hv, fderiv_apply_zero_prod_eq (hGA _ hx1)]
  have hsum : toAmbientOneForm (A x) (EuclideanSpace.single i 1) = InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) := by
    rw [toAmbientOneForm_apply]; simp
  have hp1 : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (gaugedPullbackComponent G H A v (1, x)) = gaugeTransform Frame.flat (fun y => G (1, y)) A x i := by
    have h : gaugedPullbackComponent G H A v (1, x) = G (1, x) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) * star (G (1, x)) -
        fderiv ℝ (fun y => G (1, y)) x (EuclideanSpace.single i 1) * star (G (1, x)) := by
      simp only [gaugedPullbackComponent, hH1, hG1, (hH01 x hx).2, hsum]
    rw [h, map_sub, ← adjointAction_eq]
    rfl
  have hπd : HasFDerivAt (fun y => H (0, y)) (fderiv ℝ (fun y => H (0, y)) x) x :=
    ((hHA 0).hasFDerivAt.comp x
      ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x))).differentiableAt.hasFDerivAt
  have hg₀d : DifferentiableAt ℝ g₀ (H (0, x)) :=
    (hg₀.contDiffOn.contDiffAt (hΩ₀.mem_nhds (hH01 x hx).1)).differentiableAt (by simp)
  have hG0d : fderiv ℝ G (0, x) v = fderiv ℝ g₀ (H (0, x)) (fderiv ℝ H (0, x) v) := by
    rw [hv, fderiv_apply_zero_prod_eq (hGA _ hx0), fderiv_apply_zero_prod_eq (hHA 0)]
    have h : (fun y => G (0, y)) =ᶠ[𝓝 x] fun y => g₀ (H (0, y)) := by
      filter_upwards [hU.mem_nhds hx] with y hy using hG0 y hy
    have hc2 : HasFDerivAt (fun y => g₀ (H (0, y)))
        (fderiv ℝ g₀ (H (0, x)) ∘L fderiv ℝ (fun y => H (0, y)) x) x :=
      hg₀d.hasFDerivAt.comp x hπd
    rw [h.fderiv_eq, hc2.fderiv]
    rfl
  have hp0 : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (gaugedPullbackComponent G H A v (0, x)) =
      ∑ n, fderiv ℝ H (0, x) v n • gaugeTransform Frame.flat g₀ A (H (0, x)) n := by
    rw [sum_smul_gaugeTransform_flat]
    simp only [gaugedPullbackComponent, hG0 x hx, hG0d]
  rw [integral_adjointAction_fieldStrength_eq_sub hU hΩ hA hH hHΩ hGU hGd v hx, hp1, hp0]
  abel

instance instFactExistsGaugeAlongHomotopy [Fact ParallelTransportExists] : Fact ExistsGaugeAlongHomotopy := ⟨existsGaugeAlongHomotopy⟩

end MonopoleEquations
