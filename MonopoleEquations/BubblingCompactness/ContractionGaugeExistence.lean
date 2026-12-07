import MonopoleEquations.BubblingCompactness.HomotopyPullbackTimeComponent
open scoped ContDiff Topology Quaternion
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace HomotopyPullbackPotential
variable {r s : ℕ}

def contractVectorL : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] RealFourSpace →L[ℝ] InfinitesimalGaugeAlgebra r s :=
  ∑ n : Fin 4, (ContinuousLinearMap.smulRightL ℝ RealFourSpace (InfinitesimalGaugeAlgebra r s) (EuclideanSpace.proj n)) ∘L
    piLpProj (InfinitesimalGaugeAlgebra r s) n

theorem pullbackTimeComponent_eq (H : ℝ × RealFourSpace → RealFourSpace) (A : GaugePotential r s) (z : ℝ × RealFourSpace) :
    pullbackTimeComponent H A z = contractVectorL (A (H z)) (fderiv ℝ H z (1, 0)) := by
  simp [pullbackTimeComponent, contractVectorL]

theorem contDiffOn_pullbackTimeComponent {U Ω : Set RealFourSpace} {H : ℝ × RealFourSpace → RealFourSpace} {A : GaugePotential r s} (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H (univ ×ˢ U))
    (hHΩ : MapsTo H (univ ×ˢ U) Ω) : ContDiffOn ℝ ∞ (pullbackTimeComponent H A) (univ ×ˢ U) := by
  have hUU : IsOpen (univ ×ˢ U : Set (ℝ × RealFourSpace)) := isOpen_univ.prod hU
  have h1 : ContDiffOn ℝ ∞ (fun z => contractVectorL (A (H z))) (univ ×ˢ U) :=
    contractVectorL.contDiff.comp_contDiffOn (hA.comp hH hHΩ)
  have h2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ H z (1, 0)) (univ ×ˢ U) :=
    (hH.fderiv_of_isOpen hUU le_rfl).clm_apply contDiffOn_const
  have h3 := h1.clm_apply h2
  exact h3.congr fun z _ => pullbackTimeComponent_eq H A z

theorem contDiffOn_gaugedPullbackComponent {U Ω : Set RealFourSpace} {O : Set (ℝ × RealFourSpace)} {H : ℝ × RealFourSpace → RealFourSpace} {A : GaugePotential r s}
    {g : ℝ × RealFourSpace → GaugeAmbientAlgebra r s} (v : ℝ × RealFourSpace) (hU : IsOpen U) (hO : IsOpen O) (hOU : O ⊆ univ ×ˢ U)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H (univ ×ˢ U))
    (hHΩ : MapsTo H (univ ×ˢ U) Ω) (hg : ContDiffOn ℝ ∞ g O) :
    ContDiffOn ℝ ∞ (gaugedPullbackComponent g H A v) O := by
  have hUU : IsOpen (univ ×ˢ U : Set (ℝ × RealFourSpace)) := isOpen_univ.prod hU
  have h1 : ContDiffOn ℝ ∞ (fun z => toAmbientOneForm (A (H z)) (fderiv ℝ H z v)) O :=
    ((toAmbientOneForm.contDiff.comp_contDiffOn (hA.comp hH hHΩ)).clm_apply
      ((hH.fderiv_of_isOpen hUU le_rfl).clm_apply contDiffOn_const)).mono hOU
  have hs : ContDiffOn ℝ ∞ (fun z => star (g z)) O :=
    ((starL' ℝ : GaugeAmbientAlgebra r s ≃L[ℝ] GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s).contDiff.comp_contDiffOn hg
  have h2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ g z v) O :=
    (hg.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const
  exact ((hg.mul h1).mul hs).sub (h2.mul hs)

theorem fderiv_apply_zero_prod_eq {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ × RealFourSpace → X} {t0 : ℝ}
    {x : RealFourSpace} (hf : DifferentiableAt ℝ f (t0, x)) (e : RealFourSpace) :
    fderiv ℝ f (t0, x) (0, e) = fderiv ℝ (fun y => f (t0, y)) x e := by
  have h : HasFDerivAt (fun y => f (t0, y)) _ x :=
    hf.hasFDerivAt.comp x ((hasFDerivAt_const t0 x).prodMk (hasFDerivAt_id x))
  rw [h.fderiv]; simp

end HomotopyPullbackPotential

open HomotopyPullbackPotential in
theorem contractionGaugeExists [Fact ParallelTransportExists] : ContractionGaugeExists := by
  intro r s U Ω q H A hU hΩ hA hH hHΩ hH01
  have hUU : IsOpen (univ ×ˢ U : Set (ℝ × RealFourSpace)) := isOpen_univ.prod hU
  have hO : IsOpen (Ioo (-1 : ℝ) 2 ×ˢ U) := isOpen_Ioo.prod hU
  have hOU : Ioo (-1 : ℝ) 2 ×ˢ U ⊆ univ ×ˢ U := prod_mono (subset_univ _) subset_rfl
  obtain ⟨g, hgU, hg0, hgd⟩ :=
    (Fact.out : ParallelTransportExists) r s U (pullbackTimeComponent H A) hU (contDiffOn_pullbackTimeComponent hU hA hH hHΩ)
  refine ⟨g, hgU, fun x hx i => ?_⟩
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
  set v : ℝ × RealFourSpace := (0, EuclideanSpace.single i 1) with hv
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
    ContinuousLinearMap.intervalIntegral_comp_comm _ hcont.intervalIntegrable, hftc]
  have hx0 : ((0 : ℝ), x) ∈ Ioo (-1 : ℝ) 2 ×ˢ U := ⟨⟨by norm_num, by norm_num⟩, hx⟩
  have hx1 : ((1 : ℝ), x) ∈ Ioo (-1 : ℝ) 2 ×ˢ U := ⟨⟨by norm_num, by norm_num⟩, hx⟩
  have hH0 : fderiv ℝ H (0, x) v = 0 := by
    rw [hv, fderiv_apply_zero_prod_eq ((hHA _ (hOU hx0)).differentiableAt (by simp))]
    have : (fun y => H (0, y)) =ᶠ[𝓝 x] fun _ => q := by
      filter_upwards [hU.mem_nhds hx] with y hy using (hH01 y hy).1
    rw [this.fderiv_eq]; simp
  have hH1 : fderiv ℝ H (1, x) v = EuclideanSpace.single i 1 := by
    rw [hv, fderiv_apply_zero_prod_eq ((hHA _ (hOU hx1)).differentiableAt (by simp))]
    have : (fun y => H (1, y)) =ᶠ[𝓝 x] fun y => y := by
      filter_upwards [hU.mem_nhds hx] with y hy using (hH01 y hy).2
    rw [this.fderiv_eq, fderiv_fun_id]; simp
  have hg0' : fderiv ℝ g (0, x) v = 0 := by
    rw [hv, fderiv_apply_zero_prod_eq ((hgA _ hx0).differentiableAt (by simp))]
    have : (fun y => g (0, y)) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hU.mem_nhds hx] with y hy using hg0 y hy
    rw [this.fderiv_eq]; simp
  have hg1' : fderiv ℝ g (1, x) v = fderiv ℝ (fun y => g (1, y)) x (EuclideanSpace.single i 1) := by
    rw [hv, fderiv_apply_zero_prod_eq ((hgA _ hx1).differentiableAt (by simp))]
  have hp0 : gaugedPullbackComponent g H A v (0, x) = 0 := by simp [gaugedPullbackComponent, hH0, hg0', hg0 x hx]
  have hsum : toAmbientOneForm (A x) (EuclideanSpace.single i 1) = InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) := by
    rw [toAmbientOneForm_apply]; simp
  have hp1 : gaugedPullbackComponent g H A v (1, x) = g (1, x) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) * star (g (1, x)) -
      fderiv ℝ (fun y => g (1, y)) x (EuclideanSpace.single i 1) * star (g (1, x)) := by
    simp only [gaugedPullbackComponent, hH1, hg1', (hH01 x hx).2, hsum]
  rw [hp0, hp1, sub_zero, map_sub, ← adjointAction_eq]
  rfl

instance instFactContractionGaugeExists [Fact ParallelTransportExists] : Fact ContractionGaugeExists := ⟨contractionGaugeExists⟩

end MonopoleEquations
