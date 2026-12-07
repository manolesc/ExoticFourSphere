import MonopoleEquations.RadialAndCylinderGauges.GaugeEquivalenceNearActionKernel
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace GaugeEquivalentConfigurations
open PlanarFieldEquations

variable [Fact CylinderCoverProperties] [Fact WeightedVariationCharacterization] [Fact GaugeActionCoordFormulas] [Fact CylinderChartProperties] [Fact ActionKernelProperties] [Fact FrameChangeActionProperties]
  [Fact FreeActionNearOrbit] [Fact GaugeStabilizerRigidity]

theorem mul_imaginaryUnitGauge_eq_mul_add_piMulI {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {y y' : Fin 4 → ℝ} {c c' : ℂ → FieldSpace}
    {G : ℂ → GaugeAmbientAlgebra 2 2} (hc : WeightedConfiguration τ y c) (hc' : WeightedConfiguration τ y' c') (hG : IsSmoothUnitaryGauge Set.univ G)
    (hGc : toCylinderFrame c' = planarGaugeAction (cylinderMetric τ) G (toCylinderFrame c)) {γ0 : GaugeAmbientAlgebra 2 2} (hγ0 : γ0 ∈ actionKernel)
    (hlim : ∀ η > 0, ∃ S : ℝ, ∀ x : ℂ, S < x.re → ‖γ0 * G x - 1‖ ≤ η) :
    ∀ w, γ0 * G w * imaginaryUnitGauge = imaginaryUnitGauge * (γ0 * G (w + piMulI)) := by
  obtain ⟨hP1, hcover, -⟩ := (Fact.out : CylinderCoverProperties)
  obtain ⟨h1G, -, h3, -, -, -, -, -, -, -, -, -, h13, -, -, h16, -, -⟩ := (Fact.out : ActionKernelProperties)
  have hm := ((Fact.out : CylinderChartProperties).1 τ hτ).1.isSmoothPositiveOn_source
  have hσ : ∀ w, (cylinderMetric τ).logConformalFactor (w + piMulI) = (cylinderMetric τ).logConformalFactor w := fun w => (hP1 τ hτ w).1
  have hcs := ((Fact.out : WeightedVariationCharacterization) τ hτ).2.2 y c hc
  have hcs' := ((Fact.out : WeightedVariationCharacterization) τ hτ).2.2 y' c' hc'
  have hF := (hcover c).2.2.2.2.1 hcs.1
  have hF' := (hcover c').2.2.2.2.1 hcs'.1
  have hPF := (hcover c).2.2.2.2.2 hcs.2.1
  have hPF' := (hcover c').2.2.2.2.2 hcs'.2.1
  have hnu : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.1
  have hnsu := Unitary.star_mem hnu
  have hG1 : IsSmoothUnitaryGauge Set.univ (fun w => γ0 * G w) := isSmoothUnitaryGauge_mul (isSmoothUnitaryGauge_const hγ0.1 _) hG
  have hF1 : ∀ w, planarGaugeAction (cylinderMetric τ) (fun w => γ0 * G w) (toCylinderFrame c) w = toCylinderFrame c' w := by
    intro w; rw [hGc]; exact (h3 γ0 hγ0).2.2.2.2.2.2.2.2 (cylinderMetric τ) G (toCylinderFrame c) w
  have hFT : ContDiff ℝ ∞ (fun x => toCylinderFrame c (x + piMulI)) := hF.comp (contDiff_id.add contDiff_const)
  have hF'T : ContDiff ℝ ∞ (fun x => toCylinderFrame c' (x + piMulI)) := hF'.comp (contDiff_id.add contDiff_const)
  have hFe : toCylinderFrame c = planarGaugeAction (cylinderMetric τ) (fun _ => star imaginaryUnitGauge) (fun x => toCylinderFrame c (x + piMulI)) :=
    funext fun w => (hPF w).trans (gaugeAction_const hm hnsu hFT w).symm
  have hF'e : toCylinderFrame c' = planarGaugeAction (cylinderMetric τ) (fun _ => star imaginaryUnitGauge) (fun x => toCylinderFrame c' (x + piMulI)) :=
    funext fun w => (hPF' w).trans (gaugeAction_const hm hnsu hF'T w).symm
  have hNN : ((fun _ => imaginaryUnitGauge) * fun _ => star imaginaryUnitGauge : ℂ → GaugeAmbientAlgebra 2 2) = 1 :=
    funext fun _ => Unitary.mul_star_self_of_mem hnu
  have hNF : planarGaugeAction (cylinderMetric τ) (fun _ => imaginaryUnitGauge) (toCylinderFrame c) = fun w => toCylinderFrame c (w + piMulI) := by
    funext w
    calc planarGaugeAction (cylinderMetric τ) (fun _ => imaginaryUnitGauge) (toCylinderFrame c) w
        = planarGaugeAction (cylinderMetric τ) (fun _ => imaginaryUnitGauge) (planarGaugeAction (cylinderMetric τ) (fun _ => star imaginaryUnitGauge) (fun x => toCylinderFrame c (x + piMulI))) w := by
          rw [← hFe]
      _ = planarGaugeAction (cylinderMetric τ) ((fun _ => imaginaryUnitGauge) * fun _ => star imaginaryUnitGauge) (fun x => toCylinderFrame c (x + piMulI)) w :=
          (gaugeAction_mul hm (isSmoothUnitaryGauge_const hnu _) (isSmoothUnitaryGauge_const hnsu _) hFT w).symm
      _ = toCylinderFrame c (w + piMulI) := by rw [hNN, gaugeAction_one hm hFT]
  have hTr : planarGaugeAction (cylinderMetric τ) (fun x => γ0 * G (x + piMulI)) (fun x => toCylinderFrame c (x + piMulI)) = fun x => toCylinderFrame c' (x + piMulI) :=
    funext fun x => (gaugeAction_comp_add_const hm piMulI hσ hG1 hF x).trans (hF1 _)
  have hG1T : IsSmoothUnitaryGauge Set.univ (fun x => γ0 * G (x + piMulI)) := isSmoothUnitaryGauge_comp_add_const hG1 piMulI
  have hG2 : IsSmoothUnitaryGauge Set.univ (((fun _ => star imaginaryUnitGauge) * fun x => γ0 * G (x + piMulI)) * fun _ => imaginaryUnitGauge) :=
    isSmoothUnitaryGauge_mul (isSmoothUnitaryGauge_mul (isSmoothUnitaryGauge_const hnsu _) hG1T) (isSmoothUnitaryGauge_const hnu _)
  have hG2F : planarGaugeAction (cylinderMetric τ) (((fun _ => star imaginaryUnitGauge) * fun x => γ0 * G (x + piMulI)) * fun _ => imaginaryUnitGauge) (toCylinderFrame c) =
      toCylinderFrame c' := by
    funext w
    rw [gaugeAction_mul hm (isSmoothUnitaryGauge_mul (isSmoothUnitaryGauge_const hnsu _) hG1T) (isSmoothUnitaryGauge_const hnu _) hF, hNF,
      gaugeAction_mul hm (isSmoothUnitaryGauge_const hnsu _) hG1T hFT, hTr]
    exact (congrFun hF'e w).symm
  have hS1 : IsSmoothUnitaryGauge Set.univ (fun w => star (γ0 * G w)) := isSmoothUnitaryGauge_star hG1
  have hs : IsSmoothUnitaryGauge Set.univ ((fun w => star (γ0 * G w)) *
      (((fun _ => star imaginaryUnitGauge) * fun x => γ0 * G (x + piMulI)) * fun _ => imaginaryUnitGauge)) := isSmoothUnitaryGauge_mul hS1 hG2
  have hsF : ∀ w, planarGaugeAction (cylinderMetric τ) ((fun w => star (γ0 * G w)) *
      (((fun _ => star imaginaryUnitGauge) * fun x => γ0 * G (x + piMulI)) * fun _ => imaginaryUnitGauge)) (toCylinderFrame c) w = toCylinderFrame c w := by
    intro w
    have e1 : ((fun w => star (γ0 * G w)) * fun w => γ0 * G w : ℂ → GaugeAmbientAlgebra 2 2) = 1 :=
      funext fun w => Unitary.star_mul_self_of_mem (hG1.mem_unitary w trivial)
    rw [gaugeAction_mul hm hS1 hG2 hF, hG2F, ← funext hF1, ← gaugeAction_mul hm hS1 hG1 hF, e1, gaugeAction_one hm hF]
  obtain ⟨δ, hδ, hNFr⟩ := (Fact.out : FreeActionNearOrbit)
  obtain ⟨R, hR⟩ := spinorField_tendsto_basePointSpinor hτ hc δ hδ
  obtain ⟨S, hS⟩ := hlim (1 / 2) (by norm_num)
  set s := ((fun w => star (γ0 * G w)) *
      (((fun _ => star imaginaryUnitGauge) * fun x => γ0 * G (x + piMulI)) * fun _ => imaginaryUnitGauge) : ℂ → GaugeAmbientAlgebra 2 2) with hsdef
  set w0 : ℂ := ((max S (Real.log (max R 1)) + 1 : ℝ) : ℂ) with hw0
  have hw0S : S < w0.re := by
    rw [hw0, Complex.ofReal_re]; linarith [le_max_left S (Real.log (max R 1))]
  have hw0R : R ≤ ‖Complex.exp w0‖ := by
    have h1 : Real.log (max R 1) < w0.re := by
      rw [hw0, Complex.ofReal_re]; linarith [le_max_right S (Real.log (max R 1))]
    rw [Complex.norm_exp]
    exact le_trans (le_max_left R 1) ((Real.log_lt_iff_lt_exp (by positivity)).1 h1).le
  have hfix0 : bifundamentalDoubletFirstRep.groupAction (s w0) (spinorField (toCylinderFrame c) w0) = spinorField (toCylinderFrame c) w0 := by
    rw [← spinorField_gaugeAction hm hs hF w0]
    exact congrArg WithLp.snd (hsF w0)
  have hfix : bifundamentalDoubletFirstRep.groupAction (s w0) (spinorField c (Complex.exp w0)) = spinorField c (Complex.exp w0) := by
    rw [← (hcover c).2.1 w0, spinorPlaneFrame, ← quaternionMul_groupAction_comm, hfix0]
  have hnear : NearBasePointOrbit δ (spinorField c (Complex.exp w0)) :=
    ⟨1, one_mem _, by rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_one, ContinuousLinearMap.one_apply]; exact hR _ hw0R⟩
  have hsu : s w0 ∈ unitary (GaugeAmbientAlgebra 2 2) := hs.mem_unitary w0 trivial
  have hsG : s w0 ∈ actionKernel := ⟨hsu, (hNFr _ hnear).1 (s w0) hsu hfix⟩
  have hconst := (Fact.out : GaugeStabilizerRigidity) (cylinderMetric τ) Set.univ s (toCylinderFrame c) hm isPreconnected_univ hs
    hF.contDiffOn (fun z _ => hsF z) w0 trivial hsG
  have ha := hS w0 hw0S
  have hb := hS (w0 + piMulI) (by simpa using hw0S)
  have hbnd : ‖s w0 - 1‖ < 2 := by
    have e1 : s w0 - 1 = star (γ0 * G w0) *
        ((star imaginaryUnitGauge * (γ0 * G (w0 + piMulI) - 1) * imaginaryUnitGauge) - (γ0 * G w0 - 1)) := by
      have hu1 := Unitary.star_mul_self_of_mem (hG1.mem_unitary w0 trivial)
      have hu2 := Unitary.star_mul_self_of_mem hnu
      simp only [hsdef, Pi.mul_apply, mul_sub, sub_mul, mul_one, hu1, hu2]
      simp only [mul_assoc]; abel
    rw [e1]
    calc _ ≤ ‖star (γ0 * G w0)‖ * ‖(star imaginaryUnitGauge * (γ0 * G (w0 + piMulI) - 1) * imaginaryUnitGauge) - (γ0 * G w0 - 1)‖ :=
          norm_mul_le _ _
      _ ≤ 1 * (1 * (1 / 2) * 1 + 1 / 2) := by
          apply mul_le_mul (h16 _ (Unitary.star_mem (hG1.mem_unitary w0 trivial))) _ (norm_nonneg _) zero_le_one
          refine (norm_sub_le _ _).trans (add_le_add ?_ ha)
          refine (norm_mul_le _ _).trans ?_
          refine mul_le_mul ((norm_mul_le _ _).trans ?_) (h16 _ hnu) (norm_nonneg _) (by positivity)
          exact mul_le_mul (h16 _ hnsu) hb (norm_nonneg _) zero_le_one
      _ < 2 := by norm_num
  have hs1 : s w0 = 1 := ((h3 _ hsG).2.2.2.1 1 h1G).2 hbnd
  intro w
  have hsw : s w = 1 := (hconst w trivial).trans hs1
  have hG12 : γ0 * G w = star imaginaryUnitGauge * (γ0 * G (w + piMulI)) * imaginaryUnitGauge := by
    have hu := Unitary.mul_star_self_of_mem (hG1.mem_unitary w trivial)
    have e : star (γ0 * G w) * (star imaginaryUnitGauge * (γ0 * G (w + piMulI)) * imaginaryUnitGauge) = 1 := by
      simpa only [hsdef, Pi.mul_apply] using hsw
    calc γ0 * G w = γ0 * G w * (star (γ0 * G w) * (star imaginaryUnitGauge * (γ0 * G (w + piMulI)) * imaginaryUnitGauge)) := by rw [e, mul_one]
      _ = (γ0 * G w * star (γ0 * G w)) * (star imaginaryUnitGauge * (γ0 * G (w + piMulI)) * imaginaryUnitGauge) := (mul_assoc _ _ _).symm
      _ = _ := by rw [hu, one_mul]
  calc γ0 * G w * imaginaryUnitGauge = star imaginaryUnitGauge * (γ0 * G (w + piMulI)) * imaginaryUnitGauge * imaginaryUnitGauge := by rw [← hG12]
    _ = star imaginaryUnitGauge * ((γ0 * G (w + piMulI)) * (imaginaryUnitGauge * imaginaryUnitGauge)) := by simp only [mul_assoc]
    _ = star imaginaryUnitGauge * (imaginaryUnitGauge * imaginaryUnitGauge * (γ0 * G (w + piMulI))) := by rw [h13]
    _ = (star imaginaryUnitGauge * imaginaryUnitGauge) * (imaginaryUnitGauge * (γ0 * G (w + piMulI))) := by simp only [mul_assoc]
    _ = imaginaryUnitGauge * (γ0 * G (w + piMulI)) := by rw [Unitary.star_mul_self_of_mem hnu, one_mul]

end GaugeEquivalentConfigurations
end MonopoleEquations
