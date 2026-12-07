import MonopoleEquations.RadialAndCylinderGauges.QuaternionExpMonodromy
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace BranchedSpinorMonodromy
open PlanarFieldEquations

def spinorInLogCoord (c : ℂ → FieldSpace) (w : ℂ) : MatterSpace := (c (Complex.exp w)).snd

theorem spinorInLogCoord_eq_positiveAction_add_piMulI {c : ℂ → FieldSpace} (heq : ∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) (w : ℂ) :
    spinorInLogCoord c w = bifundamentalDoubletFirstRep.positiveAction negationLift (spinorInLogCoord c (w + piMulI)) := by
  have hexp : Complex.exp (w + piMulI) = -Complex.exp w := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
  unfold spinorInLogCoord; rw [hexp, heq _ (Set.mem_compl_singleton_iff.2 (Complex.exp_ne_zero w))]; rfl

theorem groupAction_mul_apply (g h : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction (g * h) v = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction h v) :=
  congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul g h)

theorem groupAction_quaternionMul_apply (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (v : MatterSpace) : bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a v) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g v) :=
  congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul g a)

theorem groupAction_star_groupAction_of_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (star g) (bifundamentalDoubletFirstRep.groupAction g v) = v := congrArg (fun L => L v) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_star_mul_self hg)

theorem groupAction_conj_imaginaryUnitGauge_positiveAction [Fact FrameChangeActionProperties] (m' : GaugeAmbientAlgebra 2 2) (X : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction (imaginaryUnitGauge * m' * star imaginaryUnitGauge) (bifundamentalDoubletFirstRep.positiveAction negationLift X) = bifundamentalDoubletFirstRep.positiveAction negationLift (bifundamentalDoubletFirstRep.groupAction m' X) := by
  rw [positiveAction_negationLift_apply, positiveAction_negationLift_apply, groupAction_mul_apply, groupAction_mul_apply, groupAction_quaternionMul_apply, groupAction_star_groupAction_of_mem_unitary imaginaryUnitGauge_mem_unitary, groupAction_quaternionMul_apply, groupAction_quaternionMul_apply]

theorem inSlice_of_le {a b : ℝ} {v : MatterSpace} (hab : a ≤ b) (h : InSlice a v) : InSlice b v := ⟨h.1.trans hab, h.2⟩

theorem exists_smoothUnitaryGauge_inSlice_far [Fact UnitaryGaugeOnConvex] [Fact ExistsPointwiseUnitaryGauge] [Fact BasePointOrbitFree] [Fact ActionKernelProperties] [Fact FrameChangeActionProperties] :
    ∃ δ₁ > 0, ∃ C ≥ (1 : ℝ), ∀ d, 0 < d → d ≤ δ₁ → ∀ (c : ℂ → FieldSpace) (R' : ℝ), 0 < R' →
      ContDiffOn ℝ ∞ c puncturedPlane → (∀ z ∈ puncturedPlane, c z = fieldSymmetryAction negationLift (c (-z))) →
      Tendsto (fun z => c z - hyperbolicProductSeed z) (cocompact ℂ) (𝓝 0) →
      (∀ z : ℂ, R' < ‖z‖ → NearBasePointOrbit d (c z).snd) →
      ∃ m : ℂ → GaugeAmbientAlgebra 2 2, IsSmoothUnitaryGauge {w : ℂ | Real.log R' < w.re} m ∧
        (∀ w ∈ {w : ℂ | Real.log R' < w.re}, InSlice (C * d) (bifundamentalDoubletFirstRep.groupAction (m w) (c (Complex.exp w)).snd)) ∧
        ∀ w : ℂ, Real.log R' < w.re → m (w + piMulI) = star imaginaryUnitGauge * m w * imaginaryUnitGauge := by
  obtain ⟨δU, hδU, CU, hCU, hUG⟩ := (Fact.out : UnitaryGaugeOnConvex)
  obtain ⟨δP, hδP, CP, hCP, -, hslice, -⟩ := (Fact.out : ExistsPointwiseUnitaryGauge)
  obtain ⟨CF, hF⟩ := (Fact.out : BasePointOrbitFree)
  obtain ⟨-, -, hGam, -, -, -, -, -, -, -, -, -, -, -, -, hnorm, -, hconn⟩ := (Fact.out : ActionKernelProperties)
  have hL : 0 < |CF| + 1 := by positivity
  have hCU0 : 0 < CU := by linarith
  refine ⟨min δU (min (CP * δP / CU) (1 / (4 * (|CF| + 1) * CU))), lt_min hδU (lt_min (by positivity)
    (by positivity)), CU, hCU, ?_⟩
  intro d hd hd1 c R' hR' hsm heq hlim hnear
  have hd1' : d ≤ δU := hd1.trans (min_le_left _ _)
  have hd2 : CU * d ≤ CP * δP := by
    have := hd1.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hCU0] at this; linarith
  have hd3 : CU * d ≤ 1 / (4 * (|CF| + 1)) := by
    have := hd1.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ (by positivity)]; nlinarith
  set U := {w : ℂ | Real.log R' < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt _
  have hUs : Set.MapsTo (fun w => w + piMulI) U U := fun w hw => by
    simpa [U, piMulI] using hw
  have hPsm : ContDiffOn ℝ ∞ (spinorInLogCoord c) U := by
    have h := (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn
      (hsm.comp (Complex.contDiff_exp.contDiffOn (s := U)) fun w _ => Set.mem_compl_singleton_iff.2 (Complex.exp_ne_zero w))
    exact h
  have hPnear : ∀ w ∈ U, NearBasePointOrbit d (spinorInLogCoord c w) := fun w hw => hnear _ (by
    rw [Complex.norm_exp]
    calc R' = Real.exp (Real.log R') := (Real.exp_log hR').symm
      _ < Real.exp w.re := Real.exp_lt_exp.2 hw)
  obtain ⟨m, hm, hmS⟩ := hUG U (spinorInLogCoord c) d hUo hUc hPsm hd1' hPnear
  refine ⟨m, hm, hmS, ?_⟩
  have hm2un : ∀ w ∈ U, imaginaryUnitGauge * m (w + piMulI) * star imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := fun w hw =>
    mul_mem (mul_mem imaginaryUnitGauge_mem_unitary (hm.mem_unitary _ (hUs hw))) (Unitary.star_mem imaginaryUnitGauge_mem_unitary)
  have hSl2 : ∀ w ∈ U, InSlice (CU * d) (bifundamentalDoubletFirstRep.groupAction (imaginaryUnitGauge * m (w + piMulI) * star imaginaryUnitGauge) (spinorInLogCoord c w)) := by
    intro w hw; rw [spinorInLogCoord_eq_positiveAction_add_piMulI heq w, groupAction_conj_imaginaryUnitGauge_positiveAction]; exact inSlice_positiveAction_negationLift (hmS _ (hUs hw))
  set s : ℂ → GaugeAmbientAlgebra 2 2 := fun w => m w * star (imaginaryUnitGauge * m (w + piMulI) * star imaginaryUnitGauge) with hs
  have hsGam : ∀ w ∈ U, s w ∈ actionKernel := by
    intro w hw
    have hsu : s w ∈ unitary (GaugeAmbientAlgebra 2 2) := mul_mem (hm.mem_unitary w hw) (Unitary.star_mem (hm2un w hw))
    refine ⟨hsu, hslice _ _ hsu (inSlice_of_le hd2 (hSl2 w hw)) ?_⟩
    have e : bifundamentalDoubletFirstRep.groupAction (s w) (bifundamentalDoubletFirstRep.groupAction (imaginaryUnitGauge * m (w + piMulI) * star imaginaryUnitGauge) (spinorInLogCoord c w)) = bifundamentalDoubletFirstRep.groupAction (m w) (spinorInLogCoord c w) := by
      rw [hs]; dsimp only; rw [groupAction_mul_apply, groupAction_star_groupAction_of_mem_unitary (hm2un w hw)]
    rw [e]; exact inSlice_of_le hd2 (hmS w hw)
  have hmc : ContinuousOn m U := hm.contDiffOn.continuousOn
  have hscont : ContinuousOn s U := by
    have h1 : ContinuousOn (fun w => m (w + piMulI)) U := hmc.comp (by fun_prop) hUs
    exact hmc.mul (continuous_star.comp_continuousOn ((continuousOn_const.mul h1).mul continuousOn_const))
  have hconst := (hconn ℂ U s hUc.isPreconnected hscont).1 hsGam
  set η : ℝ := 1 / (4 * (|CF| + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hev := hlim.eventually (ball_mem_nhds (0 : FieldSpace) hη0)
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap, eventually_atTop] at hev
  obtain ⟨Rη, hRη⟩ := hev
  set S := max (Real.log R') Rη with hS
  set V := {w : ℂ | S < w.re} with hV'
  have hVU : V ⊆ U := fun w (hw : S < w.re) => show Real.log R' < w.re from lt_of_le_of_lt (le_max_left _ _) hw
  have hVs : Set.MapsTo (fun w => w + piMulI) V V := fun w hw => by simpa [V, piMulI] using hw
  have hfar : ∀ w ∈ V, ‖spinorInLogCoord c w - basePointSpinor‖ < η := by
    intro w hw
    have hz : Rη ≤ ‖Complex.exp w‖ := by
      rw [Complex.norm_exp]
      have := Real.add_one_le_exp w.re
      have : Rη ≤ S := le_max_right _ _
      have : S < w.re := hw
      linarith
    have h1 := mem_ball_zero_iff.1 (hRη _ hz (Complex.exp w) rfl)
    calc ‖spinorInLogCoord c w - basePointSpinor‖ = ‖(c (Complex.exp w) - hyperbolicProductSeed (Complex.exp w)).snd‖ := rfl
      _ ≤ ‖c (Complex.exp w) - hyperbolicProductSeed (Complex.exp w)‖ := WithLp.norm_snd_le ..
      _ < η := h1
  have hnearγ : ∀ w ∈ V, ∃ γ ∈ actionKernel, ‖m w - γ‖ ≤ 1 / 2 := by
    intro w hw
    have hwU := hVU hw
    obtain ⟨γ, hγu, hγ1, hγ⟩ := hF (m w) (hm.mem_unitary w hwU)
    refine ⟨γ, ⟨hγu, hγ1⟩, ?_⟩
    have hx : ‖bifundamentalDoubletFirstRep.groupAction (m w) basePointSpinor - basePointSpinor‖ ≤ 2 * η := by
      have e1 : bifundamentalDoubletFirstRep.groupAction (m w) basePointSpinor - basePointSpinor =
          bifundamentalDoubletFirstRep.groupAction (m w) (basePointSpinor - spinorInLogCoord c w) + (bifundamentalDoubletFirstRep.groupAction (m w) (spinorInLogCoord c w) - basePointSpinor) := by
        rw [map_sub]; abel
      rw [e1]
      calc _ ≤ ‖bifundamentalDoubletFirstRep.groupAction (m w) (basePointSpinor - spinorInLogCoord c w)‖ + ‖bifundamentalDoubletFirstRep.groupAction (m w) (spinorInLogCoord c w) - basePointSpinor‖ := norm_add_le _ _
        _ ≤ η + η := by
          gcongr
          · rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (hm.mem_unitary w hwU), norm_sub_rev]; exact (hfar w hw).le
          · exact (hmS w hwU).1.trans hd3
        _ = 2 * η := by ring
    have h0 := norm_nonneg (bifundamentalDoubletFirstRep.groupAction (m w) basePointSpinor - basePointSpinor)
    calc ‖m w - γ‖ ≤ CF * ‖bifundamentalDoubletFirstRep.groupAction (m w) basePointSpinor - basePointSpinor‖ := hγ
      _ ≤ (|CF| + 1) * ‖bifundamentalDoubletFirstRep.groupAction (m w) basePointSpinor - basePointSpinor‖ := by
          apply mul_le_mul_of_nonneg_right _ h0; linarith [le_abs_self CF]
      _ ≤ (|CF| + 1) * (2 * η) := mul_le_mul_of_nonneg_left hx hL.le
      _ = 1 / 2 := by rw [hη]; field_simp; ring
  have hVne : V.Nonempty := ⟨((S + 1 : ℝ) : ℂ), by simp [V]⟩
  obtain ⟨γ0, hγ0, hγ0b⟩ := (hconn ℂ V m (convex_halfSpace_re_gt S).isPreconnected (hmc.mono hVU)).2 (1 / 2)
    (by norm_num) hnearγ hVne
  set w0 : ℂ := ((S + 1 : ℝ) : ℂ) with hw0
  have hw0V : w0 ∈ V := by simp [V, w0]
  have hw0U : w0 ∈ U := hVU hw0V
  have hsw0 := hsGam w0 hw0U
  obtain ⟨hcen, hsq, -⟩ := hGam γ0 hγ0
  have hm2 : m w0 = s w0 * (imaginaryUnitGauge * m (w0 + piMulI) * star imaginaryUnitGauge) := by
    rw [hs]; dsimp only; rw [mul_assoc, Unitary.star_mul_self_of_mem (hm2un w0 hw0U), mul_one]
  have hconj : imaginaryUnitGauge * γ0 * star imaginaryUnitGauge = γ0 := by
    rw [← hcen imaginaryUnitGauge, mul_assoc, Unitary.mul_star_self_of_mem imaginaryUnitGauge_mem_unitary, mul_one]
  have hb1 : ‖m w0 - s w0 * γ0‖ ≤ 1 / 2 := by
    have e : m w0 - s w0 * γ0 = s w0 * imaginaryUnitGauge * (m (w0 + piMulI) - γ0) * star imaginaryUnitGauge := by
      rw [hm2]; conv_lhs => rw [← hconj]
      noncomm_ring
    rw [e]
    calc ‖s w0 * imaginaryUnitGauge * (m (w0 + piMulI) - γ0) * star imaginaryUnitGauge‖
        ≤ ‖s w0‖ * ‖imaginaryUnitGauge‖ * ‖m (w0 + piMulI) - γ0‖ * ‖star imaginaryUnitGauge‖ := by
          refine (norm_mul_le _ _).trans ?_; gcongr; refine (norm_mul_le _ _).trans ?_; gcongr
          exact norm_mul_le _ _
      _ ≤ 1 * 1 * (1 / 2) * 1 := by
          gcongr
          · exact hnorm _ hsw0.1
          · exact hnorm _ imaginaryUnitGauge_mem_unitary
          · exact hγ0b _ (hVs hw0V)
          · exact hnorm _ (Unitary.star_mem imaginaryUnitGauge_mem_unitary)
      _ = 1 / 2 := by ring
  have hb2 : ‖s w0 * γ0 - γ0‖ < 2 := by
    calc ‖s w0 * γ0 - γ0‖ = ‖(s w0 * γ0 - m w0) + (m w0 - γ0)‖ := by congr 1; abel
      _ ≤ ‖s w0 * γ0 - m w0‖ + ‖m w0 - γ0‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := by
          gcongr
          · rw [norm_sub_rev]; exact hb1
          · exact hγ0b _ hw0V
      _ < 2 := by norm_num
  have hsγ0 := ((hGam (s w0) hsw0).2.2.2.1 γ0 hγ0).1
  have hγ1 : s w0 = 1 := by
    have e := ((hGam _ hsγ0).2.2.2.1 γ0 hγ0).2 hb2
    calc s w0 = s w0 * (γ0 * γ0) := by rw [hsq, mul_one]
      _ = (s w0 * γ0) * γ0 := (mul_assoc (s w0) γ0 γ0).symm
      _ = 1 := by rw [e, hsq]
  intro w hw
  have hw' : w ∈ U := hw
  have hsw : s w = 1 := (hconst w hw' w0 hw0U).trans hγ1
  have e1 : m w = imaginaryUnitGauge * m (w + piMulI) * star imaginaryUnitGauge := by
    have := congrArg (· * (imaginaryUnitGauge * m (w + piMulI) * star imaginaryUnitGauge)) hsw
    simp only [hs, one_mul] at this
    rw [mul_assoc, Unitary.star_mul_self_of_mem (hm2un w hw'), mul_one] at this
    exact this
  rw [e1]
  calc m (w + piMulI) = star imaginaryUnitGauge * imaginaryUnitGauge * m (w + piMulI) * (star imaginaryUnitGauge * imaginaryUnitGauge) := by
        rw [Unitary.star_mul_self_of_mem imaginaryUnitGauge_mem_unitary]; simp
    _ = star imaginaryUnitGauge * (imaginaryUnitGauge * m (w + piMulI) * star imaginaryUnitGauge) * imaginaryUnitGauge := by noncomm_ring

end BranchedSpinorMonodromy
end MonopoleEquations
