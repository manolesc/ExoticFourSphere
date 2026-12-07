import MonopoleEquations.GaugeRepresentations.DoubletDefectGaugeBound
import MonopoleEquations.GaugeRepresentations.FreeOrbitSlice
import MonopoleEquations.GaugeRepresentations.LocalSliceCoordinatesFromChart
import MonopoleEquations.GaugeRepresentations.UnitaryChart
import MonopoleEquations.GaugeRepresentations.FreeActionNearOrbit
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric
noncomputable section
namespace MonopoleEquations.PointwiseGaugeDefect
open PlanarFieldEquations

theorem pointwiseUnitaryGauge : ExistsPointwiseUnitaryGauge := by
  obtain ⟨hcS, hc0, hcU, -, -⟩ := (Fact.out : UnitaryChartSmoothLocalInverse) 2 2
  obtain ⟨δ₁, hδ₁, hS⟩ := existsSliceOfFreeOrbit 2 2 MatterSpace bifundamentalDoubletFirstRep basePointSpinor bifundamentalDoubletFirstRep_isQuaternionicUnitary NearOrbitFreeness.eq_zero_of_infinitesimalAction_basePointSpinor_eq_zero NearOrbitFreeness.groupAction_eq_one_of_groupAction_basePointSpinor_eq
  have SA := hS δ₁ hδ₁ le_rfl
  obtain ⟨ε, ξf, φf, hε, hξs, hφs, hξ0, hφ0, hrep, -⟩ :=
    localSliceCoordinates_of_unitaryChartSmoothLocalInverse 2 2 MatterSpace bifundamentalDoubletFirstRep basePointSpinor bifundamentalDoubletFirstRep_isQuaternionicUnitary NearOrbitFreeness.eq_zero_of_infinitesimalAction_basePointSpinor_eq_zero
  have hφc : ContinuousAt φf basePointSpinor := hφs.continuousOn.continuousAt (ball_mem_nhds basePointSpinor hε)
  obtain ⟨b, hb, hb'⟩ := Metric.continuousAt_iff.1 hφc δ₁ hδ₁
  set δ₀ := min (δ₁ / 2) (min ε b / 2) with hδ₀def
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) (by have := lt_min hε hb; linarith)
  have h2ε : 2 * δ₀ ≤ ε := by
    have := min_le_right (δ₁ / 2) (min ε b / 2); have := min_le_left ε b; linarith
  have h2b : 2 * δ₀ ≤ b := by
    have := min_le_right (δ₁ / 2) (min ε b / 2); have := min_le_right ε b; linarith
  have hδ₀₁ : δ₀ < δ₁ := by have := min_le_left (δ₁ / 2) (min ε b / 2); linarith
  set k : MatterSpace → GaugeAmbientAlgebra 2 2 := fun v => InfinitesimalGaugeAlgebra.unitaryChart (-ξf v) with hkdef
  have hkU : ∀ v, k v ∈ unitary (GaugeAmbientAlgebra 2 2) := fun v => (hcU _).1
  have hkey : ∀ v ∈ ball basePointSpinor ε, bifundamentalDoubletFirstRep.groupAction (k v) v = basePointSpinor + φf v := by
    intro v hv
    calc bifundamentalDoubletFirstRep.groupAction (k v) v = bifundamentalDoubletFirstRep.groupAction (k v) (bifundamentalDoubletFirstRep.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (ξf v)) (basePointSpinor + φf v)) := by
          rw [(hrep v hv).2]
      _ = basePointSpinor + φf v := by
          simp only [hkdef]
          rw [← (hcU (ξf v)).2]
          show (bifundamentalDoubletFirstRep.groupAction (star (InfinitesimalGaugeAlgebra.unitaryChart (ξf v))) * bifundamentalDoubletFirstRep.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (ξf v))) (basePointSpinor + φf v) = basePointSpinor + φf v
          rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_star_mul_self (hcU _).1, ContinuousLinearMap.one_apply]
  have hkS : ∀ v ∈ ball basePointSpinor (2 * δ₀), InSlice (1 * ‖v - basePointSpinor‖) (bifundamentalDoubletFirstRep.groupAction (k v) v) := by
    intro v hv
    have hvε : v ∈ ball basePointSpinor ε := ball_subset_ball h2ε hv
    have hφn : ‖φf v‖ < δ₁ := by
      have := hb' (x := v) (lt_of_lt_of_le (mem_ball.1 hv) h2b)
      rwa [hφ0, dist_zero_right] at this
    obtain ⟨hsl, -⟩ := hrep v hvε
    have hd := SA.infDist_orbit_eq_norm (φf v) hsl hφn
    have hle : infDist (basePointSpinor + φf v) (bifundamentalDoubletFirstRep.orbit basePointSpinor) ≤ ‖v - basePointSpinor‖ := by
      rw [← hkey v hvε]
      refine (infDist_le_dist_of_mem (show bifundamentalDoubletFirstRep.groupAction (k v) basePointSpinor ∈ bifundamentalDoubletFirstRep.orbit basePointSpinor from ⟨k v, hkU v, rfl⟩)).trans
        (le_of_eq ?_)
      rw [dist_eq_norm, ← map_sub, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (hkU v)]
    unfold InSlice
    rw [hkey v hvε, add_sub_cancel_left, one_mul]
    exact ⟨hd ▸ hle, fun ξ => by rw [real_inner_comm]; exact hsl ξ⟩
  refine ⟨δ₀, hδ₀, 1, le_rfl, ?_, ?_, k, ?_, ?_, fun v hv => ⟨hkU v, hkS v hv⟩⟩
  · intro δ hδ v ⟨g0, hg0, hd⟩
    set v' := bifundamentalDoubletFirstRep.groupAction (star g0) v with hv'def
    have hv' : ‖v' - basePointSpinor‖ < δ := by
      have : v' - basePointSpinor = bifundamentalDoubletFirstRep.groupAction (star g0) (v - bifundamentalDoubletFirstRep.groupAction g0 basePointSpinor) := by
        rw [map_sub, NearOrbitFreeness.bifundamentalDoubletFirstRep_groupAction_star_groupAction hg0]
      rw [this, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (Unitary.star_mem hg0)]; exact hd
    have hvb : v' ∈ ball basePointSpinor (2 * δ₀) := by
      rw [mem_ball, dist_eq_norm]; linarith
    refine ⟨k v' * star g0, mul_mem (hkU v') (Unitary.star_mem hg0), ?_⟩
    have e : bifundamentalDoubletFirstRep.groupAction (k v' * star g0) v = bifundamentalDoubletFirstRep.groupAction (k v') v' := by
      rw [NearOrbitFreeness.bifundamentalDoubletFirstRep_groupAction_mul_apply]
    rw [e]
    obtain ⟨h1, h2⟩ := hkS v' hvb
    exact ⟨by linarith, h2⟩
  · intro v g hg hv hgv
    have hsl1 : v - basePointSpinor ∈ bifundamentalDoubletFirstRep.slice basePointSpinor := fun ξ => by rw [real_inner_comm]; exact hv.2 ξ
    have hsl2 : bifundamentalDoubletFirstRep.groupAction g v - basePointSpinor ∈ bifundamentalDoubletFirstRep.slice basePointSpinor := fun ξ => by rw [real_inner_comm]; exact hgv.2 ξ
    have n1 : ‖v - basePointSpinor‖ < δ₁ := by have := hv.1; linarith
    have n2 : ‖bifundamentalDoubletFirstRep.groupAction g v - basePointSpinor‖ < δ₁ := by have := hgv.1; linarith
    exact (SA.eq_and_groupAction_eq_one_of_mem_slice g hg _ hsl1 _ hsl2 n1 n2 (by rw [add_sub_cancel, add_sub_cancel])).2
  · exact (hcS.comp_contDiffOn hξs.neg).mono (ball_subset_ball h2ε)
  · simp [hkdef, hξ0, hc0]

theorem exists_norm_add_le_norm_add_gaugeAction_of_inSlice : ∃ c > 0, ∃ δ > 0, ∀ v, InSlice δ v → ∀ ξ : GaugeAlgebra, ∀ w, (∀ η, ⟪w, infinitesimalRepresentation η basePointSpinor⟫ = 0) →
    c * (‖ξ‖ + ‖w‖) ≤ ‖w + infinitesimalRepresentation ξ v‖ := by
  set K := ‖(infinitesimalRepresentation : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace)‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  refine ⟨1 / 4, by norm_num, 1 / (4 * (K + 1)), by positivity, fun v hv ξ w hw => ?_⟩
  have hl := NearOrbitFreeness.norm_le_norm_infinitesimalAction_basePointSpinor ξ
  have horth : ⟪w, infinitesimalRepresentation ξ basePointSpinor⟫ = 0 := hw ξ
  set A := ‖w + infinitesimalRepresentation ξ basePointSpinor‖ with hA
  have hA2 : A ^ 2 = ‖w‖ ^ 2 + ‖infinitesimalRepresentation ξ basePointSpinor‖ ^ 2 := by
    rw [hA, norm_add_sq_real, horth]; ring
  have hsq : ((‖ξ‖ + ‖w‖) / 2) ^ 2 ≤ A ^ 2 := by
    have := norm_nonneg ξ
    have := norm_nonneg w
    nlinarith [sq_nonneg (‖ξ‖ - ‖w‖), mul_le_mul hl hl (norm_nonneg _) (norm_nonneg _)]
  have hA' : (‖ξ‖ + ‖w‖) / 2 ≤ A :=
    (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq
  have hpert : ‖infinitesimalRepresentation ξ (v - basePointSpinor)‖ ≤ ‖ξ‖ / 4 := by
    have h1 := (infinitesimalRepresentation : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace).le_opNorm₂ ξ (v - basePointSpinor)
    have h2 : K * ‖ξ‖ * ‖v - basePointSpinor‖ ≤ K * ‖ξ‖ * (1 / (4 * (K + 1))) :=
      mul_le_mul_of_nonneg_left hv.1 (by positivity)
    have h3 : K * (1 / (4 * (K + 1))) ≤ 1 / 4 := by
      rw [div_eq_mul_inv, one_mul, mul_inv, ← mul_assoc, mul_comm K, mul_assoc]
      have : K * (K + 1)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
      nlinarith [inv_nonneg.2 (show (0:ℝ) ≤ 4 by norm_num)]
    have h4 : K * ‖ξ‖ * (1 / (4 * (K + 1))) ≤ ‖ξ‖ / 4 := by
      have := mul_le_mul_of_nonneg_left h3 (norm_nonneg ξ)
      nlinarith
    linarith
  have e : w + infinitesimalRepresentation ξ v = (w + infinitesimalRepresentation ξ basePointSpinor) + infinitesimalRepresentation ξ (v - basePointSpinor) := by rw [map_sub]; abel
  have := norm_sub_norm_le (w + infinitesimalRepresentation ξ basePointSpinor) (-infinitesimalRepresentation ξ (v - basePointSpinor))
  rw [sub_neg_eq_add, norm_neg, ← e] at this
  have := norm_nonneg w
  linarith

end MonopoleEquations.PointwiseGaugeDefect
