import MonopoleEquations.APrioriEstimates.LocalSliceGauge
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LocalUnitaryGauge

theorem exists_isUnitaryGauge_locEq [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact BifundamentalDoubletFirstRepKernel] [Fact CurvatureGaugeCovariant] [Fact SeedAndUnitaryGaugeReduction] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra}
    (hT : OrbitTubularNeighborhood δ₀ n) (D : LocalConfiguration 2 2 RepresentationSpace) (f : RealFourSpace → ℝ) (hok : D.IsSmooth) (hf : ContDiffOn ℝ ∞ f D.domain)
    (hd : ∀ y ∈ D.domain, distSeedOrbit (D.spinor y) < δ₀) :
    ∃ (a : GaugePotential 2 2) (φ : RealFourSpace → RepresentationSpace), IsUnitaryGauge D.frame D.domain f a φ ∧ (∀ y ∈ D.domain, ‖φ y‖ < δ₀) ∧
      D.IsLocallyGaugeEquivalent (fun y => seedPotential D.frame f y + a y) fun y => firstRepBasePointAtOne + φ y := by
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  have hex : ∀ z, ∃ p : Set RealFourSpace × (RealFourSpace → GaugeAmbientAlgebra 2 2), z ∈ D.domain → IsSliceGaugeOn D δ₀ p.1 p.2 ∧ z ∈ p.1 := by
    intro z
    by_cases hz : z ∈ D.domain
    · obtain ⟨O, g, hg, hzO⟩ := exists_isSliceGaugeOn hT hok hd hz
      exact ⟨(O, g), fun _ => ⟨hg, hzO⟩⟩
    · exact ⟨(∅, fun _ => 1), fun h => absurd h hz⟩
  choose G hG using hex
  obtain ⟨φ, hφ⟩ : ∃ φ : RealFourSpace → RepresentationSpace, ∀ z, φ z = bifundamentalDoubletFirstRep.groupAction ((G z).2 z) (D.spinor z) - firstRepBasePointAtOne := ⟨_, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : GaugePotential 2 2, ∀ z, a z = gaugeTransform D.frame (G z).2 D.potential z - seedPotential D.frame f z :=
    ⟨_, fun _ => rfl⟩
  have hloc : ∀ O g, IsSliceGaugeOn D δ₀ O g → ∀ w ∈ O, φ w = bifundamentalDoubletFirstRep.groupAction (g w) (D.spinor w) - firstRepBasePointAtOne ∧
      a w = gaugeTransform D.frame g D.potential w - seedPotential D.frame f w := by
    intro O g hg w hw
    obtain ⟨hg', hw'⟩ := hG w (hg.subset_domain hw)
    have hO : IsOpen (O ∩ (G w).1) := hg.isOpen.inter hg'.isOpen
    have hsub : O ∩ (G w).1 ⊆ D.domain := inter_subset_left.trans hg.subset_domain
    obtain ⟨c1, c2⟩ := act_eq_and_gaugeTransform_eq_of_mem_slice hT (isSmoothOn_mono hok.frame_isSmoothOn hO hsub) (hok.potential_contDiffOn.mono hsub)
      (isSmoothUnitaryOn_mono hg.isSmoothUnitaryOn inter_subset_left) (isSmoothUnitaryOn_mono hg'.isSmoothUnitaryOn inter_subset_right)
      (fun z hz => hg.mem_normalSlice_and_norm_lt z hz.1) (fun z hz => hg'.mem_normalSlice_and_norm_lt z hz.2) ⟨hw, hw'⟩
    exact ⟨by rw [hφ, c1], by rw [ha, c2]⟩
  have hseed : ContDiffOn ℝ ∞ (seedPotential D.frame f) D.domain := ((Fact.out : SeedAndUnitaryGaugeReduction) D.frame D.domain f hok.frame_isSmoothOn hf).2.2.2.1
  have hgA : ∀ O g, IsSliceGaugeOn D δ₀ O g → ContDiffOn ℝ ∞ (gaugeTransform D.frame g D.potential) O := fun O g hg =>
    ((Fact.out : CurvatureGaugeCovariant) 2 2 D.frame O D.potential g (isSmoothOn_mono hok.frame_isSmoothOn hg.isOpen hg.subset_domain) (hok.potential_contDiffOn.mono hg.subset_domain)
      hg.isSmoothUnitaryOn).1
  have hgΦ : ∀ O g, IsSliceGaugeOn D δ₀ O g → ContDiffOn ℝ ∞ (fun z => bifundamentalDoubletFirstRep.groupAction (g z) (D.spinor z)) O :=
    fun O g hg => (hP.contDiff_groupAction.comp_contDiffOn hg.isSmoothUnitaryOn.contDiffOn).clm_apply (hok.spinor_contDiffOn.mono hg.subset_domain)
  refine ⟨a, φ, ⟨hok.frame_isSmoothOn, hf, ?_, ?_, fun y hy => ?_⟩, fun y hy => ?_, fun y hy => ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
    obtain ⟨O, g, hg, hyO⟩ := exists_isSliceGaugeOn hT hok hd hy
    exact ⟨O, hg.isOpen, hyO, (((hgA O g hg).sub (hseed.mono hg.subset_domain)).congr
      fun w hw => (hloc O g hg w hw).2).mono inter_subset_right⟩
  · refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
    obtain ⟨O, g, hg, hyO⟩ := exists_isSliceGaugeOn hT hok hd hy
    exact ⟨O, hg.isOpen, hyO, (((hgΦ O g hg).sub contDiffOn_const).congr
      fun w hw => (hloc O g hg w hw).1).mono inter_subset_right⟩
  · rw [hφ]; exact ((hG y hy).1.mem_normalSlice_and_norm_lt y (hG y hy).2).1
  · rw [hφ]; exact ((hG y hy).1.mem_normalSlice_and_norm_lt y (hG y hy).2).2
  · obtain ⟨O, g, hg, hyO⟩ := exists_isSliceGaugeOn hT hok hd hy
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hg.isOpen y hyO
    refine ⟨r, hr, g, hb.trans hg.subset_domain, isSmoothUnitaryOn_mono hg.isSmoothUnitaryOn hb, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := hloc O g hg z (hb hz)
    constructor
    · show gaugeTransform D.frame g D.potential z = seedPotential D.frame f z + a z
      rw [h2]; abel
    · show bifundamentalDoubletFirstRep.groupAction (g z) (D.spinor z) = firstRepBasePointAtOne + φ z
      rw [h1]; abel

theorem eq_on_of_isUnitaryGauge_of_isLocallyGaugeEquivalent [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact BifundamentalDoubletFirstRepKernel] [Fact CurvatureGaugeCovariant] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra}
    (hT : OrbitTubularNeighborhood δ₀ n) (D : LocalConfiguration 2 2 RepresentationSpace) (f : RealFourSpace → ℝ) (hok : D.IsSmooth) :
    ∀ a φ a' φ', IsUnitaryGauge D.frame D.domain f a φ → IsUnitaryGauge D.frame D.domain f a' φ' → (∀ y ∈ D.domain, ‖φ y‖ < δ₀ ∧ ‖φ' y‖ < δ₀) →
      D.IsLocallyGaugeEquivalent (fun y => seedPotential D.frame f y + a y) (fun y => firstRepBasePointAtOne + φ y) →
      D.IsLocallyGaugeEquivalent (fun y => seedPotential D.frame f y + a' y) (fun y => firstRepBasePointAtOne + φ' y) →
      ∀ y ∈ D.domain, a y = a' y ∧ φ y = φ' y := by
  intro a φ a' φ' hu hu' hn hl hl' y hy
  obtain ⟨r1, hr1, g1, hb1, hg1, he1⟩ := hl y hy
  obtain ⟨r2, hr2, g2, hb2, hg2, he2⟩ := hl' y hy
  have hB1 : ball y (min r1 r2) ⊆ ball y r1 := ball_subset_ball (min_le_left _ _)
  have hB2 : ball y (min r1 r2) ⊆ ball y r2 := ball_subset_ball (min_le_right _ _)
  have hBU : ball y (min r1 r2) ⊆ D.domain := hB1.trans hb1
  have hyB : y ∈ ball y (min r1 r2) := mem_ball_self (lt_min hr1 hr2)
  have hs1 : ∀ w ∈ ball y (min r1 r2), bifundamentalDoubletFirstRep.groupAction (g1 w) (D.spinor w) - firstRepBasePointAtOne ∈ normalSlice ∧
      ‖bifundamentalDoubletFirstRep.groupAction (g1 w) (D.spinor w) - firstRepBasePointAtOne‖ < δ₀ := by
    intro w hw
    have : bifundamentalDoubletFirstRep.groupAction (g1 w) (D.spinor w) = firstRepBasePointAtOne + φ w := (he1 w (hB1 hw)).2
    rw [this, add_sub_cancel_left]
    exact ⟨hu.mem_normalSlice w (hBU hw), (hn w (hBU hw)).1⟩
  have hs2 : ∀ w ∈ ball y (min r1 r2), bifundamentalDoubletFirstRep.groupAction (g2 w) (D.spinor w) - firstRepBasePointAtOne ∈ normalSlice ∧
      ‖bifundamentalDoubletFirstRep.groupAction (g2 w) (D.spinor w) - firstRepBasePointAtOne‖ < δ₀ := by
    intro w hw
    have : bifundamentalDoubletFirstRep.groupAction (g2 w) (D.spinor w) = firstRepBasePointAtOne + φ' w := (he2 w (hB2 hw)).2
    rw [this, add_sub_cancel_left]
    exact ⟨hu'.mem_normalSlice w (hBU hw), (hn w (hBU hw)).2⟩
  obtain ⟨c1, c2⟩ := act_eq_and_gaugeTransform_eq_of_mem_slice hT (isSmoothOn_mono hok.frame_isSmoothOn isOpen_ball hBU) (hok.potential_contDiffOn.mono hBU)
    (isSmoothUnitaryOn_mono hg1 hB1) (isSmoothUnitaryOn_mono hg2 hB2) hs1 hs2 hyB
  have e1A : gaugeTransform D.frame g1 D.potential y = seedPotential D.frame f y + a y := (he1 y (hB1 hyB)).1
  have e2A : gaugeTransform D.frame g2 D.potential y = seedPotential D.frame f y + a' y := (he2 y (hB2 hyB)).1
  have e1Φ : bifundamentalDoubletFirstRep.groupAction (g1 y) (D.spinor y) = firstRepBasePointAtOne + φ y := (he1 y (hB1 hyB)).2
  have e2Φ : bifundamentalDoubletFirstRep.groupAction (g2 y) (D.spinor y) = firstRepBasePointAtOne + φ' y := (he2 y (hB2 hyB)).2
  rw [e1A, e2A] at c2
  rw [e1Φ, e2Φ] at c1
  exact ⟨(add_left_cancel c2).symm, (add_left_cancel c1).symm⟩

end LocalUnitaryGauge
end MonopoleEquations
