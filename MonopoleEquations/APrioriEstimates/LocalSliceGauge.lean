import MonopoleEquations.APrioriEstimates.LocalOperatorCongruence
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LocalUnitaryGauge

theorem isSmoothOn_mono {e : Frame} {U V : Set RealFourSpace} (he : e.IsSmoothOn U) (hV : IsOpen V) (h : V ⊆ U) :
    e.IsSmoothOn V := ⟨hV, he.contDiffOn.mono h, fun x hx => he.isInvertible x (h hx)⟩

theorem isSmoothUnitaryOn_mono {g : RealFourSpace → GaugeAmbientAlgebra 2 2} {U V : Set RealFourSpace} (hg : IsSmoothUnitaryOn g U) (h : V ⊆ U) : IsSmoothUnitaryOn g V :=
  ⟨hg.contDiffOn.mono h, fun x hx => hg.mem_unitary x (h hx)⟩

theorem gaugeTransform_congr (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra 2 2} (A : GaugePotential 2 2) {x : RealFourSpace} (h : g =ᶠ[𝓝 x] g') :
    gaugeTransform e g A x = gaugeTransform e g' A x := by
  simp only [gaugeTransform, frameDeriv_congr_of_eventuallyEq e h, h.eq_of_nhds]

theorem gaugeTransform_const (e : Frame) {c : GaugeAmbientAlgebra 2 2} (hc : InfinitesimalGaugeAlgebra.adjointAction c = 1) (B : GaugePotential 2 2) (x : RealFourSpace) :
    gaugeTransform e (fun _ => c) B x = B x := by
  ext i
  simp [gaugeTransform, Frame.directionalDeriv, hc]

def actionKernel : Set (GaugeAmbientAlgebra 2 2) :=
  (fun p : ℝ × ℝ => centralElement ![p.1, p.2] ![(p.1 : ℂ), (p.1 : ℂ)]) '' (({1, -1} : Set ℝ) ×ˢ ({1, -1} : Set ℝ))

theorem actionKernel_finite : actionKernel.Finite :=
  (((Set.toFinite _).prod (Set.toFinite _))).image _

theorem mem_actionKernel [Fact BifundamentalDoubletFirstRepKernel] {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (h : bifundamentalDoubletFirstRep.groupAction g = 1) :
    g ∈ actionKernel := by
  obtain ⟨e₁, e₂, h1, h2, rfl⟩ := ((Fact.out : BifundamentalDoubletFirstRepKernel) g hg).1 h
  exact ⟨(e₁, e₂), ⟨h1, h2⟩, rfl⟩

theorem eventuallyEq_const_of_mem_actionKernel {O : Set RealFourSpace} (hO : IsOpen O) {h : RealFourSpace → GaugeAmbientAlgebra 2 2} (hc : ContinuousOn h O)
    (hk : ∀ w ∈ O, h w ∈ actionKernel) {w : RealFourSpace} (hw : w ∈ O) : h =ᶠ[𝓝 w] fun _ => h w := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO w hw
  filter_upwards [ball_mem_nhds w hε] with z hz
  exact (convex_ball w ε).isPreconnected.constant_of_mapsTo actionKernel_finite.isDiscrete (hc.mono hb)
    (fun y hy => hk y (hb hy)) hz (mem_ball_self hε)

theorem act_eq_and_gaugeTransform_eq_of_mem_slice [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact BifundamentalDoubletFirstRepKernel] [Fact CurvatureGaugeCovariant] {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n)
    {e : Frame} {A : GaugePotential 2 2} {Φ : RealFourSpace → RepresentationSpace} {O : Set RealFourSpace} {g g' : RealFourSpace → GaugeAmbientAlgebra 2 2}
    (he : e.IsSmoothOn O) (hA : ContDiffOn ℝ ∞ A O) (hg : IsSmoothUnitaryOn g O) (hg' : IsSmoothUnitaryOn g' O)
    (hs : ∀ w ∈ O, bifundamentalDoubletFirstRep.groupAction (g w) (Φ w) - firstRepBasePointAtOne ∈ normalSlice ∧ ‖bifundamentalDoubletFirstRep.groupAction (g w) (Φ w) - firstRepBasePointAtOne‖ < δ₀)
    (hs' : ∀ w ∈ O, bifundamentalDoubletFirstRep.groupAction (g' w) (Φ w) - firstRepBasePointAtOne ∈ normalSlice ∧ ‖bifundamentalDoubletFirstRep.groupAction (g' w) (Φ w) - firstRepBasePointAtOne‖ < δ₀)
    {w : RealFourSpace} (hw : w ∈ O) :
    bifundamentalDoubletFirstRep.groupAction (g' w) (Φ w) = bifundamentalDoubletFirstRep.groupAction (g w) (Φ w) ∧ gaugeTransform e g' A w = gaugeTransform e g A w := by
  have hP : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  set h : RealFourSpace → GaugeAmbientAlgebra 2 2 := fun z => g' z * star (g z) with hh
  have hu : ∀ z ∈ O, h z ∈ unitary (GaugeAmbientAlgebra 2 2) := fun z hz =>
    Submonoid.mul_mem _ (hg'.mem_unitary z hz) (Unitary.star_mem (hg.mem_unitary z hz))
  have key : ∀ z ∈ O, bifundamentalDoubletFirstRep.groupAction (h z) = 1 ∧ InfinitesimalGaugeAlgebra.adjointAction (h z) = 1 ∧
      bifundamentalDoubletFirstRep.groupAction (g' z) (Φ z) = bifundamentalDoubletFirstRep.groupAction (g z) (Φ z) := by
    intro z hz
    have hact : bifundamentalDoubletFirstRep.groupAction (h z) (firstRepBasePointAtOne + (bifundamentalDoubletFirstRep.groupAction (g z) (Φ z) - firstRepBasePointAtOne)) =
        firstRepBasePointAtOne + (bifundamentalDoubletFirstRep.groupAction (g' z) (Φ z) - firstRepBasePointAtOne) := by
      rw [add_sub_cancel, add_sub_cancel, hh]
      simp only
      rw [hP.groupAction_mul, ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply (bifundamentalDoubletFirstRep.groupAction (star (g z))),
        hP.groupAction_star_mul_self (hg.mem_unitary z hz), ContinuousLinearMap.one_apply]
    obtain ⟨h1, h2, h3, -⟩ := hT.eq_of_groupAction_seed_add_eq (h z) (hu z hz) _ (hs z hz).1 _ (hs' z hz).1 (hs z hz).2
      (hs' z hz).2 hact
    exact ⟨h2, h3, sub_left_injective h1⟩
  refine ⟨(key w hw).2.2, ?_⟩
  have hc : ContinuousOn h O := hg'.contDiffOn.continuousOn.mul hg.contDiffOn.continuousOn.star
  have hloc := eventuallyEq_const_of_mem_actionKernel he.isOpen hc (fun z hz => mem_actionKernel (hu z hz) (key z hz).1) hw
  have hev : g' =ᶠ[𝓝 w] fun z => h w * g z := by
    filter_upwards [hloc, he.isOpen.mem_nhds hw] with z hz hzO
    rw [← hz, hh]
    simp only
    rw [mul_assoc, Unitary.star_mul_self_of_mem (hg.mem_unitary z hzO), mul_one]
  have hconst : IsSmoothUnitaryOn (fun _ => h w) O := ⟨contDiffOn_const, fun _ _ => hu w hw⟩
  obtain ⟨-, -, -, hgrp, -⟩ := (Fact.out : CurvatureGaugeCovariant) 2 2 e O A g he hA hg
  rw [gaugeTransform_congr e A hev, ← hgrp _ hconst hw, gaugeTransform_const e (key w hw).2.1]

structure IsSliceGaugeOn (D : LocalConfiguration 2 2 RepresentationSpace) (δ₀ : ℝ) (O : Set RealFourSpace) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) : Prop where
  isOpen : IsOpen O
  subset_domain : O ⊆ D.domain
  isSmoothUnitaryOn : IsSmoothUnitaryOn g O
  mem_normalSlice_and_norm_lt : ∀ w ∈ O, bifundamentalDoubletFirstRep.groupAction (g w) (D.spinor w) - firstRepBasePointAtOne ∈ normalSlice ∧ ‖bifundamentalDoubletFirstRep.groupAction (g w) (D.spinor w) - firstRepBasePointAtOne‖ < δ₀

theorem exists_isSliceGaugeOn {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) {D : LocalConfiguration 2 2 RepresentationSpace} (hok : D.IsSmooth)
    (hd : ∀ y ∈ D.domain, distSeedOrbit (D.spinor y) < δ₀) {y : RealFourSpace} (hy : y ∈ D.domain) :
    ∃ O g, IsSliceGaugeOn D δ₀ O g ∧ y ∈ O := by
  obtain ⟨W, γ, hW, hyW, hγ, hγW⟩ := hT.exists_smooth_local_slice_gauge (D.spinor y) (hd y hy)
  refine ⟨D.domain ∩ D.spinor ⁻¹' W, fun z => γ (D.spinor z), ⟨?_, inter_subset_left, ⟨?_, ?_⟩, ?_⟩, ⟨hy, hyW⟩⟩
  · exact hok.spinor_contDiffOn.continuousOn.isOpen_inter_preimage hok.frame_isSmoothOn.isOpen hW
  · exact hγ.comp (hok.spinor_contDiffOn.mono inter_subset_left) (fun z hz => hz.2)
  · exact fun z hz => (hγW _ hz.2).1
  · exact fun z hz => ⟨(hγW _ hz.2).2.1, (hγW _ hz.2).2.2⟩

end LocalUnitaryGauge
end MonopoleEquations
