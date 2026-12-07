import MonopoleEquations.BubbleTreeModels.EnergySpreadScaleBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeContinuity
variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure IsRegularOn (Λ : ChartPotentialData r s V k) (U : Set RealFourSpace) : Prop where
  convex : Convex ℝ U
  contDiffOn_potential : ContDiffOn ℝ ∞ Λ.potential U
  frame_isSmoothOn : Λ.frame.IsSmoothOn U
  continuous_outerCutoff_and_tsupport_subset : Continuous Λ.outerCutoff ∧ tsupport Λ.outerCutoff ⊆ U
  innerCutoff_continuous_tsupport_subset_nonneg : Continuous Λ.innerCutoff ∧ tsupport Λ.innerCutoff ⊆ U ∧ ∀ y, 0 ≤ Λ.innerCutoff y
  continuousOn_localSections : ∀ j, ContinuousOn (Λ.localSections j) U
  functional_isIntegral : IsBoundedDensityPlusAtoms Λ.energyFunctional

variable {Λ : ChartPotentialData r s V k} {U : Set RealFourSpace} {T : Type*} [TopologicalSpace T]

theorem continuousAt_comp_of_continuousOn_of_isOpen {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {f : E → F} {O : Set E}
    (hf : ContinuousOn f O) (hO : IsOpen O) {u : T → E} {t : T} (hu : ContinuousAt u t) (h : u t ∈ O) :
    ContinuousAt (fun t => f (u t)) t := (hf.continuousAt (hO.mem_nhds h)).comp hu
theorem continuous_comp_of_continuousOn {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {f : E → F} {O : Set E}
    (hf : ContinuousOn f O) {u : T → E} (hu : Continuous u) (h : ∀ t, u t ∈ O) :
    Continuous (fun t => f (u t)) := hf.comp_continuous hu h

theorem IsRegularOn.continuousAt_segmentParallelTransport [Fact SegmentTransportProperties] (h : IsRegularOn Λ U) {a b : T → RealFourSpace} {t : T} (ha : ContinuousAt a t)
    (hb : ContinuousAt b t) (h1 : a t ∈ U) (h2 : b t ∈ U) : ContinuousAt (fun t => segmentParallelTransport Λ.potential (a t) (b t)) t :=
  continuousAt_comp_of_continuousOn_of_isOpen (f := fun w : RealFourSpace × RealFourSpace => segmentParallelTransport Λ.potential w.1 w.2) (u := fun t => (a t, b t))
    ((Fact.out : SegmentTransportProperties) r s U Λ.potential h.frame_isSmoothOn.isOpen h.convex h.contDiffOn_potential).2.1.continuousOn
    (h.frame_isSmoothOn.isOpen.prod h.frame_isSmoothOn.isOpen) (ha.prodMk hb) ⟨h1, h2⟩
theorem IsRegularOn.continuousAt_radialGauge [Fact SegmentTransportProperties] (h : IsRegularOn Λ U) {a b : T → RealFourSpace} {g : T → GaugeGroup r s} {t : T}
    (ha : ContinuousAt a t) (hg : ContinuousAt g t) (hb : ContinuousAt b t) (h1 : a t ∈ U) (h2 : b t ∈ U) :
    ContinuousAt (fun t => Λ.radialGauge (a t) (g t) (b t)) t :=
  (h.continuousAt_segmentParallelTransport ha hb h1 h2).mul (continuous_subtype_val.continuousAt.comp hg)

theorem IsRegularOn.continuous_holonomyPairing [Fact SegmentTransportProperties] (h : IsRegularOn Λ U) {y : T → RealFourSpace} {g : T → GaugeGroup r s} {κ : T → RealFourSpace → RealFourSpace}
    (hy : Continuous y) (hU : U.Nonempty → ∀ t, y t ∈ U) (hg : Continuous g)
    (hκ : Continuous fun p : T × RealFourSpace => κ p.1 p.2) {φ : RealFourSpace × RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ)
    (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) : Continuous fun t => Λ.holonomyPairing (y t) (g t) (κ t) φ ℓ := by
  refine continuous_integral_mul_of_hasCompactSupport hφ.1.continuous hφ.2 fun p _ => ?_
  have k1 : ContinuousAt (fun p : T × RealFourSpace × RealFourSpace => κ p.1 p.2.1) p :=
    (hκ.comp (f := fun p : T × RealFourSpace × RealFourSpace => (p.1, p.2.1)) (by fun_prop)).continuousAt
  have k2 : ContinuousAt (fun p : T × RealFourSpace × RealFourSpace => κ p.1 p.2.2) p :=
    (hκ.comp (f := fun p : T × RealFourSpace × RealFourSpace => (p.1, p.2.2)) (by fun_prop)).continuousAt
  have y' : ContinuousAt (fun p : T × RealFourSpace × RealFourSpace => y p.1) p := (hy.comp continuous_fst).continuousAt
  have g' : ContinuousAt (fun p : T × RealFourSpace × RealFourSpace => g p.1) p := (hg.comp continuous_fst).continuousAt
  simp only [mul_assoc (Λ.outerCutoff _)]
  refine continuousAt_comp_smul_of_mem_tsupport h.continuous_outerCutoff_and_tsupport_subset.1 k1 fun m1 => continuousAt_comp_smul_of_mem_tsupport h.continuous_outerCutoff_and_tsupport_subset.1 k2 fun m2 => ℓ.continuous.continuousAt.comp ?_
  have m1 := h.continuous_outerCutoff_and_tsupport_subset.2 m1
  have m2 := h.continuous_outerCutoff_and_tsupport_subset.2 m2
  have my := hU ⟨_, m1⟩ p.1
  exact ((h.continuousAt_radialGauge y' g' k2 my m2).star.mul (h.continuousAt_segmentParallelTransport k1 k2 m1 m2)).mul (h.continuousAt_radialGauge y' g' k1 my m1)

theorem IsRegularOn.continuous_sectionPairing [Fact SegmentTransportProperties] (h : IsRegularOn Λ U) {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {y : T → RealFourSpace} {g : T → GaugeGroup r s}
    {κ : T → RealFourSpace → RealFourSpace} {c : T → ℝ} {u : RealFourSpace → V} (hy : Continuous y) (hU : U.Nonempty → ∀ t, y t ∈ U)
    (hg : Continuous g) (hκ : Continuous fun p : T × RealFourSpace => κ p.1 p.2) (hc : Continuous c)
    (hu : ContinuousOn u U) {φ : RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ) (v : V) :
    Continuous fun t => Λ.sectionPairing P (y t) (g t) (κ t) (c t) u φ v := by
  refine continuous_integral_mul_of_hasCompactSupport hφ.1.continuous hφ.2 fun p _ => ?_
  have k1 := hκ.continuousAt (x := p)
  have y' : ContinuousAt (fun p : T × RealFourSpace => y p.1) p := (hy.comp continuous_fst).continuousAt
  have g' : ContinuousAt (fun p : T × RealFourSpace => g p.1) p := (hg.comp continuous_fst).continuousAt
  simp only [mul_assoc]
  refine (hc.comp continuous_fst).continuousAt.mul (continuousAt_comp_smul_of_mem_tsupport h.continuous_outerCutoff_and_tsupport_subset.1 k1 fun m1 => ?_)
  have m1 := h.continuous_outerCutoff_and_tsupport_subset.2 m1
  have my := hU ⟨_, m1⟩ p.1
  exact ContinuousAt.inner continuousAt_const ((hP.contDiff_groupAction.continuous.continuousAt.comp
    (h.continuousAt_radialGauge y' g' k1 my m1).star).clm_apply (continuousAt_comp_of_continuousOn_of_isOpen hu h.frame_isSmoothOn.isOpen k1 m1))

theorem continuous_leftRightMulCLM_gaugeGroup : Continuous fun h : GaugeGroup 1 0 => leftRightMulCLM (h.1.1 0) 1 :=
  continuous_leftRightMulCLM_one.comp ((continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val))

theorem IsRegularOn.continuous_linearPart (h : IsRegularOn Λ U) {ξ : T → BubbleParameters r s} (hξ : Continuous ξ) (hU : ∀ t, (ξ t).1 ∈ U) :
    Continuous fun t => Λ.linearPart (ξ t) :=
  hξ.snd.fst.smul ((continuous_comp_of_continuousOn h.frame_isSmoothOn.contDiffOn.continuousOn hξ.fst hU).clm_comp (continuous_leftRightMulCLM_gaugeGroup.comp hξ.snd.snd.fst))
theorem IsRegularOn.continuous_affineChart (h : IsRegularOn Λ U) {ξ : T → BubbleParameters r s} (hξ : Continuous ξ) (hU : ∀ t, (ξ t).1 ∈ U)
    {z : T → RealFourSpace} (hz : Continuous z) : Continuous fun t => Λ.affineChart (ξ t) (z t) :=
  hξ.fst.add ((h.continuous_linearPart hξ hU).clm_apply hz)
theorem IsRegularOn.isInvertible_linearPart [Fact LeftRightMulIsDoubleCover] (h : IsRegularOn Λ U) {ξ : BubbleParameters r s} (hU : ξ.1 ∈ U) (hl : 0 < ξ.2.1) :
    (Λ.linearPart ξ).IsInvertible := by
  have h1 := (h.frame_isSmoothOn.isInvertible _ hU).comp (isInvertible_of_norm_map_eq
    ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ 1 (gaugeGroup_one_zero_norm_eq_one ξ.2.2.1) norm_one).1)
  refine isInvertible_of_injective fun a b hab => h1.injective ?_
  exact smul_right_injective RealFourSpace hl.ne' hab
theorem IsRegularOn.continuous_inverse_linearPart [Fact LeftRightMulIsDoubleCover] (h : IsRegularOn Λ U) {ξ : T → BubbleParameters r s} (hξ : Continuous ξ) (hU : ∀ t, (ξ t).1 ∈ U)
    (hl : ∀ t, 0 < (ξ t).2.1) : Continuous fun t => (Λ.linearPart (ξ t)).inverse :=
  continuous_iff_continuousAt.2 fun t =>
    ((h.isInvertible_linearPart (hU t) (hl t)).contDiffAt_map_inverse (n := 0)).continuousAt.comp
      (f := fun t => Λ.linearPart (ξ t)) (h.continuous_linearPart hξ hU).continuousAt

theorem IsRegularOn.continuous_energyFunctional_comp_rescaledCoord (h : IsRegularOn Λ U) {φ : RealFourSpace → ℝ} (hφ : IsBoundedContinuous φ) {y : T → RealFourSpace} {l : T → ℝ} (hy : Continuous y)
    (hU : ∀ t, y t ∈ U) (hl : Continuous l) (h0 : ∀ t, 0 < l t) :
    Continuous fun t => Λ.energyFunctional fun u => φ (Λ.rescaledCoord (y t) (l t) u) :=
  (h.functional_isIntegral.continuous_apply_comp_affine hφ).comp (f := fun t => (y t, (l t)⁻¹ • (Λ.frame (y t)).inverse))
    (hy.prodMk ((hl.inv₀ fun t => (h0 t).ne').smul (continuous_comp_of_continuousOn h.frame_isSmoothOn.contDiffOn_coframe.continuousOn hy hU)))
theorem IsRegularOn.continuous_localMass (h : IsRegularOn Λ U) {y : T → RealFourSpace} {l : T → ℝ} (hy : Continuous y)
    (hU : ∀ t, y t ∈ U) (hl : Continuous l) (h0 : ∀ t, 0 < l t) :
    Continuous fun t => Λ.localMass (y t) (l t) := h.continuous_energyFunctional_comp_rescaledCoord isBoundedContinuous_unitBallBump hy hU hl h0
theorem IsRegularOn.continuous_energySpread (h : IsRegularOn Λ U) {y : T → RealFourSpace} {l : T → ℝ} (hy : Continuous y)
    (hU : ∀ t, y t ∈ U) (hl : Continuous l) (h0 : ∀ t, 0 < l t) :
    Continuous fun t => Λ.energySpread (y t) (l t) :=
  ((h.continuous_localMass hy hU hl h0).mul (h.continuous_energyFunctional_comp_rescaledCoord (isBoundedContinuous_unitBallBump_mul (ψ := fun w => ‖w‖ ^ 2) (by fun_prop)) hy hU hl h0)).sub
    (continuous_finsetSum _ fun m _ =>
      (h.continuous_energyFunctional_comp_rescaledCoord (isBoundedContinuous_unitBallBump_mul (ψ := fun w => w m) (by fun_prop)) hy hU hl h0).pow 2)

end BubbleTreeContinuity
end MonopoleEquations
