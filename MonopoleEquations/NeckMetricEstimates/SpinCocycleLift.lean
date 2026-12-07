import MonopoleEquations.NeckMetricEstimates.SpinLiftCocycleSign
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

namespace SpinCocycleLift

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem isIneffectiveCentral_diagonalGaugeElement_of_sign {P : QuaternionicRepresentation 2 2 RepresentationSpace} (k1 : P.IsIneffectiveCentral 1) (k2 : P.IsIneffectiveCentral (diagonalGaugeElement (-1) (-1))) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) : P.IsIneffectiveCentral (diagonalGaugeElement (ε : ℍ) (ε : ℍ)) ∧
      diagonalGaugeElement (ε : ℍ) (ε : ℍ) ∈ ({1, diagonalGaugeElement (-1) (-1)} : Set (SpinGaugeMonoid 2 2)) := by
  rcases hε with rfl | rfl
  · have : diagonalGaugeElement ((1 : ℝ) : ℍ) ((1 : ℝ) : ℍ) = 1 := by simpa using diagonalGaugeElement_one
    rw [this]; exact ⟨k1, Or.inl rfl⟩
  · have : diagonalGaugeElement ((-1 : ℝ) : ℍ) ((-1 : ℝ) : ℍ) = diagonalGaugeElement (-1) (-1) := by simp
    rw [this]; exact ⟨k2, Or.inr rfl⟩

section
variable {𝒜 : FiniteAtlas X} {N : Fin 4 → Set (RealFourSpace →L[ℝ] RealFourSpace)} {p q : Fin 4 → (RealFourSpace →L[ℝ] RealFourSpace) → ℍ}
  {Oo : Fin 𝒜.numCharts → Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {𝒜' : FiniteAtlas X} {σ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts}
  {idx : Fin 𝒜'.numCharts → Fin 𝒜'.numCharts → Fin 4} {Ω : Set X}

def diagonalBundle {P : QuaternionicRepresentation 2 2 RepresentationSpace} (h : SpinLiftHypotheses N p q Oo σ idx Ω) (k1 : P.IsIneffectiveCentral 1)
    (k2 : P.IsIneffectiveCentral (diagonalGaugeElement (-1) (-1))) : LiftedPrincipalBundle P 𝒜' where
  liftedTransition := liftedTransition p q Oo σ idx
  contDiffOn_liftedTransition := contDiffOn_liftedTransition h
  liftedTransition_mem_unitary := liftedTransition_mem_unitary h
  exists_isIneffectiveCentral_mul_eq := fun j l m x hx => by
    obtain ⟨ε, hε, hev⟩ := liftedTransition_cocycle_eventually h j l m x hx
    exact ⟨_, (isIneffectiveCentral_diagonalGaugeElement_of_sign k1 k2 hε).1, hev⟩

def metricPath {P : QuaternionicRepresentation 2 2 RepresentationSpace} (G : ℝ → OrthonormalFrameMetric 𝒜) (hO : ∀ s, (G s).transitionRotation = Oo) (h : SpinLiftHypotheses N p q Oo σ idx Ω)
    (k1 : P.IsIneffectiveCentral 1) (k2 : P.IsIneffectiveCentral (diagonalGaugeElement (-1) (-1))) (s : ℝ) : CompatibleMetric (diagonalBundle h k1 k2) where
  frame := fun j => (G s).frame (σ j)
  frame_isSmoothOn := fun j => isSmoothOn_mono ((G s).frame_isSmoothOn (σ j)) (h.isAdmissible.isOpen_chartTarget j) (refines_chartTarget_subset h.refines j)
  isTransition := fun j l => by
    refine ⟨?_, contDiffOn_liftedTransition h j l, liftedTransition_mem_unitary h j l⟩
    have hI := (G s).frame_isLocalIsometry (σ j) (σ l)
    rw [← refines_transition_eq h.refines j l] at hI
    exact isLocalIsometry_mono hI (h.isAdmissible.isOpen_overlap j l) (refines_overlap_subset h.refines j l)
      (isSmoothOn_mono ((G s).frame_isSmoothOn (σ l)) (h.isAdmissible.isOpen_chartTarget l) (refines_chartTarget_subset h.refines l))
      (fun y hy => h.isAdmissible.overlap_subset l j (h.isAdmissible.transition_mem_overlap j l y hy))
      (fun y hy => by rw [hO s]; exact frameChange_liftedTransition h j l y hy)

end
end SpinCocycleLift

open SpinCocycleLift in
theorem existsSpinLiftOfRefinement [Fact OrthogonalComplexStructureFacts] : ExistsSpinLiftOfRefinement := by
  intro X _ _ _ _ _ 𝒜 G Ω P k1 k2 hsm hnice hO
  have hL := @Fact.out OrthogonalComplexStructureFacts _
  obtain ⟨N, p, q, hNpq, hlift⟩ := (@Fact.out SpinCoverLiftProperties _).exists_local_sections
  have hIA := @Fact.out LocalIsometryNaturality _
  have hsmO : ∀ a b, ContDiffOn ℝ ∞ ((G 0).transitionRotation a b) (𝒜.overlap a b) := fun a b => hIA.contDiffOn_frameChange ((G 0).frame_isLocalIsometry a b)
  have hadm : ∀ (𝒜 : FiniteAtlas X), 𝒜.IsAdmissible := fun 𝒜 => (@Fact.out AtlasPropertiesHold _) 𝒜
  obtain ⟨𝒜', σ, idx, ⟨hR, hmem⟩, hconv⟩ := exists_isLiftingRefinement_convex N (G 0).transitionRotation (fun i => (hNpq i).1)
    (fun a b => (hsmO a b).continuousOn) (fun a b => (hadm 𝒜).isOpen_overlap a b)
    (fun a b x hx => (hlift _ (hnice a b x hx).1 (hnice a b x hx).2.1).1)
  have h : SpinLiftHypotheses N p q (G 0).transitionRotation σ idx Ω :=
    { refines := hR, transition_mem_liftDomain := hmem, isOpen_liftDomain := fun i => (hNpq i).1, contDiffOn_leftLift := fun i => (hNpq i).2.1,
      contDiffOn_rightLift := fun i => (hNpq i).2.2, norm_eq_one_and_leftRightMul_eq := fun i O hO h1 h2 => (hlift O h1 h2).2 i hO,
      contDiffOn_transition := hsmO, transition_isOrientedOrthogonal := hnice,
      transition_cocycle := fun a b c x hx =>
        ((@Fact.out HasSmoothSectionCalculus _) (G 0) (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).transitionRotation_cocycle a b c x hx,
      isAdmissible := hadm 𝒜', leftRightMulIsDoubleCover := @Fact.out LeftRightMulIsDoubleCover _ }
  refine ⟨𝒜', diagonalBundle h k1 k2, metricPath G hO h k1 k2, ?_, ?_, ?_, ?_, hconv, ?_⟩
  · intro j l x _; rfl
  · intro j l m x hx
    obtain ⟨ε, hε, hk, -⟩ := liftedTransition_mul_eq_sign_mul h hx
    exact ⟨_, (isIneffectiveCentral_diagonalGaugeElement_of_sign k1 k2 hε).2, hk⟩
  · intro j l x hx
    obtain ⟨hx, hxO⟩ := hx
    have hlin := h.transition_isOrientedOrthogonal (σ j) (σ l) x (refines_overlap_subset hR j l hx)
    have hJ := hlin.2.2 (by rw [← refines_chart_symm_apply hR]; exact hxO.2)
    obtain ⟨a1, b1, c1⟩ := norm_lift_eq_one_and_leftRightMulCLM_eq h hx
    rw [← c1] at hJ
    have hl := hL.isOrientedOrthogonalNormalizingIf_quaternionAction _ _ a1 b1
    exact hl.2.2.1.mp (hl.2.1.mp hJ)
  · intro j
    exact (hsm (σ j)).mono (Set.prod_mono subset_rfl (refines_chartTarget_subset hR j))
  · intro s W ψ e O hLoc
    refine ⟨fun b => O (σ b), hLoc.continuousOn, hLoc.frame_isSmoothOn, fun b => ?_, fun b x hx => ?_, fun b x hx => ?_⟩
    · have hφ : (𝒜'.chart b : X → RealFourSpace) = 𝒜.chart (σ b) := (hR b).2.1
      show e.IsLocalIsometry _ ((G s).frame (σ b)) _ _ _
      rw [hφ]
      refine isLocalIsometry_mono (hLoc.isLocalIsometry_chart (σ b))
        (hLoc.continuousOn.isOpen_inter_preimage hLoc.frame_isSmoothOn.isOpen (𝒜'.chart b).open_source)
        (fun x hx => ⟨hx.1, refines_chart_source_subset hR b hx.2⟩)
        (isSmoothOn_mono ((G s).frame_isSmoothOn (σ b)) (h.isAdmissible.isOpen_chartTarget b) (refines_chartTarget_subset hR b))
        (fun x hx => ?_) (fun _ _ => rfl)
      have := (𝒜'.chart b).map_source hx.2
      rw [hφ] at this
      exact this
    · exact hLoc.det_pos (σ b) x ⟨hx.1, refines_chart_source_subset hR b hx.2⟩
    · exact hLoc.normalizesComplexStructure (σ b) x ⟨hx.1, refines_chart_source_subset hR b hx.2.1, hx.2.2⟩

instance instFactCocycleLift [Fact OrthogonalComplexStructureFacts] : Fact ExistsSpinLiftOfRefinement := ⟨existsSpinLiftOfRefinement⟩

end MonopoleEquations
