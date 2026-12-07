import MonopoleEquations.ThinTubeGluing.FrameContraction
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NormalFormSliceJets
open RadialGaugeUniformBounds PlanarFieldEquations DeckPeriodicTubeSolutions

theorem tube_mono {J ρ : ℝ} (h : J ≤ ρ) : tube J ⊆ tube ρ := fun _ hx => lt_of_lt_of_le hx h

theorem basePointShift_complexEmbedding_mem_tube [Fact CoverCoordinateDeckProperties] {J : ℝ} {u₀ : ℂ} (hJ : threeHalvesRadius (complexEmbedding u₀) < J) (x : RealFourSpace) :
    basePointShift (complexEmbedding u₀) x ∈ tube J := by
  rw [mem_tube_iff, threeHalvesRadius_eq_norm_complexCoord_rpow, complexCoord_basePointShift_complexEmbedding]; rw [threeHalvesRadius_eq_norm_complexCoord_rpow, complexCoord_complexEmbedding] at hJ; exact hJ

theorem toZetaFrame_basePointShift (u₀ : ℂ) (x : RealFourSpace) (v : MatterSpace) :
    toZetaFrame (basePointShift (complexEmbedding u₀) x) v = bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange u₀)) v := by
  show bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange (PlanarFieldEquations.planeComplexCoord (basePointShift (complexEmbedding u₀) x)))) v = _
  rw [complexCoord_basePointShift_complexEmbedding]

theorem uniformContDiffBound_potentialPart_of_fieldStrength [Fact CoverCoordinateDeckProperties] [Fact FreeActionNearOrbit] {ι : Type} {l : Filter ι} {J : ℝ} {u₀ : ℂ}
    (hJ : threeHalvesRadius (complexEmbedding u₀) < J) {δN : ℝ} (hδN : 0 < δN)
    (hlow : ∀ ξ : GaugeAlgebra, δN * ‖ξ‖ ≤ ‖bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne‖) {ρ : ι → ℝ} {c : ι → RealFourSpace → FieldSpace}
    (hev : ∀ᶠ n in l, J ≤ ρ n ∧ ContDiffOn ℝ ∞ (c n) (tube (ρ n)) ∧ IsRadialSliceGauge (ρ n) (sliceRadius δN) u₀ (c n))
    (m : ℕ) (hF : ∀ i j, UniformContDiffBound l (fun _ => tube J) m fun n y => fieldStrength branchedCoverMetric.orthonormalFrame (potentialPart (c n)) y i j)
    (hΦ : UniformContDiffBound l (fun _ => tube J) m fun n => spinorPart (c n))
    (hcv : ∀ b, UniformContDiffBound l (fun _ => tube J) m fun n =>
      covariantDerivAlong branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart (c n))) b (spinorPart (c n))) :
    UniformContDiffBound l (fun _ => tube J) m fun n => potentialPart (c n) := by
  have hU : IsOpen (tube J) := isOpen_tube J
  have hopen : ∀ᶠ _ in l, IsOpen (tube J) := Eventually.of_forall fun _ => hU
  have hs := branchedCoverMetric_orthonormalFrame_isSmoothOn
  have hsU : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube J) :=
    ⟨hU, hs.contDiffOn.mono (subset_univ _), fun x _ => hs.isInvertible x (mem_univ _)⟩
  have hFr := uniformlyBoundedFrames_orthonormalFrame_tube l J
  have hcc := (Fact.out : CovariantCoordinateBounds) ι (InfinitesimalGaugeAlgebra 2 2) l (fun _ => tube J) (fun _ => branchedCoverMetric.orthonormalFrame) hFr
  have hco : UniformContDiffBound l (fun _ => tube J) m fun _ => branchedCoverMetric.orthonormalFrame.coframe := (hcc.1 m).2.1
  have he : UniformContDiffBound l (fun _ => tube J) m fun _ => branchedCoverMetric.orthonormalFrame := (hcc.1 m).1
  have hA : ∀ᶠ n in l, ContDiffOn ℝ ∞ (potentialPart (c n)) (tube J) := by
    filter_upwards [hev] with n hn
    exact ((orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hn.2.1).mono (tube_mono hn.1)
  have ha : ∀ᶠ n in l, ContDiffOn ℝ ∞ (coordinatePotential branchedCoverMetric.orthonormalFrame (potentialPart (c n))) (tube J) :=
    hA.mono fun n h => contDiffOn_coordinatePotential hsU h
  have hFf : ∀ m' i, UniformContDiffBound l (fun _ => tube J) m fun n x =>
      fieldStrength Frame.flat (coordinatePotential branchedCoverMetric.orthonormalFrame (potentialPart (c n))) x m' i := by
    intro m' i
    refine uniformContDiffBound_congr (f := fun n x => ∑ p, ∑ q, (matrixEntry (branchedCoverMetric.orthonormalFrame.coframe x) p m' * matrixEntry (branchedCoverMetric.orthonormalFrame.coframe x) q i) •
      fieldStrength branchedCoverMetric.orthonormalFrame (potentialPart (c n)) x p q) ?_ ?_
    · refine uniformContDiffBound_finset_sum _ hopen fun p _ => uniformContDiffBound_finset_sum _ hopen fun q _ => uniformContDiffBound_smul ?_ (hF p q)
      exact uniformContDiffBound_bilinear (ContinuousLinearMap.mul ℝ ℝ) (uniformContDiffBound_matrixEntry hco p m') (uniformContDiffBound_matrixEntry hco q i)
    · filter_upwards [hA] with n hn x hx
      exact fieldStrength_coordinatePotential hsU hn hx m' i
  have hrad : ∀ᶠ n in l, ∀ x ∈ tube J, ∑ p, (uPlaneProjection x) p • coordinatePotential branchedCoverMetric.orthonormalFrame (potentialPart (c n)) x p = 0 := by
    filter_upwards [hev] with n hn x hx
    exact sum_uPlaneProjection_smul_coordinatePotential_eq_zero hn.2.2 (tube_mono hn.1 hx)
  obtain ⟨R, hR⟩ := exists_norm_uPlaneProjection_le_of_mem_tube J
  have hRU : ∀ᶠ _ in l, IsOpen (tube J) ∧ ∀ x ∈ tube J, ‖uPlaneProjection x‖ ≤ R :=
    Eventually.of_forall fun _ => ⟨hU, hR⟩
  have hcomp : ∀ b, ∀ᶠ n in l, ContDiffOn ℝ ∞ (fun y => coordinatePotential branchedCoverMetric.orthonormalFrame (potentialPart (c n)) y b) (tube J) :=
    fun b => ha.mono fun n h => (piLpProj (InfinitesimalGaugeAlgebra 2 2) b).contDiff.comp_contDiffOn h
  have hmap : ∀ x ∈ tube J, basePointShift (complexEmbedding u₀) x ∈ tube J := fun x _ => basePointShift_complexEmbedding_mem_tube hJ x
  have hcoord : ∀ b, UniformContDiffBound l (fun _ => tube J) m fun n y => coordinatePotential branchedCoverMetric.orthonormalFrame (potentialPart (c n)) y b := by
    intro b
    by_cases hb : b = 0 ∨ b = 2
    · refine uniformContDiffBound_of_radialDeriv_add_smul_eq (l := l) m (InfinitesimalGaugeAlgebra 2 2) (fun _ => tube J) (fun n y => coordinatePotential branchedCoverMetric.orthonormalFrame (potentialPart (c n)) y b)
        (fun n y => ∑ p, (uPlaneProjection y) p • fieldStrength Frame.flat (coordinatePotential branchedCoverMetric.orthonormalFrame (potentialPart (c n))) y p b) 1 le_rfl ?_ ?_
      · filter_upwards [ha, hrad, hcomp b] with n hn hr hc
        refine ⟨hU, isPartiallyStarShaped_tube J, hc, fun x hx => ?_⟩
        have := fderiv_radial_add_eq_sum_fieldStrength_flat hU hn hr hx b
        rwa [if_pos hb, ← one_smul ℝ (coordinatePotential branchedCoverMetric.orthonormalFrame (potentialPart (c n)) x b)] at this
      · refine uniformContDiffBound_finset_sum _ hopen fun p _ => uniformContDiffBound_smul ?_ (hFf p b)
        exact uniformContDiffBound_continuousLinearMap_comp (EuclideanSpace.proj p : RealFourSpace →L[ℝ] ℝ) (uniformContDiffBound_uPlaneProjection hRU m)
    · have hb' : b = 1 ∨ b = 3 := by fin_cases b <;> simp_all
      set K := bifundamentalDoubletFirstRep.positiveAction (star (spinFrameChange u₀))
      have hsol : UniformContDiffBound l (fun _ => tube J) m fun n x => potentialPart (c n) (basePointShift (complexEmbedding u₀) x) b := by
        refine uniformContDiffBound_of_sliceOperator_eq (ψ := fun n x => K (spinorPart (c n) (basePointShift (complexEmbedding u₀) x)))
          (β := fun n x => ContinuousLinearMap.adjoint infinitesimalOrbitMap
            (K (covariantDerivAlong branchedCoverMetric.orthonormalFrame (bifundamentalDoubletFirstRep.gaugeConnection (potentialPart (c n))) b (spinorPart (c n)) (basePointShift (complexEmbedding u₀) x))))
          hδN hlow (uniformContDiffBound_continuousLinearMap_comp K (uniformContDiffBound_comp_basePointShift hU hmap hΦ))
          (uniformContDiffBound_continuousLinearMap_comp ((ContinuousLinearMap.adjoint infinitesimalOrbitMap).comp K) (uniformContDiffBound_comp_basePointShift hU hmap (hcv b))) ?_
        filter_upwards [hev] with n hn x _
        refine ⟨?_, sliceOperator_potentialPart_eq_adjoint_covariantDeriv hn.2.1 hn.2.2 (tube_mono hn.1 (basePointShift_complexEmbedding_mem_tube hJ x)) hb'⟩
        have := (hn.2.2.mem_normalSlice_and_norm_le (x 1) (x 3)).2
        rw [← basePointShift_complexEmbedding, toZetaFrame_basePointShift] at this
        exact this
      refine uniformContDiffBound_of_radialDeriv_eq (l := l) m (InfinitesimalGaugeAlgebra 2 2) (fun _ => tube J) (fun n y => coordinatePotential branchedCoverMetric.orthonormalFrame (potentialPart (c n)) y b)
        (fun n y => ∑ p, (EuclideanSpace.proj p : RealFourSpace →L[ℝ] ℝ).smulRight
          (fieldStrength Frame.flat (coordinatePotential branchedCoverMetric.orthonormalFrame (potentialPart (c n))) y p b))
        (complexEmbedding u₀) R (uPlaneProjection_complexEmbedding u₀) ?_ ?_ ?_
      · filter_upwards [ha, hrad, hcomp b] with n hn hr hc
        refine ⟨hU, isPartiallyStarShaped_tube J, fun x hx => ⟨basePointShift_complexEmbedding_mem_tube hJ x, hR x hx⟩, hc, fun x hx => ?_⟩
        have := fderiv_radial_add_eq_sum_fieldStrength_flat hU hn hr hx b
        rw [if_neg hb, add_zero] at this
        rw [this]; simp
      · refine uniformContDiffBound_finset_sum _ hopen fun p _ => ?_
        exact uniformContDiffBound_continuousLinearMap_comp (ContinuousLinearMap.smulRightL ℝ RealFourSpace (InfinitesimalGaugeAlgebra 2 2)
          (EuclideanSpace.proj p : RealFourSpace →L[ℝ] ℝ)) (hFf p b)
      · refine uniformContDiffBound_congr (uniformContDiffBound_continuousLinearMap_comp ((branchedCoverMetric.frameScales u₀ b)⁻¹ • ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra 2 2)) hsol) ?_
        exact Eventually.of_forall fun n x _ => by
          simp only [coordinatePotential_orthonormalFrame, complexCoord_basePointShift_complexEmbedding, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
  refine uniformContDiffBound_congr (f := fun n x => (WithLp.toLp 2 fun i =>
    ∑ p, matrixEntry (branchedCoverMetric.orthonormalFrame x) p i • coordinatePotential branchedCoverMetric.orthonormalFrame (potentialPart (c n)) x p : CotangentTensor (InfinitesimalGaugeAlgebra 2 2))) ?_ ?_
  · refine (uniformContDiffBound_piLp_iff hopen).mp fun i => ?_
    refine uniformContDiffBound_congr (f := fun n x => ∑ p, matrixEntry (branchedCoverMetric.orthonormalFrame x) p i • coordinatePotential branchedCoverMetric.orthonormalFrame (potentialPart (c n)) x p) ?_
      (Eventually.of_forall fun _ _ _ => rfl)
    exact uniformContDiffBound_finset_sum _ hopen fun p _ => uniformContDiffBound_smul (uniformContDiffBound_matrixEntry he p i) (hcoord p)
  · filter_upwards [hA] with n hn x hx
    exact eq_sum_matrixEntry_smul_coordinatePotential hsU hx

end NormalFormSliceJets
end MonopoleEquations
