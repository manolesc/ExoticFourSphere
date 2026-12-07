import MonopoleEquations.BubbleTreeModels.IntegralTestFunctionUniqueness
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTreeParameters
variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {T : BubbleTree B p.numWords k} {𝒟 : DeformationPath B} {ε₀ : ℝ}
  (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜)

theorem continuous_parallelTransport [Fact SegmentTransportProperties] {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) :
    Continuous fun w : RealFourSpace × RealFourSpace => segmentParallelTransport A w.1 w.2 := by
  have := ((Fact.out : SegmentTransportProperties) r s univ A isOpen_univ convex_univ hA.contDiffOn).2.1
  rw [univ_prod_univ] at this
  exact continuousOn_univ.1 this.continuousOn

theorem sum_smul_bubbleComponent_eq_zero [Fact SegmentTransportProperties] [Fact LeftRightMulIsDoubleCover] (hP : P.IsQuaternionicUnitary) (hT : T.IsAdmissible 𝒟 ε₀) {R : ℝ} (y : Fin T.numVertices → RealFourSpace)
    (l : Fin T.numVertices → ℝ) (i : Fin T.numVertices) (hl : 0 < l i) (c : Fin k → ℝ)
    (h : ∀ φ v, IsSmoothTestFunction φ → ∑ j, c j * T.evalSampleFunctional M C (T.toShape (vertexChart C T) R) some
      (referenceParameters C (T.toShape (vertexChart C T) R) y l) j (LinearCoordinate.vertexPairing i φ v) = 0) :
    ∀ u, ∑ j, c j • T.bubbleComponent j i u = 0 := by
  set a := vertexChart C T i
  set Λ := T.localModel M C a (some i) with hΛ
  set ξ : BubbleParameters r s := (y i, l i, 1, 1) with hξ
  have hi := basePoint_mem_source_vertexChart_and_innerCutoff_pos C T i
  obtain ⟨k1, k2⟩ := norm_chartTransition_eq_one hT hi.1
  set hh := (T.spinFrame i).2 * (T.chartTransition a i).2.1
  have hhn : ‖hh‖ = 1 := by rw [norm_mul, (hT.norm_spinFrame_eq_one_and_unitary i).2.1, k2, one_mul]
  have pu := (Fact.out : SegmentTransportProperties) r s univ (T.bubble i).potential isOpen_univ convex_univ (hT.bubble_isInstanton i).contDiff_potential.contDiffOn
  have hS : ∀ u, Λ.radialGauge (y i) 1 u ∈ unitary (GaugeAmbientAlgebra r s) := fun u =>
    mul_mem (pu.1 _ trivial _ trivial).1 (1 : GaugeGroup r s).2
  have hSc : Continuous fun u => Λ.radialGauge (y i) 1 u :=
    ((continuous_parallelTransport (hT.bubble_isInstanton i).contDiff_potential).comp (continuous_const.prodMk continuous_id)).mul continuous_const
  have hka : Continuous (Λ.affineChart ξ) := continuous_const.add (Λ.linearPart ξ).continuous
  have hχ : ∀ j, Continuous (T.bubbleComponent j i) := fun j => ((hT.component_mem j).2 i).1.continuous
  set ψ : RealFourSpace → V := fun u => ∑ j, c j • T.bubbleComponent j i u
  have hψ : Continuous ψ := continuous_finset_sum _ fun j _ => continuous_const.smul (hχ j)
  have hact : Continuous P.groupAction := hP.contDiff_groupAction.continuous
  have hA : Continuous fun z => P.groupAction (star (Λ.radialGauge (y i) 1 (Λ.affineChart ξ z))) :=
    hact.comp (continuous_star.comp (hSc.comp hka))
  set Gv : RealFourSpace → V := fun z => P.groupAction (star (Λ.radialGauge (y i) 1 (Λ.affineChart ξ z))) (P.quaternionMul (star hh) (ψ (Λ.affineChart ξ z)))
  have hGv : Continuous Gv := hA.clm_apply ((P.quaternionMul (star hh)).continuous.comp (hψ.comp hka))
  set F : V → Fin k → RealFourSpace → ℝ := fun v j z => l i ^ 2 * 1 * ⟪v, P.groupAction (star (Λ.radialGauge (y i) 1 (Λ.affineChart ξ z)))
    (P.quaternionMul (star hh) (T.bubbleComponent j i (Λ.affineChart ξ z)))⟫
  have h' : ∀ φ v, IsSmoothTestFunction φ → ∑ j, c j * ∫ z, φ z * F v j z = 0 := fun φ v hφ => h φ v hφ
  have key := eq_of_integral_mul_inner_eq volume isOpen_univ (c := fun _ => l i ^ 2 * 1) (F := Gv) (G := fun _ => 0)
    continuousOn_const hGv.continuousOn continuousOn_const (fun φ v hφ _ => by
      simp only [inner_zero_right, mul_zero, integral_zero]
      rw [← h' φ v hφ]
      have hF : ∀ j, ContinuousOn (F v j) univ := fun j =>
        (continuous_const.mul (continuous_const.inner (hA.clm_apply
          ((P.quaternionMul (star hh)).continuous.comp ((hχ j).comp hka))))).continuousOn
      rw [sum_mul_integral_eq_integral_mul_sum volume Finset.univ c isOpen_univ hφ (subset_univ _) hF]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [Gv, ψ, F, map_sum, map_smul, inner_sum, inner_smul_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)
  intro u
  have hfr : ∀ w, ‖Λ.frame (y i) w‖ = ‖w‖ := norm_frame_localModel_apply M C hT hi.1 (y i)
  have hinv := isInvertible_of_norm_map hfr
  have hz : Λ.affineChart ξ ((l i)⁻¹ • (Λ.frame (y i)).inverse (u - y i)) = u := by
    show y i + (l i • (Λ.frame (y i) ∘L leftRightMulCLM ((1 : GaugeGroup 1 0).1.1 0) 1)) _ = u
    rw [one_val_fst_zero, (Fact.out : LeftRightMulIsDoubleCover).2.1]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply, map_smul, hinv.self_apply_inverse, smul_smul,
      inv_mul_cancel₀ hl.ne', one_smul, add_sub_cancel]
  have h1 := key ((l i)⁻¹ • (Λ.frame (y i)).inverse (u - y i)) (mem_univ _) (by positivity)
  simp only [Gv] at h1
  rw [hz] at h1
  exact eq_zero_of_quaternionAction_star_eq_zero hP hhn (eq_zero_of_groupAction_star_eq_zero hP (hS u) h1)

theorem contDiffOn_coordinatePotential [Fact FieldStrengthPullbackNaturality] {e : Frame} {U : Set RealFourSpace} {A : GaugePotential r s} (he : e.IsSmoothOn U)
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (coordinatePotential e A) U := by
  refine ((Fact.out : FieldStrengthPullbackNaturality) r s Frame.flat e U U id e.coframe A
    ⟨he.isOpen, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩ he contDiffOn_id
    (mapsTo_id _) (fun x hx => ?_) hA).1
  ext1 v
  simp [Frame.flat, Frame.coframe, (he.isInvertible x hx).self_apply_inverse]

end ChartTreeParameters
end MonopoleEquations
