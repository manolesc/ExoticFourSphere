import MonopoleEquations.ThinTubeGluing.TubeNormalFormCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeNormalForm

def IsRadialOnTube (ρ : ℝ) (B : GaugePotential 2 2) : Prop := ∀ x ∈ tube ρ, x 0 • B x 0 + x 2 • B x 2 = 0

theorem isOpen_tube [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : IsOpen (tube ρ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties); exact (h ρ).1
theorem convex_tube [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : Convex ℝ (tube ρ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties); exact (h ρ).2
theorem contDiff_complexCoord [Fact CoverCoordinateDeckProperties] : ContDiff ℝ ∞ planeComplexCoord := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties); exact h
theorem contDiff_ofCoords [Fact CoverCoordinateDeckProperties] : ContDiff ℝ ∞ fun p : ℂ × ℝ × ℝ => ofCoords p.1 p.2.1 p.2.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties); exact h
theorem threeHalvesRadius_nonneg (x : RealFourSpace) : 0 ≤ threeHalvesRadius x := norm_nonneg _
theorem threeHalvesRadius_ofCoords_zero (δ μ : ℝ) : threeHalvesRadius (ofCoords 0 δ μ) = 0 := by
  simp [threeHalvesRadius, complexCoord_ofCoords, threeHalvesPow, Complex.zero_cpow (show (3 / 2 : ℂ) ≠ 0 by norm_num)]
theorem ofCoords_zero_mem_tube {ρ : ℝ} {x : RealFourSpace} (hx : x ∈ tube ρ) (δ μ : ℝ) : ofCoords 0 δ μ ∈ tube ρ := by
  show threeHalvesRadius _ < ρ; rw [threeHalvesRadius_ofCoords_zero]; exact lt_of_le_of_lt (threeHalvesRadius_nonneg x) hx
theorem eq_ofCoords_zero_add_complexEmbedding (x : RealFourSpace) : x = ofCoords 0 (x 1) (x 3) + complexEmbedding (planeComplexCoord x) := by
  have := ofCoords_ofReal_mul 1 (planeComplexCoord x) (x 1) (x 3); simp only [Complex.ofReal_one, one_mul, one_smul, ofCoords_complexCoord] at this
  exact this
theorem ofCoords_zero_add_smul_mem_tube [Fact CoverCoordinateDeckProperties] {ρ : ℝ} {x : RealFourSpace} (hx : x ∈ tube ρ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ofCoords 0 (x 1) (x 3) + t • complexEmbedding (planeComplexCoord x) ∈ tube ρ := by
  have := (convex_tube ρ) (ofCoords_zero_mem_tube hx (x 1) (x 3)) hx (sub_nonneg.2 h1) h0 (by ring)
  have e : (1 - t) • ofCoords 0 (x 1) (x 3) + t • x = ofCoords 0 (x 1) (x 3) + t • complexEmbedding (planeComplexCoord x) := by
    have hx' := eq_ofCoords_zero_add_complexEmbedding x
    calc _ = (1 - t) • ofCoords 0 (x 1) (x 3) + t • (ofCoords 0 (x 1) (x 3) + complexEmbedding (planeComplexCoord x)) := by rw [← hx']
      _ = _ := by module
  rw [← e]; exact this

def discContraction (p : ℝ × RealFourSpace) : RealFourSpace := ofCoords 0 (p.2 1) (p.2 3) + Real.smoothTransition p.1 • complexEmbedding (planeComplexCoord p.2)

theorem contDiff_discContraction [Fact CoverCoordinateDeckProperties] : ContDiff ℝ ∞ discContraction := by
  have h8 : ∀ u, ofCoords u 0 0 = complexEmbedding u := by
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := (Fact.out : CoverCoordinateDeckProperties); exact h
  have hp1 : ContDiff ℝ ∞ fun p : ℝ × RealFourSpace => p.2 1 :=
    (EuclideanSpace.proj (1 : Fin 4) : RealFourSpace →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hp3 : ContDiff ℝ ∞ fun p : ℝ × RealFourSpace => p.2 3 :=
    (EuclideanSpace.proj (3 : Fin 4) : RealFourSpace →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hA : ContDiff ℝ ∞ fun p : ℝ × RealFourSpace => ofCoords 0 (p.2 1) (p.2 3) :=
    (contDiff_ofCoords.comp (f := fun p : ℝ × RealFourSpace => ((0 : ℂ), p.2 1, p.2 3))
      (ContDiff.prodMk contDiff_const (ContDiff.prodMk hp1 hp3)) :)
  have hB : ContDiff ℝ ∞ fun p : ℝ × RealFourSpace => complexEmbedding (planeComplexCoord p.2) := by
    have hz : ContDiff ℝ ∞ fun p : ℝ × RealFourSpace => planeComplexCoord p.2 := contDiff_complexCoord.comp contDiff_snd
    have := (contDiff_ofCoords.comp (f := fun p : ℝ × RealFourSpace => (planeComplexCoord p.2, (0 : ℝ), (0 : ℝ)))
      (hz.prodMk contDiff_const) :)
    convert this using 1
    funext p; simp [h8]
  exact hA.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul hB)

theorem discContraction_mem_tube [Fact CoverCoordinateDeckProperties] {ρ : ℝ} {x : RealFourSpace} (hx : x ∈ tube ρ) (t : ℝ) : discContraction (t, x) ∈ tube ρ :=
  ofCoords_zero_add_smul_mem_tube hx (Real.smoothTransition.nonneg t) (Real.smoothTransition.le_one t)
theorem discContraction_zero (x : RealFourSpace) : discContraction (0, x) = ofCoords 0 (x 1) (x 3) := by simp [discContraction]
theorem discContraction_one (x : RealFourSpace) : discContraction (1, x) = x := by simp [discContraction, ← eq_ofCoords_zero_add_complexEmbedding]

theorem fderiv_apply_eq_of_hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × RealFourSpace → F} {p v : ℝ × RealFourSpace}
    (hf : DifferentiableAt ℝ f p) {w : F} (hw : HasDerivAt (fun s : ℝ => f (p + s • v)) w 0) :
    fderiv ℝ f p v = w := by
  have h1 : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
  exact h2.unique hw

theorem fderiv_discContraction_time [Fact CoverCoordinateDeckProperties] (t : ℝ) (x : RealFourSpace) :
    fderiv ℝ discContraction (t, x) (1, 0) = deriv Real.smoothTransition t • complexEmbedding (planeComplexCoord x) := by
  apply fderiv_apply_eq_of_hasDerivAt_line ((contDiff_discContraction.differentiable (by simp)) _)
  have hφ : HasDerivAt (fun s => Real.smoothTransition (t + s)) (deriv Real.smoothTransition t) 0 := by
    have := (((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)) (t + 0)).hasDerivAt.comp_const_add t 0
    simpa using this
  have := (hφ.smul_const (complexEmbedding (planeComplexCoord x))).const_add (ofCoords 0 (x 1) (x 3))
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp [discContraction]

theorem fderiv_discContraction_single_of_eq_zero_or_two [Fact CoverCoordinateDeckProperties] (t : ℝ) (x : RealFourSpace) (i : Fin 4) (hi : i = 0 ∨ i = 2) :
    fderiv ℝ discContraction (t, x) (0, EuclideanSpace.single i 1) =
      Real.smoothTransition t • EuclideanSpace.single i (1 : ℝ) := by
  apply fderiv_apply_eq_of_hasDerivAt_line ((contDiff_discContraction.differentiable (by simp)) _)
  have := ((hasDerivAt_id (0 : ℝ)).mul_const (Real.smoothTransition t)).smul_const
    (EuclideanSpace.single i (1 : ℝ)) |>.const_add (discContraction (t, x))
  simp only [id, one_mul] at this
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  rcases hi with rfl | rfl <;> ext n <;> fin_cases n <;> simp [discContraction, ofCoords, complexEmbedding, planeComplexCoord] <;> ring

theorem fderiv_discContraction_single_zero [Fact CoverCoordinateDeckProperties] (t : ℝ) (x : RealFourSpace) :
    fderiv ℝ discContraction (t, x) (0, EuclideanSpace.single 0 1) = Real.smoothTransition t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) :=
  fderiv_discContraction_single_of_eq_zero_or_two t x 0 (Or.inl rfl)
theorem fderiv_discContraction_single_two [Fact CoverCoordinateDeckProperties] (t : ℝ) (x : RealFourSpace) :
    fderiv ℝ discContraction (t, x) (0, EuclideanSpace.single 2 1) = Real.smoothTransition t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) :=
  fderiv_discContraction_single_of_eq_zero_or_two t x 2 (Or.inr rfl)

theorem fieldStrength_flat_antisymm (A : GaugePotential 2 2) (y : RealFourSpace) (m n : Fin 4) :
    fieldStrength Frame.flat A y m n = -fieldStrength Frame.flat A y n m := by
  have hc : ∀ i j k, Frame.flat.structureCoeff i j k y = 0 := by
    have hv : ∀ j, Frame.flat.basisVector j = fun _ => EuclideanSpace.single j (1 : ℝ) := fun j => rfl
    intro i j k; simp [Frame.structureCoeff, VectorField.lieBracket, hv]
  simp only [fieldStrength, PiLp.toLp_apply, hc, zero_smul, Finset.sum_const_zero, sub_zero]
  rw [InfinitesimalGaugeAlgebra.bracket_anticomm (A y n)]; abel

theorem fieldStrength_flat_self (A : GaugePotential 2 2) (y : RealFourSpace) (m : Fin 4) : fieldStrength Frame.flat A y m m = 0 := by
  have := fieldStrength_flat_antisymm A y m m
  have h2 : (2 : ℝ) • fieldStrength Frame.flat A y m m = 0 := by rw [two_smul]; nth_rewrite 2 [this]; abel
  exact (smul_eq_zero.1 h2).resolve_left (by norm_num)

theorem sum_sum_complexEmbedding_mul_single_smul (a b : ℝ) (x : RealFourSpace) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra 2 2))) (j : Fin 4) :
    ∑ m, ∑ n, ((a • complexEmbedding (planeComplexCoord x)) m * (b • EuclideanSpace.single j (1 : ℝ)) n) • F m n =
      (a * b) • (x 0 • F 0 j + x 2 • F 2 j) := by
  fin_cases j <;> simp [Fin.sum_univ_four, complexEmbedding, planeComplexCoord, EuclideanSpace.single_apply, smul_smul] <;> module

theorem exists_unitary_gauge_isRadialOnTube [Fact CoverCoordinateDeckProperties] {ρ : ℝ} {A : GaugePotential 2 2} (hA : ContDiffOn ℝ ∞ A (tube ρ)) :
    ∃ G0 : RealFourSpace → GaugeAmbientAlgebra 2 2, IsSmoothUnitaryOn G0 (tube ρ) ∧ IsRadialOnTube ρ (gaugeTransform branchedCoverMetric.orthonormalFrame G0 A) := by
  obtain ⟨g, hg, -, -, hform⟩ := (Fact.out : ExistsGaugeAlongHomotopy) 2 2 (tube ρ) (tube ρ) (tube ρ) discContraction (coordinatePotential A) (fun _ => 1)
    (isOpen_tube ρ) (isOpen_tube ρ) (isOpen_tube ρ) subset_rfl (contDiffOn_coordinatePotential hA)
    ⟨contDiffOn_const, fun _ _ => one_mem _⟩ contDiff_discContraction.contDiffOn
    (fun p hp => discContraction_mem_tube hp.2 p.1) (fun x hx => ⟨by rw [discContraction_zero]; exact ofCoords_zero_mem_tube hx _ _, discContraction_one x⟩)
  have hI : ∀ y ∈ tube ρ, ((1 : ℝ), y) ∈ Ioo (-1 : ℝ) 2 ×ˢ tube ρ := fun y hy => ⟨⟨by norm_num, by norm_num⟩, hy⟩
  refine ⟨fun y => g (1, y), ⟨?_, fun y hy => hg.mem_unitary _ (hI y hy)⟩, ?_⟩
  · exact hg.contDiffOn.comp (contDiffOn_const.prodMk contDiffOn_id) hI
  · intro x hx
    rw [gaugeTransform_orthonormalFrame, gaugeTransform_orthonormalFrame, frameScales_two, hform x hx 0, hform x hx 2]
    have h00 := fderiv_discContraction_single_zero 0 x
    have h02 := fderiv_discContraction_single_two 0 x
    simp only [Real.smoothTransition.zero, zero_smul] at h00 h02
    rw [h00, h02]
    simp only [fderiv_discContraction_time, fderiv_discContraction_single_zero, fderiv_discContraction_single_two]
    have e1 : ∀ t, InfinitesimalGaugeAlgebra.adjointAction (g (t, x)) ((deriv Real.smoothTransition t * Real.smoothTransition t) •
        (x 0 • fieldStrength Frame.flat (coordinatePotential A) (discContraction (t, x)) 0 0 + x 2 • fieldStrength Frame.flat (coordinatePotential A) (discContraction (t, x)) 2 0)) =
        x 2 • InfinitesimalGaugeAlgebra.adjointAction (g (t, x)) ((deriv Real.smoothTransition t * Real.smoothTransition t) •
          fieldStrength Frame.flat (coordinatePotential A) (discContraction (t, x)) 2 0) := fun t => by
      rw [fieldStrength_flat_self, smul_zero, zero_add, smul_comm, map_smul]
    have e2 : ∀ t, InfinitesimalGaugeAlgebra.adjointAction (g (t, x)) ((deriv Real.smoothTransition t * Real.smoothTransition t) •
        (x 0 • fieldStrength Frame.flat (coordinatePotential A) (discContraction (t, x)) 0 2 + x 2 • fieldStrength Frame.flat (coordinatePotential A) (discContraction (t, x)) 2 2)) =
        -(x 0 • InfinitesimalGaugeAlgebra.adjointAction (g (t, x)) ((deriv Real.smoothTransition t * Real.smoothTransition t) •
          fieldStrength Frame.flat (coordinatePotential A) (discContraction (t, x)) 2 0)) := fun t => by
      rw [fieldStrength_flat_self, smul_zero, add_zero, fieldStrength_flat_antisymm _ _ 0 2, smul_neg, smul_neg, map_neg,
        smul_comm, map_smul]
    simp only [sum_sum_complexEmbedding_mul_single_smul, WithLp.ofLp_zero, PiLp.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
    simp only [e1, e2, intervalIntegral.integral_smul, intervalIntegral.integral_neg]
    module

end TubeNormalForm
end MonopoleEquations
