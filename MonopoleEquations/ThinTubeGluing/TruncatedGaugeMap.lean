import MonopoleEquations.ThinTubeGluing.SpinorCorrectionIntegralBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TruncatedGaugeCorrection

def truncatedGaugeMap (R : ℝ) (ξ η : RealFourSpace → GaugeAlgebra) (x : RealFourSpace) : GaugeAmbientAlgebra 2 2 := if threeHalvesRadius x < R + 3 then normalizedOneAdd (η x) * normalizedOneAdd (-ξ x) else 1

theorem normalizedOneAdd_mul_eq_one_of_isUnitaryGauge [Fact NormalizedOneAddIsGaugeChart] [Fact CoverCoordinateDeckProperties] [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {y : Fin 4 → ℝ} {δ₁ K : ℝ} {Ze : RealFourSpace × MatterSpace → GaugeAlgebra}
    (hA : SeedSliceProperties y δ₁ K Ze) (hδ₁ : 0 < δ₁) (hK : 0 < K) {x : RealFourSpace} (hpz : planeComplexCoord x ≠ 0) {Ψ0 : MatterSpace} {b : GaugeAlgebra}
    (h0 : IsUnitaryGaugeOfType y δ₁ x Ψ0) (hw : ‖bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd b) Ψ0 - rotatingSeedOfType y x‖ < farZoneThreshold δ₁ K) (hb : ‖b‖ ≤ 1 / 4) :
    normalizedOneAdd (Ze (x, bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd b) Ψ0 - rotatingSeedOfType y x)) * normalizedOneAdd b = 1 := by
  obtain ⟨-, -, -, hNN, -⟩ := (Fact.out : NormalizedOneAddIsGaugeChart)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hV := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  set w := bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd b) Ψ0 - rotatingSeedOfType y x with hwdef
  have htK := farZoneThreshold_le hδ₁ hK
  have hKt := mul_farZoneThreshold_le (δ₁ := δ₁) hδ₁ hK
  have hw1 : ‖w‖ < δ₁ := by have := min_le_left (δ₁ / 2) (1 / 4); linarith
  obtain ⟨hs, hn, ha, -⟩ := hA.sliceCorrection_mem_seedSlice_unique x w hpz hw1
  have hKw : K * ‖w‖ ≤ K * farZoneThreshold δ₁ K := mul_le_mul_of_nonneg_left hw.le hK.le
  have hsw : rotatingSeedOfType y x + w = bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd b) Ψ0 := by rw [hwdef]; abel
  have hU2 : IsUnitaryGaugeOfType y δ₁ x (bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze (x, w)) * normalizedOneAdd b) Ψ0) := by
    rw [hV.groupAction_mul, ContinuousLinearMap.mul_apply, ← hsw]
    refine (hA.isUnitaryGauge_iff δ₁ x _).2 ⟨hs, lt_of_le_of_lt hn ?_⟩
    have := min_le_left (δ₁ / 2) (1 / 4); linarith
  have hunit : normalizedOneAdd (Ze (x, w)) * normalizedOneAdd b ∈ unitary (GaugeAmbientAlgebra 2 2) := mul_mem (hNN _).1 (hNN _).1
  have hGam := hA.mem_ineffectiveKernel_of_isUnitaryGauge x Ψ0 _ hunit h0 hU2
  have h1 : (1 : GaugeAmbientAlgebra 2 2) ∈ ineffectiveKernel := hG.2.1
  refine ((hG.2.2 _ hGam).2.2.2.2.1 1 h1).2 ?_
  have hA1 : ‖normalizedOneAdd (Ze (x, w)) - 1‖ ≤ 1 / 2 := by
    have := (hNN (Ze (x, w))).2; have := min_le_right (δ₁ / 2) (1 / 4); linarith
  have hB1 : ‖normalizedOneAdd b - 1‖ ≤ 1 / 2 := by have := (hNN b).2; linarith
  have e : normalizedOneAdd (Ze (x, w)) * normalizedOneAdd b - 1 = normalizedOneAdd (Ze (x, w)) * (normalizedOneAdd b - 1) + (normalizedOneAdd (Ze (x, w)) - 1) := by noncomm_ring
  rw [e]
  have hn1 : ‖normalizedOneAdd (Ze (x, w))‖ ≤ 3 / 2 := by
    have := norm_sub_norm_le (normalizedOneAdd (Ze (x, w))) 1
    rw [norm_one] at this; linarith
  calc ‖normalizedOneAdd (Ze (x, w)) * (normalizedOneAdd b - 1) + (normalizedOneAdd (Ze (x, w)) - 1)‖
      ≤ ‖normalizedOneAdd (Ze (x, w))‖ * ‖normalizedOneAdd b - 1‖ + ‖normalizedOneAdd (Ze (x, w)) - 1‖ :=
        (norm_add_le _ _).trans (by linarith [norm_mul_le (normalizedOneAdd (Ze (x, w))) (normalizedOneAdd b - 1)])
    _ ≤ 3 / 2 * (1 / 2) + 1 / 2 := by gcongr
    _ < 2 := by norm_num

theorem isEquivariantGaugeTrivialFar_truncatedGaugeMap [Fact NormalizedOneAddIsGaugeChart] [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ R : ℝ} {y : Fin 4 → ℝ} {ξ η : RealFourSpace → GaugeAlgebra}
    (hu : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2)) (hRρ : R + 15 / 4 ≤ ρ) (hξ : ContDiffOn ℝ ∞ ξ (tube ρ))
    (hξe : IsDeckEquivariantGaugeAlgebra L ρ (typeIsotropy y) ξ) (hη : ContDiffOn ℝ ∞ η (tube (R + 15 / 4))) (hηe : IsDeckEquivariantGaugeAlgebra L (R + 15 / 4) (typeIsotropy y) η)
    (hG : ∀ x ∈ tube (R + 15 / 4), R + 2 ≤ threeHalvesRadius x → normalizedOneAdd (η x) * normalizedOneAdd (-ξ x) = 1) :
    IsEquivariantGaugeTrivialFar L ρ (typeIsotropy y) (R + 2) (truncatedGaugeMap R ξ η) ∧ EqOn (truncatedGaugeMap R ξ η) (fun x => normalizedOneAdd (η x) * normalizedOneAdd (-ξ x)) (tube (R + 15 / 4)) := by
  obtain ⟨hNs, -, -, hNN, hNAd⟩ := (Fact.out : NormalizedOneAddIsGaugeChart)
  obtain ⟨-, -, -, hsc, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hEq : EqOn (truncatedGaugeMap R ξ η) (fun x => normalizedOneAdd (η x) * normalizedOneAdd (-ξ x)) (tube (R + 15 / 4)) := by
    intro x hx
    by_cases h3 : threeHalvesRadius x < R + 3
    · simp only [truncatedGaugeMap, if_pos h3]
    · simp only [truncatedGaugeMap, if_neg h3]
      exact (hG x hx (by linarith)).symm
  have hGs : ContDiffOn ℝ ∞ (fun x => normalizedOneAdd (η x) * normalizedOneAdd (-ξ x)) (tube (R + 15 / 4)) :=
    (hNs.comp_contDiffOn hη).mul (hNs.comp_contDiffOn (hξ.neg.mono (tube_mono hRρ)))
  have hunit : ∀ x, truncatedGaugeMap R ξ η x ∈ unitary (GaugeAmbientAlgebra 2 2) := fun x => by
    unfold truncatedGaugeMap; split_ifs
    · exact mul_mem (hNN _).1 (hNN _).1
    · exact one_mem _
  have hsm : ContDiffOn ℝ ∞ (truncatedGaugeMap R ξ η) (tube ρ) := by
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    by_cases hx4 : threeHalvesRadius x < R + 15 / 4
    · exact ⟨tube (R + 15 / 4), isOpen_tube _, hx4,
        ((hGs.congr hEq).mono inter_subset_right)⟩
    · refine ⟨{x | R + 3 < threeHalvesRadius x}, isOpen_lt continuous_const hsc, by show R + 3 < threeHalvesRadius x; linarith, ?_⟩
      refine (contDiffOn_const (c := (1 : GaugeAmbientAlgebra 2 2))).congr fun x' hx' => ?_
      have : ¬ threeHalvesRadius x' < R + 3 := by have := hx'.2; simp only [mem_setOf_eq] at this; linarith
      simp only [truncatedGaugeMap, if_neg this]
  have hdk := (deckLattice_area_pos_mesh_pos_deckTransform L).2.2.2.2
  refine ⟨⟨⟨hsm, fun x _ => hunit x⟩, fun x hx => ?_, fun x hx hR => ?_⟩, hEq⟩
  · have hz : threeHalvesRadius (L.screwMotion x) = threeHalvesRadius x := (hdk 1 0 x).1
    have hm : threeHalvesRadius (L.translation x) = threeHalvesRadius x := (hdk 0 1 x).1
    by_cases h3 : threeHalvesRadius x < R + 3
    · have hx' : x ∈ tube (R + 15 / 4) := by show threeHalvesRadius x < _; linarith
      have h3z : threeHalvesRadius (L.screwMotion x) < R + 3 := by rw [hz]; exact h3
      have h3m : threeHalvesRadius (L.translation x) < R + 3 := by rw [hm]; exact h3
      simp only [truncatedGaugeMap, if_pos h3, if_pos h3z, if_pos h3m]
      obtain ⟨hηz, hηm⟩ := hηe x hx'
      obtain ⟨hξz, hξm⟩ := hξe x hx
      refine ⟨?_, by rw [← hηm, ← hξm]⟩
      rw [hηz, hξz, ← map_neg, hNAd _ hu, hNAd _ hu]
      have hsu : star (typeIsotropy y) * typeIsotropy y = 1 := Unitary.star_mul_self_of_mem hu
      calc typeIsotropy y * normalizedOneAdd (η (L.screwMotion x)) * star (typeIsotropy y) * (typeIsotropy y * normalizedOneAdd (-ξ (L.screwMotion x)) * star (typeIsotropy y)) * typeIsotropy y
          = typeIsotropy y * normalizedOneAdd (η (L.screwMotion x)) * (star (typeIsotropy y) * typeIsotropy y) * normalizedOneAdd (-ξ (L.screwMotion x)) * (star (typeIsotropy y) * typeIsotropy y) := by
            simp only [mul_assoc]
        _ = typeIsotropy y * (normalizedOneAdd (η (L.screwMotion x)) * normalizedOneAdd (-ξ (L.screwMotion x))) := by rw [hsu]; simp only [mul_one, mul_assoc]
    · have h3z : ¬ threeHalvesRadius (L.screwMotion x) < R + 3 := by rw [hz]; exact h3
      have h3m : ¬ threeHalvesRadius (L.translation x) < R + 3 := by rw [hm]; exact h3
      simp only [truncatedGaugeMap, if_neg h3, if_neg h3z, if_neg h3m, one_mul, mul_one, and_self]
  · by_cases h3 : threeHalvesRadius x < R + 3
    · rw [hEq (show threeHalvesRadius x < R + 15 / 4 by linarith)]; exact hG x (show threeHalvesRadius x < R + 15 / 4 by linarith) hR
    · simp only [truncatedGaugeMap, if_neg h3]

theorem mixedIntegralJetNormSq_congr_of_eqOn {K V : Set RealFourSpace} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) {f f' : RealFourSpace → FieldSpace}
    (h : EqOn f f' V) (k : ℕ) : mixedIntegralJetNormSq K k f = mixedIntegralJetNormSq K k f' := by
  unfold mixedIntegralJetNormSq
  rw [NonlinearCompositionEstimate.integralJetNormSq_congr_of_eqOn hK hV hKV (f := potentialPart f) (g := potentialPart f') (fun x hx => by simp only [potentialPart, h hx]) k,
    NonlinearCompositionEstimate.integralJetNormSq_congr_of_eqOn hK hV hKV (f := spinorPart f) (g := spinorPart f') (fun x hx => by simp only [spinorPart, h hx]) (k + 1)]

theorem eqOn_fieldGaugeTransform_of_eqOn {V : Set RealFourSpace} (hV : IsOpen V) {e : Frame} {g G : RealFourSpace → GaugeAmbientAlgebra 2 2} (h : EqOn g G V)
    (c : RealFourSpace → FieldSpace) : EqOn (fieldGaugeTransform e g c) (fieldGaugeTransform e G c) V := by
  intro x hx
  have he : g =ᶠ[𝓝 x] G := Filter.eventuallyEq_of_mem (hV.mem_nhds hx) h
  simp only [fieldGaugeTransform, gaugeTransform, Frame.directionalDeriv, he.fderiv_eq, h hx]

theorem isSmoothOn_mono {e : Frame} {U V : Set RealFourSpace} (h : e.IsSmoothOn U) (hV : IsOpen V) (hVU : V ⊆ U) :
    e.IsSmoothOn V := ⟨hV, h.contDiffOn.mono hVU, fun x hx => h.isInvertible x (hVU hx)⟩

theorem mixedIntegralJetNormSq_fieldGaugeTransform_eq_comp [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] [Fact LocalJetEstimates] [Fact NormalizedOneAddIsGaugeChart] {ρ R : ℝ} {e : Frame}
    {N : RealFourSpace → MatterSpace → EquationSpace} {c v : RealFourSpace → FieldSpace} {ξ η : RealFourSpace → GaugeAlgebra} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (he : e.IsSmoothOn (tube ρ))
    (hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (tube ρ ×ˢ univ))
    (hNe : ∀ x ∈ tube ρ, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, N x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (N x v))
    (hcv : ContDiffOn ℝ ∞ (c + v) (tube ρ)) (hRρ : R + 15 / 4 ≤ ρ) (hξ : ContDiffOn ℝ ∞ ξ (tube ρ))
    (hη : ContDiffOn ℝ ∞ η (tube (R + 15 / 4)))
    (hg : EqOn g (fun x => normalizedOneAdd (η x) * normalizedOneAdd (-ξ x)) (tube (R + 15 / 4))) :
    mixedIntegralJetNormSq (box 1 (R + 3)) 8 (fieldGaugeTransform e g (c + v) - c) =
      mixedIntegralJetNormSq (box 1 (R + 3)) 8 (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + (fieldGaugeTransform e (normalizedOneAdd ∘ (-ξ)) (c + v) - c)) - c) := by
  obtain ⟨hNs, -, -, hNN, -⟩ := (Fact.out : NormalizedOneAddIsGaugeChart)
  have hV := isOpen_tube (R + 15 / 4)
  have hVρ : tube (R + 15 / 4) ⊆ tube ρ := tube_mono hRρ
  have hO := (Fact.out : DeformationOperatorCalculus).2 e (tube (R + 15 / 4)) N (c + v) (isSmoothOn_mono he hV hVρ)
    (hN.mono (prod_mono hVρ subset_rfl)) (hcv.mono hVρ) (fun x hx => hNe x (hVρ hx))
  have hg1 : IsSmoothUnitaryOn (normalizedOneAdd ∘ (-ξ)) (tube (R + 15 / 4)) :=
    ⟨hNs.comp_contDiffOn (hξ.neg.mono hVρ), fun x _ => (hNN _).1⟩
  have hg2 : IsSmoothUnitaryOn (normalizedOneAdd ∘ η) (tube (R + 15 / 4)) := ⟨hNs.comp_contDiffOn hη, fun x _ => (hNN _).1⟩
  have hcomp := (hO.2.2.2.2.2 _ hg1).2.2.2.1 _ hg2
  have e1 : c + (fieldGaugeTransform e (normalizedOneAdd ∘ (-ξ)) (c + v) - c) = fieldGaugeTransform e (normalizedOneAdd ∘ (-ξ)) (c + v) := add_sub_cancel c _
  rw [e1]
  refine mixedIntegralJetNormSq_congr_of_eqOn (isCompact_box 1 (R + 3)) hV (box_subset_tube (by linarith)) (fun x hx => ?_) 8
  simp only [Pi.sub_apply]
  rw [hcomp hx, eqOn_fieldGaugeTransform_of_eqOn hV hg (c + v) hx]
  rfl

end TruncatedGaugeCorrection
end MonopoleEquations
