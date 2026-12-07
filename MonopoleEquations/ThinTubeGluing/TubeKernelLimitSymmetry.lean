import MonopoleEquations.ThinTubeGluing.TubeDeckTransform
open scoped Topology RealInnerProductSpace ContDiff
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicTubeKernelCompactness

theorem limit_invariant_and_isThreefoldEquivariant (hC : CoverCoordinateDeckProperties) (hA : FrameChangeActionProperties) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2))
    (h3 : ∀ v, fieldSymmetryAction (rotationLift thirdTurnAngle h ^ 3) v = v) (L : ℕ → DeckLattice) (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop atTop)
    (hm : Tendsto (fun n => (L n).mesh) atTop (𝓝 0)) (w : ℕ → RealFourSpace → FieldSpace)
    (hws : ∀ n, ContinuousOn (w n) (tube (ρ n))) (hwe : ∀ n, IsDeckEquivariantField (L n) (ρ n) h (w n))
    (g : RealFourSpace → FieldSpace) (hg : Continuous g)
    (hconv : ∀ K, IsCompact K → Tendsto (fun n => integralJetNormSq K 0 (w n - g)) atTop (𝓝 0)) :
    (∀ x, g x = g (ofCoords (planeComplexCoord x) 0 0)) ∧ IsThreefoldEquivariant h (fun u => g (ofCoords u 0 0)) := by
  have hsc : Continuous threeHalvesRadius := hC.2.2.2.1
  have hpz : Continuous planeComplexCoord := (hC.2.2.2.2.2.2.2.2.1).continuous
  have hpt := continuous_ofCoords hC
  have hω : cubeRootOfUnity ^ 3 = 1 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hptc : ∀ u δ μ, planeComplexCoord (ofCoords u δ μ) = u ∧ ofCoords u δ μ 1 = δ ∧ ofCoords u δ μ 3 = μ := hC.2.2.2.2.2.2.1
  have hev : ∀ K, IsCompact K → ∀ᶠ n in atTop, K ⊆ tube (ρ n) := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hsc.continuousOn
    filter_upwards [hρ.eventually_gt_atTop R] with n hn x hx
    exact lt_of_le_of_lt ((Real.le_norm_self _).trans (hR x hx)) hn
  have hsh : ∀ n, |(L n).screwShift| ≤ (L n).mesh := fun n => le_max_left _ _
  have hpe : ∀ n, |(L n).translationPeriod| ≤ (L n).mesh := fun n => by
    rw [abs_of_pos (L n).translationPeriod_pos]; exact le_max_right _ _
  have htr : ∀ x (p1 p2 : ℝ), g x = g (ofCoords (planeComplexCoord x) (x 1 + p1) (x 3 + p2)) := by
    intro x₀ p1 p2
    set k : ℕ → ℤ := fun n => ⌊p1 / (3 * (L n).screwShift)⌋ with hk
    set b : ℕ → ℤ := fun n => ⌊p2 / (L n).translationPeriod⌋ with hb
    have e : ∀ n x, (L n).deckTransform (3 * k n) (b n) x =
        ofCoords (planeComplexCoord x) (x 1 + (k n : ℝ) * (3 * (L n).screwShift)) (x 3 + (b n : ℝ) * (L n).translationPeriod) := by
      intro n x
      rw [deckTransform_eq_ofCoords, zpow_mul, zpow_ofNat, hω, one_zpow, one_mul]
      congr 2
      push_cast; ring
    have hτc : Continuous fun x : RealFourSpace => ofCoords (planeComplexCoord x) (x 1 + p1) (x 3 + p2) :=
      hpt.comp (hpz.prodMk ((by fun_prop : Continuous fun x : RealFourSpace => x 1 + p1).prodMk
        (by fun_prop : Continuous fun x : RealFourSpace => x 3 + p2)))
    have key := apply_eq_map_comp_of_tendsto g hg w hconv (fun n => (L n).deckTransform (3 * k n) (b n))
      (fun n => ((deckTransform_properties hC (L n)).2.2.2.2.2.1 _ _).2.2) (fun n => ((deckTransform_properties hC (L n)).2.2.2.2.2.1 _ _).2.1)
      (fun x => ofCoords (planeComplexCoord x) (x 1 + p1) (x 3 + p2)) hτc ?_ (ContinuousLinearMap.id ℝ FieldSpace) (fun v => rfl) ?_
    · exact key x₀
    · intro x
      have h1 : Tendsto (fun n => x 1 + (k n : ℝ) * (3 * (L n).screwShift)) atTop (𝓝 (x 1 + p1)) :=
        tendsto_const_nhds.add (tendsto_of_abs_sub_le_mul 3 hm fun n => by
          have := abs_floor_div_mul_sub_le (3 * (L n).screwShift) p1 (mul_ne_zero three_ne_zero (L n).screwShift_ne_zero)
          rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)] at this
          exact this.trans (by linarith [hsh n]))
      have h2 : Tendsto (fun n => x 3 + (b n : ℝ) * (L n).translationPeriod) atTop (𝓝 (x 3 + p2)) :=
        tendsto_const_nhds.add (tendsto_of_abs_sub_le_mul 1 hm fun n => by
          have := abs_floor_div_mul_sub_le ((L n).translationPeriod) p2 (L n).translationPeriod_pos.ne'
          exact this.trans (by linarith [hpe n]))
      have := (hpt.tendsto (planeComplexCoord x, x 1 + p1, x 3 + p2)).comp
        (tendsto_const_nhds.prodMk_nhds (h1.prodMk_nhds h2))
      refine this.congr fun n => ?_
      simp only [Function.comp_apply]
      rw [e n x]
    · intro K hK
      filter_upwards [hev K hK] with n hn
      exact ⟨(hws n).mono hn, fun x hx => (apply_deckTransform_three_mul_eq hC hA hh h3 (hwe n) (k n) (b n) x (hn hx)).symm⟩
  have hlift : ∀ x, g x = g (ofCoords (planeComplexCoord x) 0 0) := by
    intro x
    have := htr x (-x 1) (-x 3)
    simpa using this
  refine ⟨hlift, fun u => ?_⟩
  set R := rotationLift thirdTurnAngle h with hRdef
  have hR : R ∈ unitary (SpinGaugeMonoid 2 2) := hA.2.2.2.2.1 thirdTurnAngle h hh
  have hAR : ∀ v, ‖fieldSymmetryAction R v‖ = ‖v‖ := (hA.1 R R hR hR).2.2.2.1
  have hτc : Continuous fun x : RealFourSpace => ofCoords (cubeRootOfUnity * planeComplexCoord x) (x 1) (x 3) :=
    hpt.comp ((continuous_const.mul hpz).prodMk ((by fun_prop : Continuous fun x : RealFourSpace => x 1).prodMk
      (by fun_prop : Continuous fun x : RealFourSpace => x 3)))
  have key := apply_eq_map_comp_of_tendsto g hg w hconv (fun n => (L n).screwMotion)
    (fun n => ((deckTransform_properties hC (L n)).2.2.2.2.2.1 1 0).2.2) (fun n => ((deckTransform_properties hC (L n)).2.2.2.2.2.1 1 0).2.1)
    (fun x => ofCoords (cubeRootOfUnity * planeComplexCoord x) (x 1) (x 3)) hτc ?_ (fieldSymmetryAction R) hAR ?_
  · have := key (ofCoords u 0 0)
    simp only [(hptc u 0 0).1, (hptc u 0 0).2.1, (hptc u 0 0).2.2] at this
    exact this
  · intro x
    have h1 : Tendsto (fun n => x 1 + (L n).screwShift) atTop (𝓝 (x 1 + 0)) :=
      tendsto_const_nhds.add (tendsto_of_abs_sub_le_mul 1 hm fun n => by simpa using hsh n)
    rw [add_zero] at h1
    have := (hpt.tendsto (cubeRootOfUnity * planeComplexCoord x, x 1, x 3)).comp
      (tendsto_const_nhds.prodMk_nhds (h1.prodMk_nhds tendsto_const_nhds))
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, DeckLattice.screwMotion, deckTransform_eq_ofCoords]
    simp
  · intro K hK
    filter_upwards [hev K hK] with n hn
    exact ⟨(hws n).mono hn, fun x hx => ((hwe n) x (hn hx)).1⟩

end PeriodicTubeKernelCompactness
end MonopoleEquations
