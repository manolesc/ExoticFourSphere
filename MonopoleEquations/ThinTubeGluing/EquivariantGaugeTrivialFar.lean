import MonopoleEquations.ThinTubeGluing.EquivariantGaugeJetNorm
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace EquivariantGaugeLimit

theorem mem_closure_setOf_mem_tube_lt_threeHalvesRadius [Fact CoverCoordinateDeckProperties] (ρ R' : ℝ) (x : RealFourSpace) (hx : x ∈ tube ρ) (hR : 0 < R')
    (hxR : R' ≤ threeHalvesRadius x) : x ∈ closure {y | y ∈ tube ρ ∧ R' < threeHalvesRadius y} := by
  obtain ⟨-, -, -, -, -, h6, h7, -, -, hptC, hTT, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  set γ : ℝ → RealFourSpace := fun t => ofCoords ((1 + (t : ℂ)) * planeComplexCoord x) (x 1) (x 3) with hγ
  have hγc : Continuous γ := by
    have : Continuous fun t : ℝ => (((1 + (t : ℂ)) * planeComplexCoord x), x 1, x 3) := by fun_prop
    exact hptC.continuous.comp this
  have hγ0 : γ 0 = x := by simp [hγ, (h6 x).2.2]
  have hpz : planeComplexCoord x ≠ 0 := by
    intro h0
    have := (h6 x).1
    rw [h0, norm_zero, Real.zero_rpow (by norm_num)] at this
    linarith
  have hsRγ : ∀ t : ℝ, 0 < t → threeHalvesRadius x < threeHalvesRadius (γ t) := by
    intro t ht
    rw [(h6 (γ t)).1, (h6 x).1, hγ]
    simp only [(h7 _ _ _).1]
    have : ‖(1 + (t : ℂ)) * planeComplexCoord x‖ = (1 + t) * ‖planeComplexCoord x‖ := by
      rw [norm_mul]
      congr 1
      have : (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [this]
    apply Real.rpow_lt_rpow (norm_nonneg _) _ (by norm_num)
    have := norm_pos_iff.mpr hpz
    nlinarith
  have hT : Tendsto γ (𝓝[>] 0) (𝓝 x) := hγ0 ▸ (hγc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hT ?_
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ tube ρ := by
    have : tube ρ ∈ 𝓝 (γ 0) := by rw [hγ0]; exact (hTT ρ).1.mem_nhds hx
    exact hγc.continuousAt.preimage_mem_nhds this
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t h ht
  exact ⟨h, lt_of_le_of_lt hxR (hsRγ t ht)⟩

theorem isExactZeroNearModel_mono {y : Fin 4 → ℝ} {δ R θ θ' : ℝ} {z : ℂ → FieldSpace} {N₀ : RealFourSpace → MatterSpace → EquationSpace} {L : DeckLattice} {ρ : ℝ}
    {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace} {c : RealFourSpace → FieldSpace} (h : IsExactZeroNearModel y δ R θ z N₀ L ρ e N c) (hθ : θ ≤ θ') :
    IsExactZeroNearModel y δ R θ' z N₀ L ρ e N c :=
  { h with
    isCloseToModel := ⟨h.isCloseToModel.mesh_le.trans hθ, fun x hx j hj => (h.isCloseToModel.norm_iteratedFDeriv_frame_sub_le x hx j hj).trans hθ,
      fun x hx v j hj => (h.isCloseToModel.norm_iteratedFDeriv_rhs_sub_le x hx v j hj).trans hθ⟩
    jetNormLeOn_sub_pullback := fun x hx j hj => (h.jetNormLeOn_sub_pullback x hx j hj).trans hθ }

theorem isEquivariantGaugeTrivialFar_one (L : DeckLattice) (ρ : ℝ) (h : GaugeAmbientAlgebra 2 2) (R : ℝ) : IsEquivariantGaugeTrivialFar L ρ h R (fun _ => 1) :=
  ⟨⟨contDiffOn_const, fun _ _ => one_mem _⟩, fun _ _ => by simp, fun _ _ _ => rfl⟩

theorem isEquivariantGaugeTrivialFar_mul {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {R : ℝ} {g g' : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsEquivariantGaugeTrivialFar L ρ h R g)
    (hg' : IsEquivariantGaugeTrivialFar L ρ h R g') : IsEquivariantGaugeTrivialFar L ρ h R (fun x => g' x * g x) where
  isSmoothUnitaryOn := ⟨hg'.isSmoothUnitaryOn.contDiffOn.mul hg.isSmoothUnitaryOn.contDiffOn, fun x hx => mul_mem (hg'.isSmoothUnitaryOn.mem_unitary x hx) (hg.isSmoothUnitaryOn.mem_unitary x hx)⟩
  equivariant := fun x hx => by
    obtain ⟨a1, a2⟩ := hg.equivariant x hx
    obtain ⟨b1, b2⟩ := hg'.equivariant x hx
    refine ⟨?_, by rw [← a2, ← b2]⟩
    rw [mul_assoc, a1, ← mul_assoc, b1, mul_assoc]
  eq_one_of_le_threeHalvesRadius := fun x hx hR => by simp [hg.eq_one_of_le_threeHalvesRadius x hx hR, hg'.eq_one_of_le_threeHalvesRadius x hx hR]

theorem isDeckEquivariantField_add {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {c v : RealFourSpace → FieldSpace} (hc : IsDeckEquivariantField L ρ h c) (hv : IsDeckEquivariantField L ρ h v) :
    IsDeckEquivariantField L ρ h (c + v) := fun x hx => by
  obtain ⟨a1, a2⟩ := hc x hx
  obtain ⟨b1, b2⟩ := hv x hx
  simp only [Pi.add_apply]
  exact ⟨by rw [map_add, ← a1, ← b1], by rw [← a2, ← b2]⟩

theorem isDeckEquivariantField_sub {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {c v : RealFourSpace → FieldSpace} (hc : IsDeckEquivariantField L ρ h c) (hv : IsDeckEquivariantField L ρ h v) :
    IsDeckEquivariantField L ρ h (c - v) := fun x hx => by
  obtain ⟨a1, a2⟩ := hc x hx
  obtain ⟨b1, b2⟩ := hv x hx
  simp only [Pi.sub_apply]
  exact ⟨by rw [map_sub, ← a1, ← b1], by rw [← a2, ← b2]⟩

theorem isDeckGaugeIntertwiner_of_isEquivariantGaugeTrivialFar [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} {R : ℝ} {g : RealFourSpace → GaugeAmbientAlgebra 2 2}
    (hg : IsEquivariantGaugeTrivialFar L ρ h R g) : IsDeckGaugeIntertwiner L ρ h h g := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hGam⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact ⟨hg.isSmoothUnitaryOn, 1, hGam.2.1, 1, hGam.2.1, fun x hx => by simpa using hg.equivariant x hx⟩

end EquivariantGaugeLimit
end MonopoleEquations
