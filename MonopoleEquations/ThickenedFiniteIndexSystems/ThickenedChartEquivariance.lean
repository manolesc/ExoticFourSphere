import MonopoleEquations.ThickenedFiniteIndexSystems.ThickenedZeroSetRegionLifts
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickenedChartEquivariance
variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  [Group G] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H]

theorem eq_sum_smul_single {r : ℕ} (x : RealCoordinateSpace r) : x = ∑ b, x b • EuclideanSpace.single b (1 : ℝ) := by
  ext a
  simp [Finset.sum_apply, Pi.single_apply]

theorem map_eq_sum_smul_single {r : ℕ} (f : RealCoordinateSpace r →L[ℝ] Λ) (x : RealCoordinateSpace r) :
    f x = ∑ b, x b • f (EuclideanSpace.single b (1 : ℝ)) := by
  conv_lhs => rw [eq_sum_smul_single x]
  simp only [map_sum, map_smul]

theorem star_single_apply_eq_entry {r : ℕ} (k : StandardInnerSpaceEnd r) (a c : Fin r) :
    (star k) (EuclideanSpace.single a (1 : ℝ)) c = k.entry a c := by
  have h := ContinuousLinearMap.adjoint_inner_right k (EuclideanSpace.single c (1 : ℝ))
    (EuclideanSpace.single a (1 : ℝ))
  rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] at h
  simpa [StandardInnerSpaceEnd.entry, ContinuousLinearMap.star_eq_adjoint] using h

theorem exists_tendsto_orbitZeroSet_of_tendsto [Fact OrbitMapOpenSeparated] {𝒢 : ParametrizedGaugeSystem X Y L L' G} (hv : 𝒢.IsAdmissible) {α : Type} (l : Filter α)
    (y : α → 𝒢.orbitZeroSet) (z : α → ℝ × X) (z₀ : ℝ × X) (h₀ : z₀ ∈ 𝒢.zeroSet) (hz : Tendsto z l (𝓝 z₀))
    (h : ∀ᶠ p in l, (y p).1 = 𝒢.toOrbitSpace (z p)) : ∃ y₀, Tendsto y l (𝓝 y₀) := by
  refine ⟨⟨𝒢.toOrbitSpace z₀, z₀, h₀, rfl⟩, tendsto_subtype_rng.2 ?_⟩
  have hc := ((Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hv).2.1
  exact ((hc.tendsto z₀).comp hz).congr' (h.mono fun p hp => hp.symm)

variable {T : EquivariantKernelBundle X Y G Λ H} {𝒢 : ParametrizedGaugeSystem X Y L L' G} {r : ℕ} {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}
  {D : Set (ℝ × X × Λ)} {W : ℝ × X × Λ → Set (ℝ × X × Λ)} {K : FibredBundleSection r (T.toGaugeSystem 𝒢).orbitZeroSet}
  {cen : K.chartIndexType → ℝ × X × Λ} {ψ : K.chartIndexType → ℝ × RealCoordinateSpace r → X × Λ} {fr : K.chartIndexType → ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ}

theorem val_eq_toOrbitSpace_of_mem_chart_source (hK : T.IsThickenedModel 𝒢 R D W K cen ψ fr) {i : K.chartIndexType} {y : (T.toGaugeSystem 𝒢).orbitZeroSet} (hy : y ∈ (K.chart i).source) :
    y.1 = (T.toGaugeSystem 𝒢).toOrbitSpace (K.time y, ψ i (K.chart i y)) := by
  have h := hK.chart_symm_eq i _ ((K.chart i).map_source hy)
  rwa [(K.chart i).left_inv hy, K.chart_fst_eq_time i y hy] at h

theorem val_eq_toOrbitSpace_action_of_mem_chart_source [Fact OrbitMapOpenSeparated] (hv : (T.toGaugeSystem 𝒢).IsAdmissible) (hK : T.IsThickenedModel 𝒢 R D W K cen ψ fr) {i : K.chartIndexType}
    {y : (T.toGaugeSystem 𝒢).orbitZeroSet} (hy : y ∈ (K.chart i).source) (γ : G) :
    y.1 = (T.toGaugeSystem 𝒢).toOrbitSpace (K.time y, (T.toGaugeSystem 𝒢).action (K.time y) γ (ψ i (K.chart i y))) := by
  rw [val_eq_toOrbitSpace_of_mem_chart_source hK hy]
  exact (((Fact.out : OrbitMapOpenSeparated) _ _ _ _ G _ hv).2.2.1 _ _).2 ⟨rfl, γ, rfl⟩

theorem extensionAction_eq_sum_localSection_smul (hK : T.IsThickenedModel 𝒢 R D W K cen ψ fr) {i : K.chartIndexType} {y : (T.toGaugeSystem 𝒢).orbitZeroSet} (hy : y ∈ (K.chart i).source)
    (γ : G) : T.extensionAction γ (ψ i (K.chart i y)).2 =
      ∑ b, K.localSection i y b • T.extensionAction γ (fr i (K.chart i y) (EuclideanSpace.single b (1 : ℝ))) := by
  have h := hK.frame_localSection_eq i _ ((K.chart i).map_source hy)
  rw [(K.chart i).left_inv hy] at h
  rw [← h, map_eq_sum_smul_single]
  simp only [map_sum, map_smul]

theorem exists_action_eq_and_extensionAction_frame_eq_sum [Fact OrbitMapOpenSeparated] (hv : (T.toGaugeSystem 𝒢).IsAdmissible) (hK : T.IsThickenedModel 𝒢 R D W K cen ψ fr) {i j : K.chartIndexType}
    {y : (T.toGaugeSystem 𝒢).orbitZeroSet} (hi : y ∈ (K.chart i).source) (hj : y ∈ (K.chart j).source) (γi γj : G) :
    ∃ γ, (T.toGaugeSystem 𝒢).action (K.time y) γ ((T.toGaugeSystem 𝒢).action (K.time y) γj (ψ j (K.chart j y))) =
        (T.toGaugeSystem 𝒢).action (K.time y) γi (ψ i (K.chart i y)) ∧
      ∀ a, T.extensionAction γi (fr i (K.chart i y) (EuclideanSpace.single a (1 : ℝ))) =
        ∑ c, (K.transition i j y).entry a c • T.extensionAction γ (T.extensionAction γj (fr j (K.chart j y) (EuclideanSpace.single c (1 : ℝ)))) := by
  obtain ⟨-, g, hg⟩ := (((Fact.out : OrbitMapOpenSeparated) _ _ _ _ G _ hv).2.2.1 _ _).1
    ((val_eq_toOrbitSpace_of_mem_chart_source hK hj).symm.trans (val_eq_toOrbitSpace_of_mem_chart_source hK hi))
  dsimp only at hg
  have hk := hK.transition_eq i j _ ((K.chart i).map_source hi) _ ((K.chart j).map_source hj) g
    (by rw [K.chart_fst_eq_time i y hi, K.chart_fst_eq_time j y hj]) (by rw [K.chart_fst_eq_time i y hi]; exact hg)
  rw [(K.chart i).left_inv hi] at hk
  have hu := K.transition_mem_unitary i j y ⟨hi, hj⟩
  refine ⟨γi * g * γj⁻¹, ?_, fun a => ?_⟩
  · rw [← hv.act_mul, hg, ← hv.act_mul]; simp
  · have h1 : K.transition i j y (star (K.transition i j y) (EuclideanSpace.single a (1 : ℝ))) =
        EuclideanSpace.single a (1 : ℝ) := by
      have := congrArg (fun f : StandardInnerSpaceEnd r => f (EuclideanSpace.single a (1 : ℝ))) hu.2
      simpa using this
    have h2 := congrArg (fun f : RealCoordinateSpace r →L[ℝ] Λ => f (star (K.transition i j y) (EuclideanSpace.single a (1 : ℝ)))) hk
    simp only [ContinuousLinearMap.comp_apply, h1, ContinuousLinearEquiv.coe_coe] at h2
    rw [← h2, map_eq_sum_smul_single]
    simp only [map_sum, map_smul, star_single_apply_eq_entry]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    have : T.extensionAction (γi * g * γj⁻¹) * T.extensionAction γj = T.extensionAction γi * T.extensionAction g := by
      rw [← map_mul, ← map_mul]; simp
    exact (congrArg (fun f : Λ ≃L[ℝ] Λ => f (fr j (K.chart j y) (EuclideanSpace.single c (1 : ℝ)))) this).symm
end ThickenedChartEquivariance
end MonopoleEquations
