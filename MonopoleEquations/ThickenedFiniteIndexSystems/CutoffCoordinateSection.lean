import MonopoleEquations.ThickenedFiniteIndexSystems.EquivariantKernelSection
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CutoffCoordSection
open ParametrizedGaugeSystem EquivariantKernelBundle

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H]
  {𝒢 : ParametrizedGaugeSystem X Y L L' G} {Θ : EquivariantKernelBundle X Y G Λ H} {r : ℕ} {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}
  {D : Set (ℝ × X × Λ)} {W : ℝ × X × Λ → Set (ℝ × X × Λ)} {K : FibredBundleSection r (Θ.toGaugeSystem 𝒢).orbitZeroSet}
  {cen : K.chartIndexType → ℝ × X × Λ} {ψ : K.chartIndexType → ℝ × RealCoordinateSpace r → X × Λ} {fr : K.chartIndexType → ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ}

def negCutoffCoordSection (K : FibredBundleSection r (Θ.toGaugeSystem 𝒢).orbitZeroSet) (ψ : K.chartIndexType → ℝ × RealCoordinateSpace r → X × Λ) (fr : K.chartIndexType → ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ)
    (τ : ℝ → X → Λ) (χ : (Θ.toGaugeSystem 𝒢).orbitZeroSet → ℝ) (i : K.chartIndexType) (y : (Θ.toGaugeSystem 𝒢).orbitZeroSet) : StandardInnerSpace r :=
  -(χ y • Θ.frameCoordinates (K.chart i y).1 (fr i (K.chart i y)) (τ (K.chart i y).1 (ψ i (K.chart i y)).1))

theorem mem_zeroSet_of_mem_chart_target (hK : Θ.IsThickenedModel 𝒢 R D W K cen ψ fr) (i : K.chartIndexType) {v : ℝ × RealCoordinateSpace r}
    (hv : v ∈ (K.chart i).target) :
    (v.1, ψ i v) ∈ (Θ.toGaugeSystem 𝒢).zeroSet ∧ (v.1, (ψ i v).1) ∈ Θ.domain ∧ Θ.IsOrthonormalKernelFrame v.1 (ψ i v).1 (fr i v) ∧
      K.chart i ((K.chart i).symm v) = v := by
  have hZ := (hK.framedChart i).isLiftedChart.mem_zeroSet v hv
  exact ⟨hZ, hZ.1.1, (hK.framedChart i).isOrthonormalKernelFrame v hv, (K.chart i).right_inv hv⟩

theorem isCutoffSectionCoordinates_negCutoffCoordSection (τ : ℝ → X → Λ) (χ : (Θ.toGaugeSystem 𝒢).orbitZeroSet → ℝ) :
    Θ.IsCutoffSectionCoordinates 𝒢 K ψ fr τ χ (negCutoffCoordSection K ψ fr τ χ) := by
  intro i v hv
  simp only [negCutoffCoordSection]
  rw [(K.chart i).right_inv hv]

theorem negCutoffCoordSection_eq_zero_of_not_mem_tsupport (τ : ℝ → X → Λ) (χ : (Θ.toGaugeSystem 𝒢).orbitZeroSet → ℝ) (i : K.chartIndexType) (y : (Θ.toGaugeSystem 𝒢).orbitZeroSet)
    (hy : y ∉ tsupport χ) : negCutoffCoordSection K ψ fr τ χ i y = 0 := by
  simp [negCutoffCoordSection, image_eq_zero_of_notMem_tsupport hy]

theorem negCutoffCoordSection_eq_transition [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact OrbitMapOpenSeparated] (h𝒢 : 𝒢.IsAdmissible)
    (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hK : Θ.IsThickenedModel 𝒢 R D W K cen ψ fr) {O : Set (ℝ × X)} {τ : ℝ → X → Λ}
    {χ : (Θ.toGaugeSystem 𝒢).orbitZeroSet → ℝ} (hτ : Θ.IsEquivariantKernelSection 𝒢 O τ)
    (hsup : ∀ y ∈ tsupport χ, ∀ w, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace w → (w.1, w.2.1) ∈ O) (i j : K.chartIndexType)
    (y : (Θ.toGaugeSystem 𝒢).orbitZeroSet) (hy : y ∈ (K.chart i).source ∩ (K.chart j).source) :
    negCutoffCoordSection K ψ fr τ χ i y = K.transition i j y (negCutoffCoordSection K ψ fr τ χ j y) := by
  by_cases hχ : χ y = 0
  · simp [negCutoffCoordSection, hχ]
  have hyt : y ∈ tsupport χ := subset_tsupport _ hχ
  set v := K.chart i y with hvdef
  set w := K.chart j y with hwdef
  have hv : v ∈ (K.chart i).target := (K.chart i).map_source hy.1
  have hw : w ∈ (K.chart j).target := (K.chart j).map_source hy.2
  have hsv : (K.chart i).symm v = y := (K.chart i).left_inv hy.1
  have hsw : (K.chart j).symm w = y := (K.chart j).left_inv hy.2
  have hyv := hK.chart_symm_eq i v hv
  have hyw := hK.chart_symm_eq j w hw
  rw [hsv] at hyv
  rw [hsw] at hyw
  have hE := (Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have hq := ((Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ (Θ.toGaugeSystem 𝒢) hE.1).2.2.1
  obtain ⟨ht, g, hg⟩ := (hq (w.1, ψ j w) (v.1, ψ i v)).1 (hyw.symm.trans hyv)
  simp only at ht hg
  have hk := hK.transition_eq i j v hv w hw g ht.symm (by rw [ht]; exact hg)
  rw [hsv] at hk
  obtain ⟨-, hOi, hfri, -⟩ := mem_zeroSet_of_mem_chart_target hK i hv
  obtain ⟨-, hOj, hfrj, -⟩ := mem_zeroSet_of_mem_chart_target hK j hw
  have hOx : (w.1, (ψ j w).1) ∈ O := hsup y hyt (w.1, ψ j w) hyw
  have hFE := (Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have hFj := hFE.2.1 _ _ _ hOj hfrj
  have hvt : v.1 = w.1 := ht
  rw [hvt] at hOi hfri
  have hFi := hFE.2.1 _ _ _ hOi hfri
  have hku := K.transition_mem_unitary i j y hy
  have hx1 : (ψ i v).1 = 𝒢.action w.1 g (ψ j w).1 := congrArg Prod.fst hg
  have hτg : τ w.1 (ψ i v).1 = Θ.extensionAction g (τ w.1 (ψ j w).1) := by
    rw [hx1]; exact hτ.map_action _ _ g hOx
  have key : Θ.frameCoordinates w.1 (fr i v) (τ w.1 (ψ i v).1) =
      K.transition i j y (Θ.frameCoordinates w.1 (fr j w) (τ w.1 (ψ j w).1)) := by
    have h1 := (hFj.2.2.2.1 g).2
    have h2 := (hFi.2.2.2.2.1 _ hku).2
    rw [← h1, hk, h2, hτg]
    show _ = (K.transition i j y * star (K.transition i j y)) _
    rw [Unitary.mul_star_self_of_mem hku]
    rfl
  simp only [negCutoffCoordSection]
  rw [← hvdef, ← hwdef, hvt, key, map_neg, map_smul]

end CutoffCoordSection
end MonopoleEquations
