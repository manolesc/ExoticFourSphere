import MonopoleEquations.ThickenedFiniteIndexSystems.CutoffCoordinateSection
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

theorem localSection_add_negCutoffCoordSection_eq_zero_iff [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact OrbitMapOpenSeparated] (h𝒢 : 𝒢.IsAdmissible)
    (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hK : Θ.IsThickenedModel 𝒢 R D W K cen ψ fr) {O : Set (ℝ × X)} {τ : ℝ → X → Λ}
    {χ : (Θ.toGaugeSystem 𝒢).orbitZeroSet → ℝ} (hτ : Θ.IsEquivariantKernelSection 𝒢 O τ)
    (hsup : ∀ y ∈ tsupport χ, ∀ w, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace w → (w.1, w.2.1) ∈ O)
    (y : (Θ.toGaugeSystem 𝒢).orbitZeroSet) (w : ℝ × X × Λ) (hy : y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace w) :
    (K.localSection (K.chartIndexAt y) y + negCutoffCoordSection K ψ fr τ χ (K.chartIndexAt y) y = 0 ↔ w.2.2 = χ y • τ w.1 w.2.1) ∧
    (y ∈ tsupport χ →
      ‖negCutoffCoordSection K ψ fr τ χ (K.chartIndexAt y) y‖ ^ 2 = χ y ^ 2 * Θ.innerProduct w.1 (τ w.1 w.2.1) (τ w.1 w.2.1)) := by
  have hy' : y ∈ (K.chart (K.chartIndexAt y)).source := (K.exists_mem_chart_source y).choose_spec
  set i := K.chartIndexAt y
  set v := K.chart i y with hvdef
  have hv : v ∈ (K.chart i).target := (K.chart i).map_source hy'
  have hsy : (K.chart i).symm v = y := (K.chart i).left_inv hy'
  have hs := hK.frame_localSection_eq i v hv
  rw [hsy] at hs
  obtain ⟨hZ, hO, hfr, -⟩ := mem_zeroSet_of_mem_chart_target hK i hv
  have hsym := hK.chart_symm_eq i v hv
  rw [hsy] at hsym
  have hE := (Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have hq := ((Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ (Θ.toGaugeSystem 𝒢) hE.1).2.2.1
  obtain ⟨ht, g, hg⟩ := (hq (v.1, ψ i v) w).1 (hsym.symm.trans hy)
  simp only at ht hg
  have hF := ((Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ).2.1 _ _ _ hO hfr
  have hP : Θ.kernelOperator v.1 (ψ i v).1 (ψ i v).2 = 0 := congrArg Prod.snd hZ.2
  have hsi : K.localSection i y = Θ.frameCoordinates v.1 (fr i v) (ψ i v).2 := by
    rw [← hs]; exact (DFunLike.congr_fun hF.1 _).symm
  have hw2 : w.2.2 = Θ.extensionAction g (ψ i v).2 := congrArg Prod.snd hg
  have hw1 : w.2.1 = 𝒢.action v.1 g (ψ i v).1 := congrArg Prod.fst hg
  have hsg : negCutoffCoordSection K ψ fr τ χ i y = -(χ y • Θ.frameCoordinates v.1 (fr i v) (τ v.1 (ψ i v).1)) := rfl
  have inj : ∀ a b, Θ.kernelOperator v.1 (ψ i v).1 a = 0 → Θ.kernelOperator v.1 (ψ i v).1 b = 0 →
      Θ.frameCoordinates v.1 (fr i v) a = Θ.frameCoordinates v.1 (fr i v) b → a = b := by
    intro a b ha hb h
    rw [← (hF.2.1 a ha).1, ← (hF.2.1 b hb).1, h]
  have hOx : y ∈ tsupport χ → (v.1, (ψ i v).1) ∈ O := fun hyt => hsup y hyt (v.1, ψ i v) hsym
  rw [hsi, hsg, hw2, hw1, ht]
  refine ⟨?_, fun hyt => ?_⟩
  · by_cases hχ : χ y = 0
    · simp only [hχ, zero_smul, neg_zero, add_zero]
      constructor
      · intro h
        rw [← (hF.2.1 _ hP).1, h, map_zero, map_zero]
      · intro h
        have h0 : (ψ i v).2 = 0 := (Θ.extensionAction g).injective (h.trans (map_zero _).symm)
        rw [h0, map_zero]
    · have hO' := hOx (subset_tsupport _ hχ)
      have hPτ := hτ.kernelOperator_apply_eq_zero _ _ hO'
      rw [add_neg_eq_zero, ← map_smul, hτ.map_action _ _ g hO', ← map_smul]
      constructor
      · intro h
        rw [inj _ _ hP (by rw [map_smul, hPτ, smul_zero]) h]
      · intro h
        rw [(Θ.extensionAction g).injective h]
  · have hO' := hOx hyt
    have hPτ := hτ.kernelOperator_apply_eq_zero _ _ hO'
    rw [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, (hF.2.1 _ hPτ).2,
      hτ.map_action _ _ g hO', hΘ.innerProduct_map_action]

end CutoffCoordSection
end MonopoleEquations
