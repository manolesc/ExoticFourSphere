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

theorem isSmoothFamily_negCutoffCoordSection [Fact OrthonormalFrameProperties] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hK : Θ.IsThickenedModel 𝒢 R D W K cen ψ fr)
    {O : Set (ℝ × X)} {τ : ℝ → X → Λ} {χ : (Θ.toGaugeSystem 𝒢).orbitZeroSet → ℝ} (hτ : Θ.IsEquivariantKernelSection 𝒢 O τ)
    (hχ : K.IsSmoothFamily fun _ => χ)
    (hsup : ∀ y ∈ tsupport χ, ∀ w, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace w → (w.1, w.2.1) ∈ O) :
    K.IsSmoothFamily (negCutoffCoordSection K ψ fr τ χ) := by
  intro i
  have hψ : ContDiffOn ℝ ∞ (ψ i) (K.chart i).target := (hK.framedChart i).isLiftedChart.contDiffOn
  have hfr : ContDiffOn ℝ ∞ (fr i) (K.chart i).target := (hK.framedChart i).contDiffOn_frame
  have hc0 : ContDiff ℝ ∞ fun p : ℝ × (RealCoordinateSpace r →L[ℝ] Λ) => Θ.frameCoordinates p.1 p.2 :=
    ((Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ).2.2.1
  have hfr2 : ContDiffOn ℝ ∞ (fun v : ℝ × RealCoordinateSpace r => (v.1, fr i v)) (K.chart i).target :=
    contDiffOn_fst.prodMk hfr
  have hco0 : ContDiffOn ℝ ∞ ((fun p : ℝ × (RealCoordinateSpace r →L[ℝ] Λ) => Θ.frameCoordinates p.1 p.2) ∘
      fun v : ℝ × RealCoordinateSpace r => (v.1, fr i v)) (K.chart i).target := ContDiff.comp_contDiffOn hc0 hfr2
  have hco : ContDiffOn ℝ ∞ (fun v : ℝ × RealCoordinateSpace r => Θ.frameCoordinates v.1 (fr i v)) (K.chart i).target :=
    hco0.congr fun v _ => rfl
  have hp1 : ContDiffOn ℝ ∞ (fun v : ℝ × RealCoordinateSpace r => (ψ i v).1) (K.chart i).target := hψ.fst
  have hp : ContDiffOn ℝ ∞ (fun v : ℝ × RealCoordinateSpace r => (v.1, (ψ i v).1)) (K.chart i).target :=
    contDiffOn_fst.prodMk hp1
  have hF : ContDiffOn ℝ ∞ (fun v : ℝ × RealCoordinateSpace r =>
      -((χ ∘ (K.chart i).symm) v • Θ.frameCoordinates v.1 (fr i v) (τ v.1 (ψ i v).1))) (K.chart i).target := by
    refine contDiffOn_of_locally_contDiffOn fun v hv => ?_
    by_cases hs : (K.chart i).symm v ∈ tsupport χ
    · refine ⟨(K.chart i).target ∩ (fun v : ℝ × RealCoordinateSpace r => (v.1, (ψ i v).1)) ⁻¹' O,
        hp.continuousOn.isOpen_inter_preimage (K.chart i).open_target hτ.isOpenInvariant.1,
        ⟨hv, hsup _ hs (v.1, ψ i v) (hK.chart_symm_eq i v hv)⟩, ?_⟩
      have hτ' : ContDiffOn ℝ ∞ (fun v : ℝ × RealCoordinateSpace r => τ v.1 (ψ i v).1)
          ((K.chart i).target ∩ ((K.chart i).target ∩ (fun v : ℝ × RealCoordinateSpace r => (v.1, (ψ i v).1)) ⁻¹' O)) :=
        (ContDiffOn.comp (g := fun z : ℝ × X => τ z.1 z.2) hτ.contDiffOn (hp.mono inter_subset_left)
          fun u hu => hu.2.2).congr fun u _ => rfl
      exact (((hχ i).mono inter_subset_left).smul
        ((hco.mono inter_subset_left).clm_apply hτ')).neg
    · refine ⟨(K.chart i).target ∩ (K.chart i).symm ⁻¹' (tsupport χ)ᶜ,
        (K.chart i).continuousOn_symm.isOpen_inter_preimage (K.chart i).open_target
          (isClosed_tsupport _).isOpen_compl, ⟨hv, hs⟩, ?_⟩
      refine (contDiffOn_const (c := (0 : StandardInnerSpace r))).congr fun u hu => ?_
      simp [image_eq_zero_of_notMem_tsupport hu.2.2]
  refine hF.congr fun v hv => ?_
  show negCutoffCoordSection K ψ fr τ χ i ((K.chart i).symm v) = _
  unfold negCutoffCoordSection
  rw [(K.chart i).right_inv hv]
  rfl

end CutoffCoordSection
end MonopoleEquations
