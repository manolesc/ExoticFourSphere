import MonopoleEquations.ThickenedFiniteIndexSystems.FramedChartOfSurjective
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace FramedChartExistence
open ParametrizedGaugeSystem EquivariantKernelBundle

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  {Λ H : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [CompleteSpace H]

theorem exists_isFramedChart_isPositivelyOriented [Fact ExistsLiftedChartInSlice] [Fact IsLiftedChartOfOpenSubset] [Fact ConstantReferenceSignProperties] [Fact ThickenedReferenceOperatorProperties]
    (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hv : 𝒢.IsAdmissible) (Θ : EquivariantKernelBundle X Y G Λ H) (r : ℕ) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r)
    (hS : (Θ.toGaugeSystem 𝒢).IsAdmissible) (c : ℝ × X × Λ) (hc : c ∈ (Θ.toGaugeSystem 𝒢).zeroSet)
    (hsurj : Function.Surjective ((Θ.toGaugeSystem 𝒢).linearizedEquation c.1 c.2)) (W : Set (ℝ × X × Λ)) (hW : W ∈ 𝓝 c)
    (N : Set (ℝ × X)) (φ : ℝ × X → RealCoordinateSpace r →L[ℝ] Λ) (hN : IsOpen N) (hcN : (c.1, c.2.1) ∈ N)
    (hNO : N ⊆ Θ.domain) (hφ : ContDiffOn ℝ ∞ φ N) (hfr : ∀ z ∈ N, Θ.IsOrthonormalKernelFrame z.1 z.2 (φ z))
    (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hR : 𝒢.InvariantOrientation 0 R) (hr : 0 < r) :
    ∃ (V : Set (ℝ × RealCoordinateSpace r)) (ψ : ℝ × RealCoordinateSpace r → X × Λ) (fr : ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ),
      Θ.IsFramedChart 𝒢 c W V ψ fr ∧ Θ.IsPositivelyOriented 𝒢 R V ψ fr := by
  have hRS := (Fact.out : ThickenedReferenceOperatorProperties) X Y L L' G 𝒢 hv Λ H Θ r hΘ R hR
  obtain ⟨hS₀inv, hS₀cpt, -, -, -, -⟩ := hRS c.1 c.2.1 (φ (c.1, c.2.1)) (hNO hcN) (hfr _ hcN)
  have hSP := (Fact.out : ConstantReferenceSignProperties) _ _ _ _ _ (Θ.toGaugeSystem 𝒢) hS r (Θ.referenceOperator (R c.1) c.1 c.2.1 (φ (c.1, c.2.1)))
    c.1 c.2 hc hsurj hS₀inv (hS₀cpt c.2.2)
  obtain ⟨v₀, hb, hδ⟩ := ((Fact.out : ExistsLiftedChartInSlice) _ _ _ _ _ (Θ.toGaugeSystem 𝒢) hS r c hc hsurj).1.2 hSP.1
  have hex : ∃ v₁ : RealCoordinateSpace r →L[ℝ] X × Λ, (Θ.toGaugeSystem 𝒢).IsKernelBasisModOrbit c.1 c.2 v₁ ∧
      (Θ.toGaugeSystem 𝒢).gaugeFixing c.1 c.2 ∘L v₁ = 0 ∧
      (Θ.toGaugeSystem 𝒢).orientationSign (fun _ => Θ.referenceOperator (R c.1) c.1 c.2.1 (φ (c.1, c.2.1))) c.1 c.2 v₁ = 1 := by
    rcases orientationSign_eq_one_or_eq_neg_one (Θ.toGaugeSystem 𝒢) (fun _ => Θ.referenceOperator (R c.1) c.1 c.2.1 (φ (c.1, c.2.1))) c.1 c.2 v₀ with h1 | h1
    · exact ⟨v₀, hb, hδ, h1⟩
    · obtain ⟨A, hA, hAn⟩ := exists_det_ne_zero_not_pos r hr
      obtain ⟨hb', hsg'⟩ := (hSP.2 v₀ hb).2.2.2.1 A 0 hA
      refine ⟨_, hb', ?_, ?_⟩
      · rw [ContinuousLinearMap.comp_zero, add_zero, ← ContinuousLinearMap.comp_assoc, hδ,
          ContinuousLinearMap.zero_comp]
      · rw [hsg', h1, if_neg hAn]; norm_num
  obtain ⟨v₁, hb1, hδ1, hsg1⟩ := hex
  obtain ⟨V, ψ, hF, hDu, hVN⟩ := exists_isFramedChart_of_surjective 𝒢 Θ hS c hc hsurj W hW N φ hN hcN hφ hfr v₁ hb1 hδ1
  have hev := (hSP.2 v₁ hb1).2.2.2.2.2
  have hp0 : ((c.1, (0 : RealCoordinateSpace r)) : ℝ × RealCoordinateSpace r) ∈ V := hF.center_mem.1
  have hVn : V ∈ 𝓝 ((c.1, (0 : RealCoordinateSpace r)) : ℝ × RealCoordinateSpace r) := hF.isLiftedChart.isOpen.mem_nhds hp0
  have hψc : ContinuousAt ψ (c.1, 0) := hF.isLiftedChart.contDiffOn.continuousOn.continuousAt hVn
  have hDuc : ContinuousAt (fibreFderiv ψ) (c.1, 0) :=
    (continuousOn_fibreFderiv ψ V hF.isLiftedChart.contDiffOn hF.isLiftedChart.isOpen).continuousAt hVn
  have hfrc : ContinuousAt (fun v : ℝ × RealCoordinateSpace r => φ (v.1, (ψ v).1)) (c.1, 0) :=
    hF.contDiffOn_frame.continuousOn.continuousAt hVn
  have hψ0 : ψ (c.1, 0) = c.2 := hF.center_mem.2
  have hk : Tendsto (fun v : ℝ × RealCoordinateSpace r => ((v.1, (ψ v).1), φ (v.1, (ψ v).1))) (𝓝 (c.1, 0))
      (𝓝[Θ.domain ×ˢ univ] ((c.1, c.2.1), φ (c.1, c.2.1))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := ((continuous_fst.continuousAt.prodMk (continuous_fst.continuousAt.comp hψc)).prodMk
        hfrc).tendsto
      simpa only [Function.comp_apply, hψ0] using h1
    · filter_upwards [hVn] with v hv
      exact ⟨hNO (hVN v hv), mem_univ _⟩
  have href := ((hRS c.1 c.2.1 (φ (c.1, c.2.1)) (hNO hcN) (hfr _ hcN)).2.2.2.2.1).tendsto.comp hk
  have hG : Tendsto (fun v : ℝ × RealCoordinateSpace r => (((v.1, ψ v), fibreFderiv ψ v),
      Θ.referenceOperator (R v.1) v.1 (ψ v).1 (φ (v.1, (ψ v).1)))) (𝓝 (c.1, 0))
      (𝓝 (((c.1, c.2), v₁), Θ.referenceOperator (R c.1) c.1 c.2.1 (φ (c.1, c.2.1)))) := by
    refine Tendsto.prodMk_nhds (Tendsto.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_) ?_) href
    · exact continuous_fst.continuousAt.tendsto
    · simpa only [hψ0] using hψc.tendsto
    · simpa only [hDu] using hDuc.tendsto
  obtain ⟨V', hV'U, hV'o, hcV'⟩ := mem_nhds_iff.1 (inter_mem (hG.eventually hev) hVn)
  refine ⟨V', ψ, fun v => φ (v.1, (ψ v).1),
    ⟨(Fact.out : IsLiftedChartOfOpenSubset) _ _ _ _ _ (Θ.toGaugeSystem 𝒢) hS r V V' ψ hF.isLiftedChart hV'o (fun v hv => (hV'U hv).2),
      ⟨hcV', hψ0⟩, fun v hv => hF.mem_slice v (hV'U hv).2, hF.contDiffOn_frame.mono (fun v hv => (hV'U hv).2),
      fun v hv => hF.isOrthonormalKernelFrame v (hV'U hv).2⟩, ?_⟩
  intro v hv
  have hvV := (hV'U hv).2
  have hcpt := (hRS v.1 (ψ v).1 (φ (v.1, (ψ v).1)) (hNO (hVN v hvV)) (hfr _ (hVN v hvV))).2.1 (ψ v).2
  exact ((hV'U hv).1 (hF.isLiftedChart.mem_zeroSet v hvV) (hF.isLiftedChart.isBasis_fibreDeriv v hvV) hcpt).trans hsg1

end FramedChartExistence
end MonopoleEquations
