import MonopoleEquations.ThickenedFiniteIndexSystems.FramedChartFibreDerivative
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

theorem exists_isFramedChart_of_surjective [Fact ExistsLiftedChartInSlice] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (Θ : EquivariantKernelBundle X Y G Λ H) {r n : ℕ}
    (hS : (Θ.toGaugeSystem 𝒢).IsAdmissible) (c : ℝ × X × Λ) (hc : c ∈ (Θ.toGaugeSystem 𝒢).zeroSet)
    (hsurj : Function.Surjective ((Θ.toGaugeSystem 𝒢).linearizedEquation c.1 c.2)) (W : Set (ℝ × X × Λ)) (hW : W ∈ 𝓝 c)
    (N : Set (ℝ × X)) (φ : ℝ × X → RealCoordinateSpace r →L[ℝ] Λ) (hN : IsOpen N) (hcN : (c.1, c.2.1) ∈ N)
    (hφ : ContDiffOn ℝ ∞ φ N) (hfr : ∀ z ∈ N, Θ.IsOrthonormalKernelFrame z.1 z.2 (φ z))
    (v₀ : RealCoordinateSpace n →L[ℝ] X × Λ) (hb : (Θ.toGaugeSystem 𝒢).IsKernelBasisModOrbit c.1 c.2 v₀)
    (hδ : (Θ.toGaugeSystem 𝒢).gaugeFixing c.1 c.2 ∘L v₀ = 0) :
    ∃ (V : Set (ℝ × RealCoordinateSpace n)) (ψ : ℝ × RealCoordinateSpace n → X × Λ),
      Θ.IsFramedChart 𝒢 c W V ψ (fun v => φ (v.1, (ψ v).1)) ∧ fibreFderiv ψ (c.1, 0) = v₀ ∧
        ∀ v ∈ V, (v.1, (ψ v).1) ∈ N := by
  have hN₀ : W ∩ {w : ℝ × X × Λ | (w.1, w.2.1) ∈ N} ∈ 𝓝 c :=
    inter_mem hW ((hN.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mem_nhds hcN)
  obtain ⟨V, ψ, hch, hcV, hψc, hDu, hV⟩ :=
    ((Fact.out : ExistsLiftedChartInSlice) _ _ _ _ _ (Θ.toGaugeSystem 𝒢) hS n c hc hsurj).2 v₀ hb hδ _ hN₀
  refine ⟨V, ψ, ⟨hch, ⟨hcV, hψc⟩, fun v hv => ⟨(hV v hv).1.1, ?_⟩, ?_,
    fun v hv => hfr _ (hV v hv).1.2⟩, hDu, fun v hv => (hV v hv).1.2⟩
  · exact (hV v hv).2.2
  · exact hφ.comp (contDiff_fst.contDiffOn.prodMk (contDiff_fst.comp_contDiffOn hch.contDiffOn))
      (fun v hv => (hV v hv).1.2)

end FramedChartExistence
end MonopoleEquations
