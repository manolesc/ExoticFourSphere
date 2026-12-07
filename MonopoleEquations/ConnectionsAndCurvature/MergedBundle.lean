import MonopoleEquations.ConnectionsAndCurvature.RestrictionChartNeighborhoods
open scoped Quaternion ContDiff Topology RealInnerProductSpace Manifold
noncomputable section
namespace MonopoleEquations
namespace BundleRestriction
variable {r s s' : ℕ} {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {P : QuaternionicRepresentation r s V} {P' : QuaternionicRepresentation r s' V'}
  {σ : Fin s' → Fin s} {ι : V' →L[ℝ] V} {ρ : V →L[ℝ] V'}
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
variable {B : LiftedPrincipalBundle P 𝒜} {B' B₁' : LiftedPrincipalBundle P' 𝒜}

theorem cocycleDefect_eq_restrict_of_gaugeEquivalentOffFinite (hS : IsSubrepresentation P' P σ ι ρ) (h : IsRestriction σ B B') (hO : GaugeEquivalentOffFinite B' B₁')
    {a b c : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c) {z : SpinGaugeMonoid r s} (hz : P.IsIneffectiveCentral z)
    (hB : ∀ᶠ y in 𝓝 x, B.liftedTransition a b y * B.liftedTransition b c (𝒜.transition a b y) = z * B.liftedTransition a c y) {z₁ : SpinGaugeMonoid r s'}
    (h1 : ∀ᶠ y in 𝓝 x, B₁'.liftedTransition a b y * B₁'.liftedTransition b c (𝒜.transition a b y) = z₁ * B₁'.liftedTransition a c y) :
    z₁ = SpinGaugeMonoid.restrict σ z := by
  obtain ⟨hsib, S, g, hg, he⟩ := hO
  have hF := (hB.and h1).and (((isOpen_overlap 𝒜 a b).inter (isOpen_overlap 𝒜 a c)).mem_nhds hx)
  obtain ⟨y, ⟨⟨eB, e1⟩, hy⟩, hyS⟩ := exists_mem_nhds_chart_symm_not_mem_finset hF a S
  obtain ⟨hyb, hψψ, hsb, hsc, hUc⟩ := transition_comp_and_chart_symm_of_mem_overlap hy
  have hyU : y ∈ 𝒜.chartTarget a := hy.1.1
  have hnS := hyS hyU
  have hUOa : y ∈ 𝒜.chartTargetOver (↑S)ᶜ a := ⟨hyU, hnS⟩
  have hUOb : 𝒜.transition a b y ∈ 𝒜.chartTargetOver (↑S)ᶜ b := ⟨hyb.1, by simp only [Set.mem_preimage, hsb]; exact hnS⟩
  have hUOc : 𝒜.transition a c y ∈ 𝒜.chartTargetOver (↑S)ᶜ c := ⟨hUc, by simp only [Set.mem_preimage, hsc]; exact hnS⟩
  have ea := he a b y ⟨hy.1, hUOa⟩
  have eb := he b c (𝒜.transition a b y) ⟨hyb, hUOb⟩
  have ec := he a c y ⟨hy.2, hUOa⟩
  rw [hψψ] at eb
  have eB' : B'.liftedTransition a b y * B'.liftedTransition b c (𝒜.transition a b y) = SpinGaugeMonoid.restrict σ z * B'.liftedTransition a c y := by
    rw [h, h, h, ← spinGaugeMonoid_restrict_mul, ← spinGaugeMonoid_restrict_mul, eB]
  exact central_eq_of_mul_eq_of_factorwise_conj (isIneffectiveCentral_restrict_of_isSubrepresentation hS hz).2.1 (B'.liftedTransition_mem_unitary a c y hy.2) (B₁'.liftedTransition_mem_unitary a c y hy.2)
    ((hg c).2 _ hUOc) ea eb ec (hsib a b y hy.1) (hsib b c _ hyb) (hsib a c y hy.2) eB' e1

def mergedBundle (hS : IsSubrepresentation P' P σ ι ρ) (h : IsRestriction σ B B') (B₁' : LiftedPrincipalBundle P' 𝒜) (hO : GaugeEquivalentOffFinite B' B₁') :
    LiftedPrincipalBundle P 𝒜 where
  liftedTransition a b x := mergeSpinGaugeAlongRestriction σ (B₁'.liftedTransition a b x) (B.liftedTransition a b x)
  contDiffOn_liftedTransition a b := contDiff_mergeSpinGaugeAlongRestriction.comp_contDiffOn ((B₁'.contDiffOn_liftedTransition a b).prodMk (B.contDiffOn_liftedTransition a b))
  liftedTransition_mem_unitary a b x hx := mergeSpinGaugeAlongRestriction_mem_unitary (B₁'.liftedTransition_mem_unitary a b x hx) (B.liftedTransition_mem_unitary a b x hx)
  exists_isIneffectiveCentral_mul_eq a b c x hx := by
    obtain ⟨z, hz, hB⟩ := B.exists_isIneffectiveCentral_mul_eq a b c x hx
    obtain ⟨z₁, -, h1⟩ := B₁'.exists_isIneffectiveCentral_mul_eq a b c x hx
    have hzz := cocycleDefect_eq_restrict_of_gaugeEquivalentOffFinite hS h hO hx hz hB h1
    refine ⟨z, hz, (hB.and h1).mono fun y ⟨e, e1⟩ => ?_⟩
    rw [← mergeSpinGaugeAlongRestriction_mul, e1, e, hzz, mergeSpinGaugeAlongRestriction_mul, mergeSpinGaugeAlongRestriction_restrict_self hS.injective_factorIndex]

theorem isRestriction_mergedBundle (hS : IsSubrepresentation P' P σ ι ρ) (h : IsRestriction σ B B') (hO : GaugeEquivalentOffFinite B' B₁') :
    IsRestriction σ (mergedBundle hS h B₁' hO) B₁' := fun _ _ _ => (restrict_mergeSpinGaugeAlongRestriction hS.injective_factorIndex _ _).symm

theorem mergedBundle_liftedTransition_of_not_mem_range (hS : IsSubrepresentation P' P σ ι ρ) (h : IsRestriction σ B B') (hO : GaugeEquivalentOffFinite B' B₁') (a b : Fin 𝒜.numCharts)
    (x : RealFourSpace) (c : Fin s) (hc : c ∉ Set.range σ) :
    ((mergedBundle hS h B₁' hO).liftedTransition a b x).2.2.2 c = (B.liftedTransition a b x).2.2.2 c :=
  mergeAmbientAlongRestriction_snd_of_not_mem_range hc

theorem gaugeEquivalentOffFinite_mergedBundle (hS : IsSubrepresentation P' P σ ι ρ) (h : IsRestriction σ B B') (hO : GaugeEquivalentOffFinite B' B₁') :
    GaugeEquivalentOffFinite B (mergedBundle hS h B₁' hO) := by
  obtain ⟨hsib, S, g, hg, he⟩ := hO
  refine ⟨fun a b x hx => ?_, S, fun a x => mergeAmbientAlongRestriction σ (g a x) 1, fun a =>
    ⟨contDiff_mergeAmbientAlongRestriction.comp_contDiffOn ((hg a).1.prodMk contDiffOn_const),
      fun x hx => mergeAmbientAlongRestriction_mem_unitary ((hg a).2 x hx) (one_mem _)⟩, fun a b x hx => ?_⟩
  · have := hsib a b x hx
    rw [h] at this
    exact this
  · have e := he a b x hx
    simp only [SpinGaugeMonoid.gaugePart] at e
    rw [h] at e
    show mergeAmbientAlongRestriction σ (g a x) 1 * (B.liftedTransition a b x).2.2 =
      mergeAmbientAlongRestriction σ (B₁'.liftedTransition a b x).2.2 (B.liftedTransition a b x).2.2 * mergeAmbientAlongRestriction σ (g b (𝒜.transition a b x)) 1
    conv_lhs => rw [← mergeAmbientAlongRestriction_restrict_self hS.injective_factorIndex (B.liftedTransition a b x).2.2]
    rw [← mergeAmbientAlongRestriction_mul, ← mergeAmbientAlongRestriction_mul, one_mul, mul_one]
    exact congrArg (fun u => mergeAmbientAlongRestriction σ u (B.liftedTransition a b x).2.2) e

end BundleRestriction
end MonopoleEquations
