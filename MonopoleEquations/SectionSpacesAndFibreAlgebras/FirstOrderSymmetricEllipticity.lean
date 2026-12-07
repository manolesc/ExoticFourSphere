import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
noncomputable section
namespace MonopoleEquations

theorem firstOrderSymmetricIsElliptic_of_properties [Fact CoordinateScaleCompactInjective] [Fact CoordinateScaleComplete] [Fact CoordinateScaleDifferentialBounds] [Fact ExistsAdaptedMollifier] [Fact MollifierWeakRegularity]
    [Fact EllipticRangeKernelDecomposition] : FirstOrderSymmetricIsElliptic := by
  intro X _ _ _ _ _ _ _ 𝒜 W _ _ _ κ hκ W' _ _ _ κ' hκ' G σ σ' hσ hσ' h2 h2' P Ps hP hPs hadj
  have hR : CoordinateScaleCompactInjective := Fact.out
  have hC : CoordinateScaleComplete := Fact.out
  have hD : CoordinateScaleDifferentialBounds := Fact.out
  have hM : ExistsAdaptedMollifier := Fact.out
  have hW : MollifierWeakRegularity := Fact.out
  have hE : EllipticRangeKernelDecomposition := Fact.out
  have good : σ.IsAdmissible :=
    ⟨(hR X 𝒜 W κ hκ σ hσ).1, (hR X 𝒜 W κ hκ σ hσ).2, hC X 𝒜 W κ hκ σ hσ⟩
  have good' : σ'.IsAdmissible :=
    ⟨(hR X 𝒜 W' κ' hκ' σ' hσ').1, (hR X 𝒜 W' κ' hκ' σ' hσ').2, hC X 𝒜 W' κ' hκ' σ' hσ'⟩
  have dP : ∀ k, IsFirstOrderDiffOp P ∧ ∃ C, ∀ u, σ.levelNorm (k + 1) u ≤ C * (σ'.levelNorm k (P u) + σ.levelNorm k u) :=
    fun k => (hD X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' P k).2.2 G hP
  have dPs : ∀ k, IsFirstOrderDiffOp Ps ∧ ∃ C, ∀ u, σ'.levelNorm (k + 1) u ≤ C * (σ.levelNorm k (Ps u) + σ'.levelNorm k u) :=
    fun k => (hD X 𝒜 W' κ' hκ' W κ hκ σ' σ hσ' hσ Ps k).2.2 G hPs
  have bP : ∀ k, σ.IsBoundedLinear σ' (k + 1) k P :=
    fun k => (hD X 𝒜 W κ hκ W' κ' hκ' σ σ' hσ hσ' P k).1 (dP 0).1
  have bPs : ∀ k, σ'.IsBoundedLinear σ (k + 1) k Ps :=
    fun k => (hD X 𝒜 W' κ' hκ' W κ hκ σ' σ hσ' hσ Ps k).1 (dPs 0).1
  have est : InnerProductScale.HasEllipticEstimate σ σ' P Ps := ⟨hadj, bP, bPs, fun k => (dP k).2⟩
  have est' : InnerProductScale.HasEllipticEstimate σ' σ Ps P :=
    ⟨fun v u => by rw [σ.inner_symm, ← hadj, σ'.inner_symm], bPs, bP, fun k => (dPs k).2⟩
  obtain ⟨J, Js, J', Js', hm⟩ := hM X 𝒜 W κ hκ W' κ' hκ' G σ σ' hσ hσ' h2 h2' P (dP 0).1
  obtain ⟨I, Is, I', Is', hm'⟩ := hM X 𝒜 W' κ' hκ' W κ hκ G σ' σ hσ' hσ h2' h2 Ps (dPs 0).1
  have ell : InnerProductScale.IsElliptic σ σ' P Ps :=
    ⟨⟨est, hW _ σ _ σ' P Ps J Js J' Js' good.hasInjectiveInclusion good'.hasInjectiveInclusion est hm⟩,
      ⟨est', hW _ σ' _ σ Ps P I Is I' Is' good'.hasInjectiveInclusion good.hasInjectiveInclusion est' hm'⟩⟩
  exact ⟨good, good', ell, (hE _ σ _ σ' P Ps good good' ell).1⟩

instance instFactFirstOrderSymmetricIsElliptic
    [Fact CoordinateScaleCompactInjective] [Fact CoordinateScaleComplete] [Fact CoordinateScaleDifferentialBounds] [Fact ExistsAdaptedMollifier] [Fact MollifierWeakRegularity]
    [Fact EllipticRangeKernelDecomposition] : Fact FirstOrderSymmetricIsElliptic := ⟨firstOrderSymmetricIsElliptic_of_properties⟩

end MonopoleEquations
