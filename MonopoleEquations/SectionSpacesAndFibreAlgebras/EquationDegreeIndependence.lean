import MonopoleEquations.SectionSpacesAndFibreAlgebras.ModuliDegreeProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

theorem equationDegreeUniqueUpToSign_of_properties [Fact RealizationDegreeUniqueUpToSign] [Fact GaugeDegreeProperties] : EquationDegreeUniqueUpToSign := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B M c N₀ O₀ m n hm hn
  obtain ⟨𝒟, J, ℛ, N, O, t, htJ, hN, hO, hMe, hc, hη, hNe, hOe, hd⟩ := hm
  obtain ⟨𝒟', J', ℛ', N', O', t', htJ', hN', hO', hMe', hc', hη', hNe', hOe', hd'⟩ := hn
  have eqt : ∀ {W : Type} {f g h : 𝒜.LocalFamily W}, 𝒜.EqOnTargets f h → 𝒜.EqOnTargets g h → 𝒜.EqOnTargets f g := by
    intro W f g h hf hg a x hx
    exact (hf a hx).trans (hg a hx).symm
  have key := (Fact.out : RealizationDegreeUniqueUpToSign) X 𝒜 r s V P hP B 𝒟 𝒟' J J' ℛ ℛ' N N' O O' t t' htJ htJ' hN hN' hO hO'
    (eqt hMe hMe') (hc.trans hc'.symm) (eqt hη hη') (eqt hNe hNe') ?_ m hd
  · have uq := ((Fact.out : GaugeDegreeProperties) X 𝒜 r s V P hP B 𝒟' J' ℛ' N' hN' O' hO' t' htJ').1
    rcases key with h | h
    · exact Or.inl (uq _ _ h hd')
    · exact Or.inr (by have := uq _ _ h hd'; omega)
  · intro u u' hA hΦ
    rw [hOe u, hOe' u']
    constructor
    · rintro ⟨c', hc₀, h₁, h₂⟩
      exact ⟨c', hc₀, fun a x hx => (h₁ a hx).trans (hA a hx),
        fun a x hx => (h₂ a hx).trans (hΦ a hx)⟩
    · rintro ⟨c', hc₀, h₁, h₂⟩
      exact ⟨c', hc₀, fun a x hx => (h₁ a hx).trans (hA a hx).symm,
        fun a x hx => (h₂ a hx).trans (hΦ a hx).symm⟩

instance instFactDegreeIndependent [Fact RealizationDegreeUniqueUpToSign] [Fact GaugeDegreeProperties] : Fact EquationDegreeUniqueUpToSign :=
  ⟨equationDegreeUniqueUpToSign_of_properties⟩
end MonopoleEquations
