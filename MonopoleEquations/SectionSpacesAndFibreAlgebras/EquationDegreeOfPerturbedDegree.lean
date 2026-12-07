import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConstantPathCompactModuloGauge
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConstantPathDegree

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem hasEquationDegree_neg [Fact ExistsOppositeOrientationRealization] (hP : P.IsQuaternionicUnitary) (hX : Nonempty X) (hV : Nontrivial V) {M : CompatibleMetric B}
    {c : GaugeFactor r s → ℝ} {N : 𝒜.LocalFamily (V → EquationFibre r s V)} {O : Set (Configuration 𝒜 r s V)} {n : ℤ}
    (h : HasEquationDegree M c N O n) : HasEquationDegree M c N O (-n) := by
  obtain ⟨𝒟, J, ℛ, N', O', t, ht, hN, hD, he, hc, hη, hNe, hO, hdeg⟩ := h
  obtain ⟨ℛ', hℛ'⟩ := (Fact.out : ExistsOppositeOrientationRealization) X 𝒜 r s V P hP B hX hV 𝒟 J ℛ
  exact ⟨𝒟, J, ℛ', N', O', t, ht, hN, hD, he, hc, hη, hNe, hO, hℛ' N' O' t n ht hN hD hdeg⟩

theorem hasEquationDegree_iff_hasPerturbedDegree [Fact ExistsOppositeOrientationRealization] [Fact RealizationDegreeUniqueUpToSign] [Fact GeometricSystemCorrespondence] [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] (hP : P.IsQuaternionicUnitary)
    (hX : Nonempty X) (hV : Nontrivial V) {M : CompatibleMetric B} {c : GaugeFactor r s → ℝ} {A₀ : Fin 𝒜.numCharts → GaugePotential r s}
    {hA : M.IsConnection A₀} {J : Set ℝ} (ℛ : OrientedCompletedRealization (constPath M c A₀ hA) J) (h0 : (0 : ℝ) ∈ J)
    {N : 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B (fun _ => N)) {O : Set (Configuration 𝒜 r s V)} (hD : M.IsAdmissibleDomain O) (n : ℤ) :
    HasEquationDegree M c N O n ↔ ℛ.HasPerturbedDegree (fun _ => N) (sectionDomain (constPath M c A₀ hA) O) 0 n ∨
      ℛ.HasPerturbedDegree (fun _ => N) (sectionDomain (constPath M c A₀ hA) O) 0 (-n) := by
  constructor
  · rintro ⟨𝒟', J', ℛ', N', O', t', ht', hN', hD', he, hc, hη, hNe, hO, hdeg⟩
    refine (Fact.out : RealizationDegreeUniqueUpToSign) X 𝒜 r s V P hP B 𝒟' (constPath M c A₀ hA) J' J ℛ' ℛ N' (fun _ => N) O'
      (sectionDomain (constPath M c A₀ hA) O) t' 0 ht' h0 hN' hN hD' (isAdmissibleDomain_sectionDomain hP ℛ hD) he hc hη hNe (fun u u' h1 h2 => ?_) n hdeg
    rw [hO u]
    constructor
    · rintro ⟨c', hc', k1, k2⟩
      exact ⟨c', hc', fun a x hx => (k1 a hx).trans (h1 a hx), fun a x hx => (k2 a hx).trans (h2 a hx)⟩
    · rintro ⟨c', hc', k1, k2⟩
      exact ⟨c', hc', fun a x hx => (k1 a hx).trans (h1 a hx).symm,
        fun a x hx => (k2 a hx).trans (h2 a hx).symm⟩
  · have hpos : ∀ m, ℛ.HasPerturbedDegree (fun _ => N) (sectionDomain (constPath M c A₀ hA) O) 0 m → HasEquationDegree M c N O m := fun m h =>
      ⟨constPath M c A₀ hA, J, ℛ, fun _ => N, sectionDomain (constPath M c A₀ hA) O, 0, h0, hN, isAdmissibleDomain_sectionDomain hP ℛ hD,
        fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => Iff.rfl, h⟩
    rintro (h | h)
    · exact hpos n h
    · have := hasEquationDegree_neg hP hX hV (hpos _ h)
      rwa [neg_neg] at this

end ConstantPathDegree
end MonopoleEquations
