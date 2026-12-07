import MonopoleEquations.SectionSpacesAndFibreAlgebras.ConstantPathSectionDomain
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ConstantPathDegree

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

variable (hP : P.IsQuaternionicUnitary) {M : CompatibleMetric B} {c : GaugeFactor r s → ℝ} {A₀ : Fin 𝒜.numCharts → GaugePotential r s} {hA : M.IsConnection A₀}
  {J : Set ℝ} (ℛ : OrientedCompletedRealization (constPath M c A₀ hA) J)
include hP ℛ

theorem isCompactModuloGauge_sectionDomain [Fact GeometricSystemCorrespondence] [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] {O : Set (Configuration 𝒜 r s V)} (hD : M.IsAdmissibleDomain O)
    (N : 𝒜.LocalFamily (V → EquationFibre r s V)) (hC : M.IsCompactModuli c N O) :
    (constPath M c A₀ hA).IsCompactModuloGauge (fun _ => N) (sectionDomain (constPath M c A₀ hA) O) {0} := by
  have hGD := (Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B _ ℛ.scaledSystem ℛ.isGeometric 0
  have hGA := (@Fact.out HasGaugeActionLaws _) M c hP
  refine ⟨fun z hz h0 => ?_, fun z hz => ?_⟩
  · obtain ⟨t, u⟩ := z
    have h := (isSolutionInDomain_constPath_iff hP ℛ hD N t u).1 hz
    exact hC.isIrreducible_of_isPerturbedSolution (0, _) ⟨mem_univ _, h.1⟩ rfl h.2
  · set w : ℕ → ℝ × Configuration 𝒜 r s V := fun n => (0, (constPath M c A₀ hA).configuration 0 (z n).2.1) with hw
    have hw' : ∀ n, w n ∈ (univ ×ˢ O : Set (ℝ × Configuration 𝒜 r s V)) ∧ (w n).1 ∈ ({0} : Set ℝ) ∧
        M.IsPerturbedSolution c 0 N (w n).2 := fun n => by
      have h := (isSolutionInDomain_constPath_iff hP ℛ hD N (z n).1 (z n).2).1 (hz n).1
      exact ⟨⟨mem_univ _, h.1⟩, rfl, h.2⟩
    obtain ⟨φ, g, z₀, hφ, hg, hz₀O, -, hz₀sol, -, hconv⟩ := hC.exists_subseq_gauge_tendsto w hw'
    have hz₀sol' : M.IsPerturbedSolution c 0 N z₀.2 := hz₀sol
    obtain ⟨v₀, hv₀A, hv₀Φ⟩ := hGD.2.1 z₀.2 hz₀sol'.1
    choose u' hu'A hu'Φ using fun n => hGD.2.1 (M.applyGauge (g n) (w (φ n)).2)
      (hGA.isSmoothConfiguration_gaugeTransform (hg n) (isSmoothConfiguration_constPath_configuration hP ℛ (z (φ n)).2))
    refine ⟨φ, u', (0, v₀), hφ, ?_, rfl, ?_, ?_, fun n => ⟨g n, hg n, hu'A n, hu'Φ n⟩⟩
    · refine (isSolutionInDomain_constPath_iff hP ℛ hD N 0 v₀).2 ⟨(mem_sectionDomain_iff hP ℛ hD 0 v₀).1 ⟨z₀.2, hz₀O.2,
        fun a x hx => (hv₀A a hx).symm, fun a x hx => (hv₀Φ a hx).symm⟩, ?_⟩
      exact isPerturbedSolution_congr M c 0 N hz₀sol' (isSmoothConfiguration_constPath_configuration hP ℛ v₀) (fun a x hx => (hv₀A a hx).symm)
        (fun a x hx => (hv₀Φ a hx).symm)
    · have : (fun n => (z (φ n)).1) = fun _ => (0 : ℝ) := funext fun n => (hz (φ n)).2
      rw [this]; exact tendsto_const_nhds
    · intro a K k hK hKU ε hε
      refine eventually_jetNormSq_lt_of_tendstoSmoothLocally (isOpen_chartTarget a) hK hKU (hconv a).1 (hconv a).2 (fun n => (u' n).1 a - v₀.1 a)
        (fun n y hy => ?_) k hε
      have e1 := hu'A n a hy
      have e2 := hu'Φ n a hy
      have e3 := hv₀A a hy
      have e4 := hv₀Φ a hy
      simp only [DeformationPath.configuration, constPath] at e1 e2 e3 e4
      simp only [Pi.sub_apply]
      rw [← e1, ← e2, ← e3, ← e4]
      simp only [add_sub_add_left_eq_sub]
      rfl

end ConstantPathDegree
end MonopoleEquations
