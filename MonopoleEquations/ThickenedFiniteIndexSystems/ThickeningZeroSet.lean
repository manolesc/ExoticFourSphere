import MonopoleEquations.ThickenedFiniteIndexSystems.EquivariantKernelSection
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem EquivariantKernelBundle

namespace ThickeningZeroSet
variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  (Θ : EquivariantKernelBundle X Y G Λ H) (𝒢 : ParametrizedGaugeSystem X Y L L' G)

def forgetThickening : (Θ.toGaugeSystem 𝒢).OrbitSpace → 𝒢.OrbitSpace :=
  Quot.lift (fun w : ℝ × X × Λ => 𝒢.toOrbitSpace (w.1, w.2.1)) (by
    rintro ⟨t, x, ξ⟩ ⟨t', x', ξ'⟩ ⟨h, g, hg⟩
    simp only at h hg ⊢
    subst h
    have h1 : x' = 𝒢.action t' g x := congrArg Prod.fst hg
    subst h1
    exact Quot.sound ⟨rfl, g, rfl⟩)

theorem forgetThickening_toOrbitSpace (w : ℝ × X × Λ) : forgetThickening Θ 𝒢 ((Θ.toGaugeSystem 𝒢).toOrbitSpace w) = 𝒢.toOrbitSpace (w.1, w.2.1) := rfl

theorem continuous_forgetThickening : Continuous (forgetThickening Θ 𝒢) := by
  refine continuous_quot_lift _ ?_
  have hπ : Continuous 𝒢.toOrbitSpace := continuous_quot_mk
  exact hπ.comp (by fun_prop)

theorem thickening_fieldEquation_zero_right (a : ℝ) (x : X) :
    Θ.fieldEquation 𝒢 a (x, 0) = (𝒢.fieldEquation a x, 0) := by
  simp [EquivariantKernelBundle.fieldEquation]

end ThickeningZeroSet
open ThickeningZeroSet

theorem thickenedModelZerosCorrespond_of_signedZeroCount [Fact ThickeningIsAdmissible] [Fact OrbitMapOpenSeparated] [Fact SignedZeroCountOfThickening] : ThickenedModelZerosCorrespond := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 h𝒢 Λ H _ _ _ _ _ _ Θ r hΘ R hR D W K cen ψ fr hK
  have hEV := ((Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ).1
  have hQ := (Fact.out : OrbitMapOpenSeparated) (X × Λ) (Y × H) L L' G (Θ.toGaugeSystem 𝒢) hEV
  have hC := ((Fact.out : SignedZeroCountOfThickening) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ R hR D W K cen ψ fr hK).1
  have hZ : ∀ a x, (a, x, (0 : Λ)) ∈ (Θ.toGaugeSystem 𝒢).zeroSet → (a, x) ∈ 𝒢.zeroSet := by
    intro a x hx
    refine ⟨hΘ.domain_subset hx.1.1, ?_⟩
    have h := hx.2
    change Θ.fieldEquation 𝒢 a (x, 0) = 0 at h
    rw [thickening_fieldEquation_zero_right] at h
    exact congrArg Prod.fst h
  have hzer : ∀ (a : ℝ) (y : (Θ.toGaugeSystem 𝒢).orbitZeroSet), y ∈ K.sliceZeros a ↔
      ∃ x, (a, x, (0 : Λ)) ∈ (Θ.toGaugeSystem 𝒢).zeroSet ∧ y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, x, 0) := by
    intro a y
    constructor
    · rintro ⟨hta, hs⟩
      obtain ⟨w, hw, hwy⟩ := y.2
      have ht : K.time y = w.1 := hK.time_eq y w hwy.symm
      have hn := hC y w hw hwy.symm
      rw [hs, norm_zero] at hn
      have hξ : w.2.2 = 0 := by
        by_contra hne
        have := hΘ.innerProduct_self_pos w.1 w.2.2 hne
        nlinarith
      obtain ⟨t, x, ξ⟩ := w
      simp only at ht hξ
      subst hξ
      have hta' : t = a := ht.symm.trans hta
      subst hta'
      exact ⟨x, hw, hwy.symm⟩
    · rintro ⟨x, hx, hy⟩
      refine ⟨hK.time_eq y _ hy, ?_⟩
      have hn := hC y _ hx hy
      simpa using hn
  refine ⟨?_, fun a => ⟨hzer a, hZ a, ?_⟩⟩
  · have hT : T2Space ((Θ.toGaugeSystem 𝒢).toOrbitSpace '' (Θ.toGaugeSystem 𝒢).domain) := hQ.2.2.2.1
    have hsub : (Θ.toGaugeSystem 𝒢).orbitZeroSet ⊆ (Θ.toGaugeSystem 𝒢).toOrbitSpace '' (Θ.toGaugeSystem 𝒢).domain := image_mono fun w hw => hw.1
    exact (Topology.IsEmbedding.inclusion hsub).t2Space
  · intro hΩ hc
    have himg : 𝒢.orbitZeroSetOn {a} =
        (fun y : (Θ.toGaugeSystem 𝒢).orbitZeroSet => forgetThickening Θ 𝒢 y.1) '' K.sliceZeros a := by
      ext q
      constructor
      · rintro ⟨⟨t, x⟩, ⟨hz, ht⟩, rfl⟩
        have ht' : t = a := ht
        subst ht'
        have hw : (t, x, (0 : Λ)) ∈ (Θ.toGaugeSystem 𝒢).zeroSet := by
          refine ⟨hΩ x hz, ?_⟩
          change Θ.fieldEquation 𝒢 t (x, 0) = 0
          rw [thickening_fieldEquation_zero_right, show 𝒢.fieldEquation t x = 0 from hz.2]
          rfl
        exact ⟨⟨(Θ.toGaugeSystem 𝒢).toOrbitSpace (t, x, 0), _, hw, rfl⟩, (hzer t _).2 ⟨x, hw, rfl⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨x, hx, hyx⟩ := (hzer a y).1 hy
        refine ⟨(a, x), ⟨hZ a x hx, rfl⟩, ?_⟩
        simp only [hyx, forgetThickening_toOrbitSpace]
    rw [himg]
    exact hc.image ((continuous_forgetThickening Θ 𝒢).comp continuous_subtype_val)

instance instFactThickenedModelZerosCorrespond [Fact ThickeningIsAdmissible] [Fact OrbitMapOpenSeparated]
    [Fact SignedZeroCountOfThickening] : Fact ThickenedModelZerosCorrespond := ⟨thickenedModelZerosCorrespond_of_signedZeroCount⟩

end MonopoleEquations
