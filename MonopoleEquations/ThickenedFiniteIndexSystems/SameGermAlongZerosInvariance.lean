import MonopoleEquations.ThickenedFiniteIndexSystems.SameGermAlongZerosBasic
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SameGermAlongZeros
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]
variable {𝒢 𝒢' : ParametrizedGaugeSystem X Y L L' G} {R R' : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0} {t t' : ℝ}

theorem toOrbitSpace_eq_iff_of_hasSameGermAlongZeros (h : 𝒢.HasSameGermAlongZeros R t 𝒢' R' t')
    (hq : ∀ z z', 𝒢.toOrbitSpace z = 𝒢.toOrbitSpace z' ↔ z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒢.action z.1 g z.2)
    (hq' : ∀ z z', 𝒢'.toOrbitSpace z = 𝒢'.toOrbitSpace z' ↔ z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒢'.action z.1 g z.2) (x y : X) :
    𝒢.toOrbitSpace (t, x) = 𝒢.toOrbitSpace (t, y) ↔ 𝒢'.toOrbitSpace (t', x) = 𝒢'.toOrbitSpace (t', y) := by
  rw [hq, hq']
  simp only [h.action_eq, true_and]

def orbitSpaceMap (𝒢 : ParametrizedGaugeSystem X Y L L' G) (𝒢' : ParametrizedGaugeSystem X Y L L' G) (t' : ℝ) (q : 𝒢.OrbitSpace) : 𝒢'.OrbitSpace :=
  𝒢'.toOrbitSpace (t', (Function.surjInv (f := 𝒢.toOrbitSpace) (fun q => Quot.exists_rep q) q).2)

theorem orbitSpaceMap_toOrbitSpace (h : 𝒢.HasSameGermAlongZeros R t 𝒢' R' t')
    (hq : ∀ z z', 𝒢.toOrbitSpace z = 𝒢.toOrbitSpace z' ↔ z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒢.action z.1 g z.2)
    (hq' : ∀ z z', 𝒢'.toOrbitSpace z = 𝒢'.toOrbitSpace z' ↔ z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒢'.action z.1 g z.2) (x : X) :
    orbitSpaceMap 𝒢 𝒢' t' (𝒢.toOrbitSpace (t, x)) = 𝒢'.toOrbitSpace (t', x) := by
  unfold orbitSpaceMap
  set z := Function.surjInv (f := 𝒢.toOrbitSpace) (fun q => Quot.exists_rep q) (𝒢.toOrbitSpace (t, x)) with hz
  have hzq : 𝒢.toOrbitSpace z = 𝒢.toOrbitSpace (t, x) := Function.surjInv_eq (f := 𝒢.toOrbitSpace) _ _
  obtain ⟨h1, -⟩ := (hq _ _).1 hzq
  have hz' : z = (t, z.2) := Prod.ext h1.symm rfl
  rw [hz'] at hzq
  exact ((toOrbitSpace_eq_iff_of_hasSameGermAlongZeros h hq hq' x z.2).1 hzq.symm).symm

theorem bijOn_orbitSpaceMap_orbitZeroSetOn (h : 𝒢.HasSameGermAlongZeros R t 𝒢' R' t')
    (hq : ∀ z z', 𝒢.toOrbitSpace z = 𝒢.toOrbitSpace z' ↔ z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒢.action z.1 g z.2)
    (hq' : ∀ z z', 𝒢'.toOrbitSpace z = 𝒢'.toOrbitSpace z' ↔ z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒢'.action z.1 g z.2) :
    BijOn (orbitSpaceMap 𝒢 𝒢' t') (𝒢.orbitZeroSetOn {t}) (𝒢'.orbitZeroSetOn {t'}) := by
  refine ⟨fun q hq0 => ?_, fun q1 h1 q2 h2 he => ?_, fun q hq0 => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_orbitZeroSetOn_iff.1 hq0
    rw [orbitSpaceMap_toOrbitSpace h hq hq' x]
    exact mem_orbitZeroSetOn_iff.2 ⟨x, mem_zeroSet_of_hasSameGermAlongZeros h x hx, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := mem_orbitZeroSetOn_iff.1 h1
    obtain ⟨y, hy, rfl⟩ := mem_orbitZeroSetOn_iff.1 h2
    rw [orbitSpaceMap_toOrbitSpace h hq hq' x, orbitSpaceMap_toOrbitSpace h hq hq' y] at he
    exact (toOrbitSpace_eq_iff_of_hasSameGermAlongZeros h hq hq' x y).2 he
  · obtain ⟨x, hx, rfl⟩ := mem_orbitZeroSetOn_iff.1 hq0
    have hx' := mem_zeroSet_of_hasSameGermAlongZeros (hasSameGermAlongZeros_symm h) x hx
    exact ⟨𝒢.toOrbitSpace (t, x), mem_orbitZeroSetOn_iff.2 ⟨x, hx', rfl⟩, orbitSpaceMap_toOrbitSpace h hq hq' x⟩

theorem isRegularAt_and_signedZeroCount_eq (h : 𝒢.HasSameGermAlongZeros R t 𝒢' R' t')
    (hq : ∀ z z', 𝒢.toOrbitSpace z = 𝒢.toOrbitSpace z' ↔ z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒢.action z.1 g z.2)
    (hq' : ∀ z z', 𝒢'.toOrbitSpace z = 𝒢'.toOrbitSpace z' ↔ z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒢'.action z.1 g z.2)
    (hr : 𝒢.IsRegularAt t) : 𝒢'.IsRegularAt t' ∧ 𝒢'.signedZeroCount R' t' = 𝒢.signedZeroCount R t := by
  have hb := bijOn_orbitSpaceMap_orbitZeroSetOn h hq hq'
  refine ⟨⟨hb.image_eq ▸ hr.1.image _, fun x hx => ?_⟩, ?_⟩
  · have hx' := mem_zeroSet_of_hasSameGermAlongZeros (hasSameGermAlongZeros_symm h) x hx
    rw [← (linearizedEquation_eq_and_deformationOperator_eq h x hx').1]
    exact hr.2 x hx'
  · symm
    unfold ParametrizedGaugeSystem.signedZeroCount
    refine finsum_mem_eq_of_bijOn _ hb fun q hq0 => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := mem_orbitZeroSetOn_iff.1 hq0
    rw [orbitSpaceMap_toOrbitSpace h hq hq' x₀]
    classical
    refine if_congr ⟨fun H x hx hπ => ?_, fun H x hx hπ => ?_⟩ rfl rfl
    · have hx' := mem_zeroSet_of_hasSameGermAlongZeros (hasSameGermAlongZeros_symm h) x hx
      have := H x hx' ((toOrbitSpace_eq_iff_of_hasSameGermAlongZeros h hq hq' x x₀).2 hπ)
      rwa [← h.orientation_eq, ← (linearizedEquation_eq_and_deformationOperator_eq h x hx').2]
    · have hx' := mem_zeroSet_of_hasSameGermAlongZeros h x hx
      have := H x hx' ((toOrbitSpace_eq_iff_of_hasSameGermAlongZeros h hq hq' x x₀).1 hπ)
      rwa [h.orientation_eq, (linearizedEquation_eq_and_deformationOperator_eq h x hx).2]

theorem exists_isCompact_lift_of_hasSameGermAlongZeros (h : 𝒢.HasSameGermAlongZeros R t 𝒢' R' t')
    (hK : ∃ K : Set (ℝ × X), IsCompact K ∧ K ⊆ 𝒢.zeroSetOn {t} ∧
      ∀ z ∈ 𝒢.zeroSetOn {t}, ∃ g, (z.1, 𝒢.action z.1 g z.2) ∈ K) :
    ∃ K : Set (ℝ × X), IsCompact K ∧ K ⊆ 𝒢'.zeroSetOn {t'} ∧
      ∀ z ∈ 𝒢'.zeroSetOn {t'}, ∃ g, (z.1, 𝒢'.action z.1 g z.2) ∈ K := by
  obtain ⟨K, hK, hKs, hKa⟩ := hK
  refine ⟨(fun z : ℝ × X => (t', z.2)) '' K, hK.image (by fun_prop), ?_, ?_⟩
  · rintro _ ⟨⟨s, x⟩, hz, rfl⟩
    obtain ⟨hZ, hs⟩ := hKs hz
    have hs' : s = t := hs
    rw [hs'] at hZ
    exact ⟨mem_zeroSet_of_hasSameGermAlongZeros h x hZ, rfl⟩
  · rintro ⟨s, x⟩ ⟨hZ, hs⟩
    have hs' : s = t' := hs
    subst hs'
    have hx := mem_zeroSet_of_hasSameGermAlongZeros (hasSameGermAlongZeros_symm h) x hZ
    obtain ⟨g, hg⟩ := hKa (t, x) ⟨hx, rfl⟩
    refine ⟨g, _, hg, ?_⟩
    show (s, 𝒢.action t g x) = (s, 𝒢'.action s g x)
    rw [h.action_eq]

end SameGermAlongZeros

open SameGermAlongZeros in
theorem sameGermAlongZerosInvariance [Fact OrbitMapOpenSeparated] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility] : SameGermAlongZerosInvariance := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hv R t
  refine ⟨hasSameGermAlongZeros_refl 𝒢 hv R t, fun O hO hZ => hasSameGermAlongZeros_restrictDomain 𝒢 hv R t O hO hZ,
    fun 𝒢' R' t' hv' h => ⟨hasSameGermAlongZeros_symm h, fun x => ⟨mem_zeroSet_of_hasSameGermAlongZeros h x, mem_zeroSet_of_hasSameGermAlongZeros (hasSameGermAlongZeros_symm h) x⟩,
      fun 𝒢'' R'' t'' h' => hasSameGermAlongZeros_trans h h', fun hr => ?_, fun hc => ?_, fun n hd => ?_⟩⟩
  · exact isRegularAt_and_signedZeroCount_eq h ((Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hv).2.2.1
      ((Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢' hv').2.2.1 hr
  · have hw := ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hv).1
    have hw' := ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢' hv').1
    exact ((Fact.out : OrbitZeroSetCompactIffCompactLift) X Y L L' G 𝒢' hw' {t'} isCompact_singleton).1.2
      (exists_isCompact_lift_of_hasSameGermAlongZeros h (((Fact.out : OrbitZeroSetCompactIffCompactLift) X Y L L' G 𝒢 hw {t} isCompact_singleton).1.1 hc))
  · obtain ⟨𝒢'', R'', hg, hm, rest⟩ := hd
    exact ⟨𝒢'', R'', hg, hasSameGermAlongZeros_trans (hasSameGermAlongZeros_symm h) hm, rest⟩

instance instFactSameGermAlongZerosInvariance [Fact OrbitMapOpenSeparated] [Fact OrbitZeroSetCompactIffCompactLift] [Fact OperationsPreserveAdmissibility] :
    Fact SameGermAlongZerosInvariance := ⟨sameGermAlongZerosInvariance⟩

end MonopoleEquations
