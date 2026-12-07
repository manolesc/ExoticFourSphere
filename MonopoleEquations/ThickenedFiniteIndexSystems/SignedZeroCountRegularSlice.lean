import MonopoleEquations.ThickenedFiniteIndexSystems.DeformationOperatorInvertibleSign
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SignedZeroCount
open ParametrizedGaugeSystem EquivariantKernelBundle

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H]
  {𝒢 : ParametrizedGaugeSystem X Y L L' G} {Θ : EquivariantKernelBundle X Y G Λ H} {r : ℕ} {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}
  {D : Set (ℝ × X × Λ)} {W : ℝ × X × Λ → Set (ℝ × X × Λ)} {K : FibredBundleSection r (Θ.toGaugeSystem 𝒢).orbitZeroSet}
  {cen : K.chartIndexType → ℝ × X × Λ} {ψ : K.chartIndexType → ℝ × RealCoordinateSpace r → X × Λ} {fr : K.chartIndexType → ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ}


theorem surjective_linearizedEquation_of_isInvertible {t : ℝ} {x : X} (hT : (𝒢.deformationOperator t x).IsInvertible) :
    Function.Surjective (𝒢.linearizedEquation t x) := fun y => by
  obtain ⟨w, hw⟩ := hT.surjective (y, 0)
  exact ⟨w, congrArg Prod.fst hw⟩

theorem sign_sliceDetFDeriv_eq_relativeSign_of_isInvertible [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact ConstantReferenceSignProperties] [Fact ThickenedReferenceOperatorProperties] [Fact OrbitDirectionsEquivariant]
    [Fact IndexCalculus] [Fact IndexStability] [Fact ApproximableIsClosedIdeal] [Fact OrbitMapOpenSeparated] [Fact RelativeSignCalculus]
    (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hR : 𝒢.InvariantOrientation 0 R) (hK : Θ.IsThickenedModel 𝒢 R D W K cen ψ fr)
    {a : ℝ} {x : X} (hO : (a, x) ∈ Θ.domain) (hT : (𝒢.deformationOperator a x).IsInvertible) (y : (Θ.toGaugeSystem 𝒢).orbitZeroSet)
    (hy : y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, (x, 0))) :
    K.time y = a ∧ K.localSection (K.chartIndexAt y) y = 0 ∧ K.sliceDetFDeriv (K.chartIndexAt y) y ≠ 0 ∧
      (SignType.sign (K.sliceDetFDeriv (K.chartIndexAt y) y) : ℤ) = relativeSign (R a) ((𝒢.deformationOperator a x).prod 0) := by
  have hE := (Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have hq := ((Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ (Θ.toGaugeSystem 𝒢) hE.1).2.2.1
  have ht : K.time y = a := hK.time_eq y _ hy
  have hs0 : K.localSection (K.chartIndexAt y) y = 0 := by
    have h1 := norm_localSection_sq_eq_innerProduct h𝒢 hΘ hK y _ hy
    simp only [map_zero] at h1
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
  refine ⟨ht, hs0, ?_⟩
  have hy' : y ∈ (K.chart (K.chartIndexAt y)).source := (K.exists_mem_chart_source y).choose_spec
  set i := K.chartIndexAt y
  set v := K.chart i y
  have hv : v ∈ (K.chart i).target := (K.chart i).map_source hy'
  have hsy : (K.chart i).symm v = y := (K.chart i).left_inv hy'
  have hs := hK.frame_localSection_eq i v hv
  rw [hsy, hs0, map_zero] at hs
  have h0 : (ψ i v).2 = 0 := hs.symm
  have hsym := hK.chart_symm_eq i v hv
  rw [hsy, hy] at hsym
  obtain ⟨h1, g, hg⟩ := (hq (a, (x, 0)) (v.1, ψ i v)).1 hsym
  have hx : (ψ i v).1 = 𝒢.action a g x := congrArg Prod.fst hg
  have hP := fieldEquation_eq_zero_and_sign_sliceDetFDeriv_eq_relativeSign h𝒢 hΘ hR hK i hv h0
  rw [hsy, hx] at hP
  dsimp only at h1
  rw [h1] at hP
  have hG := isInvertible_deformationOperator_action_and_relativeSign_eq h𝒢 hR (hΘ.domain_subset hO) hT g
  refine ⟨hP.2.1.2 hG.1, ?_⟩
  rw [hP.2.2 hG.1, hG.2]

theorem isRegularSlice_and_signedZeroCount_eq_sum_relativeSign [Fact ThickeningIsAdmissible] [Fact OrthonormalFrameProperties] [Fact ConstantReferenceSignProperties] [Fact ThickenedReferenceOperatorProperties] [Fact OrbitDirectionsEquivariant]
    [Fact IndexCalculus] [Fact IndexStability] [Fact ApproximableIsClosedIdeal] [Fact OrbitMapOpenSeparated] [Fact RelativeSignCalculus]
    (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hR : 𝒢.InvariantOrientation 0 R) (hK : Θ.IsThickenedModel 𝒢 R D W K cen ψ fr)
    (a : ℝ) (S : Finset X) (hS : ∀ x ∈ S, (a, x) ∈ Θ.domain ∧ 𝒢.fieldEquation a x = 0 ∧ (𝒢.deformationOperator a x).IsInvertible)
    (hS2 : ∀ x ∈ S, ∀ x' ∈ S, ∀ g, x' = 𝒢.action a g x → x' = x)
    (hS3 : ∀ x, (a, x) ∈ Θ.domain → 𝒢.fieldEquation a x = 0 → ∃ g, 𝒢.action a g x ∈ S) :
    K.IsRegularSlice a ∧ K.signedZeroCount a = ∑ x ∈ S, relativeSign (R a) ((𝒢.deformationOperator a x).prod 0) := by
  have hE := (Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have hq := ((Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ (Θ.toGaugeSystem 𝒢) hE.1).2.2.1
  have hmemZ : ∀ x ∈ S, (a, (x, (0 : Λ))) ∈ (Θ.toGaugeSystem 𝒢).zeroSet := fun x hx => by
    obtain ⟨hO, hF, hT⟩ := hS x hx
    refine ⟨hE.2.2.1 a x hO (surjective_linearizedEquation_of_isInvertible hT), ?_⟩
    show Θ.fieldEquation 𝒢 a (x, 0) = 0
    simp [EquivariantKernelBundle.fieldEquation, hF]
  let gq : S → (Θ.toGaugeSystem 𝒢).orbitZeroSet := fun x =>
    ⟨(Θ.toGaugeSystem 𝒢).toOrbitSpace (a, (x.1, 0)), ⟨_, hmemZ x.1 x.2, rfl⟩⟩
  have hkey : ∀ x : S, K.time (gq x) = a ∧ K.localSection (K.chartIndexAt (gq x)) (gq x) = 0 ∧
      K.sliceDetFDeriv (K.chartIndexAt (gq x)) (gq x) ≠ 0 ∧
      (SignType.sign (K.sliceDetFDeriv (K.chartIndexAt (gq x)) (gq x)) : ℤ) = relativeSign (R a) ((𝒢.deformationOperator a x.1).prod 0) :=
    fun x => sign_sliceDetFDeriv_eq_relativeSign_of_isInvertible h𝒢 hΘ hR hK (hS x.1 x.2).1 (hS x.1 x.2).2.2 (gq x) rfl
  have hinj : Function.Injective gq := by
    intro x x' h
    have h1 : (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, (x.1, 0)) = (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, (x'.1, 0)) := congrArg Subtype.val h
    obtain ⟨-, g, hg⟩ := (hq _ _).1 h1
    exact (Subtype.ext (hS2 x.1 x.2 x'.1 x'.2 g (congrArg Prod.fst hg))).symm
  have hrange : Set.range gq = K.sliceZeros a := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(hkey x).1, (hkey x).2.1⟩
    · rintro ⟨ht, hs⟩
      obtain ⟨w, hw, hwy⟩ := y.2
      have h1 := norm_localSection_sq_eq_innerProduct h𝒢 hΘ hK y w hwy.symm
      rw [hs, norm_zero] at h1
      have hw0 : w.2.2 = 0 := by
        by_contra hne
        have h3 := hΘ.innerProduct_self_pos w.1 _ hne
        rw [← h1] at h3
        norm_num at h3
      have hwt : w.1 = a := (hK.time_eq y w hwy.symm).symm.trans ht
      have hF : 𝒢.fieldEquation a w.2.1 = 0 := by
        have h2 := congrArg Prod.fst hw.2
        rw [← hwt]
        simpa [EquivariantKernelBundle.toGaugeSystem, EquivariantKernelBundle.fieldEquation, hw0] using h2
      have hO : (a, w.2.1) ∈ Θ.domain := hwt ▸ hw.1.1
      obtain ⟨g, hg⟩ := hS3 w.2.1 hO hF
      refine ⟨⟨_, hg⟩, Subtype.ext ?_⟩
      show (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, (𝒢.action a g w.2.1, 0)) = y.1
      rw [← hwy]
      refine ((hq _ _).2 ⟨hwt.symm, g, Prod.ext ?_ ?_⟩).symm
      · show 𝒢.action a g w.2.1 = 𝒢.action w.1 g w.2.1
        rw [hwt]
      · show (0 : Λ) = Θ.extensionAction g w.2.2
        rw [hw0, map_zero]
  refine ⟨⟨hrange ▸ Set.finite_range gq, fun y hy => ?_⟩, ?_⟩
  · rw [← hrange] at hy
    obtain ⟨x, rfl⟩ := hy
    exact (hkey x).2.2.1
  · unfold FibredBundleSection.signedZeroCount
    rw [← hrange, finsum_mem_range hinj, finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun x _ => (hkey x).2.2.2

end SignedZeroCount
end MonopoleEquations
