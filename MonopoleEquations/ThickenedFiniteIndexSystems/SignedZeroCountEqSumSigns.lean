import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem

namespace DeformationOperatorEquivariance

section
variable {E F E' F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']

theorem isFiniteRankLimit_conjugate [Fact ApproximableIsClosedIdeal] (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) :
    IsFiniteRankLimit (conjugate a b K) := by
  have h1 : IsFiniteRankLimit (K ∘L (a.symm : E' →L[ℝ] E)) :=
    ((Fact.out : ApproximableIsClosedIdeal) E' E F).2.2.2.2.2.1 K _ h
  exact ((Fact.out : ApproximableIsClosedIdeal) E' F F').2.2.2.2.1 _ (b : F →L[ℝ] F') h1

theorem isFiniteRankLimit_sub [Fact ApproximableIsClosedIdeal] {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K - K') := by
  have hI := (Fact.out : ApproximableIsClosedIdeal) E F F
  have h2 : IsFiniteRankLimit ((-1 : ℝ) • K') := hI.2.2.1 _ _ h'
  have h3 := hI.2.1 _ _ h h2
  have e : K + (-1 : ℝ) • K' = K - K' := by simp [sub_eq_add_neg]
  rwa [e] at h3

theorem conjugate_sub_conjugate (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (S T : E →L[ℝ] F) :
    conjugate a b T - conjugate a b S = conjugate a b (T - S) := by
  ext v; simp [conjugate]

theorem isInvertible_conjugate (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') {S : E →L[ℝ] F} (h : S.IsInvertible) :
    (conjugate a b S).IsInvertible := by
  obtain ⟨M, rfl⟩ := h
  exact ⟨(a.symm.trans M).trans b, by ext v; simp [conjugate]⟩

theorem isInvertible_of_surjective_of_isFiniteRankLimit_sub [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] {S T : E →L[ℝ] F}
    (hS : S.IsInvertible) (hc : IsFiniteRankLimit (T - S)) (hT : Function.Surjective T) : T.IsInvertible := by
  have hA := (Fact.out : IndexCalculus) E F S
  obtain ⟨hF, hi⟩ := hA.1 hS
  have hK : IsCompactOperator (T - S : E →L[ℝ] F) :=
    ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.1 _ hc
  have hB := ((Fact.out : IndexStability) E F S hF).2.1 _ hK
  have e : S + (T - S) = T := by abel
  rw [e] at hB
  refine ((Fact.out : IndexCalculus) E F T).2.1 hB.1 (hB.2.trans hi) (Or.inr ?_)
  exact LinearMap.range_eq_top.2 hT

theorem relativeSign_eq_one_or_neg_one (S T : E →L[ℝ] F) : relativeSign S T = 1 ∨ relativeSign S T = -1 := by
  unfold relativeSign compactPerturbationSign
  split_ifs <;> simp

theorem conjugate_prod_zero (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (T : E →L[ℝ] F) (r : ℕ) :
    (conjugate a b T).prod (0 : E' →L[ℝ] RealCoordinateSpace r) =
      conjugate a (b.prodCongr (.refl ℝ (RealCoordinateSpace r))) (T.prod (0 : E →L[ℝ] RealCoordinateSpace r)) := by
  ext v <;> simp [conjugate]

end

section
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  {𝒢 : ParametrizedGaugeSystem X Y L L' G}

theorem deformationOperator_action [Fact OrbitDirectionsEquivariant] (hv : 𝒢.IsAdmissible) {t : ℝ} {x : X} (hx : (t, x) ∈ 𝒢.domain) (g : G) :
    𝒢.deformationOperator t (𝒢.action t g x) = conjugate (𝒢.configurationAction g) ((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)) (𝒢.deformationOperator t x) :=
  (((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hv).2.2.2.2 t x hx).2 g |>.2

theorem linearizedEquation_action_apply [Fact OrbitDirectionsEquivariant] (hv : 𝒢.IsAdmissible) {t : ℝ} {x : X} (hx : (t, x) ∈ 𝒢.domain) (g : G) (v : X) :
    𝒢.linearizedEquation t (𝒢.action t g x) (𝒢.configurationAction g v) = 𝒢.equationAction g (𝒢.linearizedEquation t x v) := by
  have h := congrArg (fun A => (A (𝒢.configurationAction g v)).1) (deformationOperator_action hv hx g)
  simpa [ParametrizedGaugeSystem.deformationOperator, conjugate] using h

theorem surjective_linearizedEquation_action [Fact OrbitDirectionsEquivariant] (hv : 𝒢.IsAdmissible) {t : ℝ} {x : X} (hx : (t, x) ∈ 𝒢.domain) (g : G)
    (hs : Function.Surjective (𝒢.linearizedEquation t x)) : Function.Surjective (𝒢.linearizedEquation t (𝒢.action t g x)) := by
  intro y
  obtain ⟨u, hu⟩ := hs ((𝒢.equationAction g).symm y)
  exact ⟨𝒢.configurationAction g u, by rw [linearizedEquation_action_apply hv hx, hu]; simp⟩

theorem surjective_deformationOperator_prod_zero [Fact OrbitDirectionsEquivariant] (hv : 𝒢.IsAdmissible) {t : ℝ} {x : X} (hz : (t, x) ∈ 𝒢.zeroSet)
    (hs : Function.Surjective (𝒢.linearizedEquation t x)) :
    Function.Surjective ((𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace 0)) := by
  rintro ⟨⟨y, l⟩, w⟩
  obtain ⟨u, hu⟩ := hs y
  obtain ⟨M, hM⟩ := hv.isInvertible_gaugeFixing_comp_infinitesimalAction t x hz.1
  have hd : 𝒢.linearizedEquation t x ∘L 𝒢.infinitesimalAction t x = 0 :=
    ((((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hv).2.2.2.2 t x hz.1).1 hz.2)
  set ξ := M.symm (l - 𝒢.gaugeFixing t x u) with hξ
  have h1 : 𝒢.gaugeFixing t x (𝒢.infinitesimalAction t x ξ) = l - 𝒢.gaugeFixing t x u := by
    have : (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x) ξ = M ξ := by rw [← hM]; rfl
    simpa [hξ] using this
  have h2 : 𝒢.linearizedEquation t x (𝒢.infinitesimalAction t x ξ) = 0 := by
    have := congrArg (fun A => A ξ) hd
    simpa using this
  refine ⟨u + 𝒢.infinitesimalAction t x ξ, ?_⟩
  have hw : (0 : RealCoordinateSpace 0) = w := Subsingleton.elim _ _
  simp [ParametrizedGaugeSystem.deformationOperator, map_add, h1, h2, hu, hw]

theorem isInvertible_deformationOperator_prod_zero [Fact OrbitDirectionsEquivariant] [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] (hv : 𝒢.IsAdmissible)
    {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0} (ho : 𝒢.InvariantOrientation 0 R) {t : ℝ} {x : X} (hz : (t, x) ∈ 𝒢.zeroSet)
    (hs : Function.Surjective (𝒢.linearizedEquation t x)) : ((𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace 0)).IsInvertible := by
  obtain ⟨h1, h2⟩ := ho.isInvertible_and_isFiniteRankLimit_sub t x hz.1
  exact isInvertible_of_surjective_of_isFiniteRankLimit_sub h1 h2 (surjective_deformationOperator_prod_zero hv hz hs)

theorem relativeSign_deformationOperator_action [Fact OrbitDirectionsEquivariant] [Fact ApproximableIsClosedIdeal] [Fact RelativeSignCalculus] (hv : 𝒢.IsAdmissible)
    {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0} (ho : 𝒢.InvariantOrientation 0 R) {t : ℝ} {x : X} (hx : (t, x) ∈ 𝒢.domain) (g : G)
    (hU : ((𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace 0)).IsInvertible) :
    relativeSign (R t) ((𝒢.deformationOperator t (𝒢.action t g x)).prod 0) = relativeSign (R t) ((𝒢.deformationOperator t x).prod 0) := by
  obtain ⟨hS, hUS⟩ := ho.isInvertible_and_isFiniteRankLimit_sub t x hx
  obtain ⟨-, hWS⟩ := ho.isInvertible_and_isFiniteRankLimit_sub t (𝒢.action t g x) (hv.act_mem_domain t x g hx)
  have hgauge := ho.relativeSign_conjugate_eq_one t x g hx
  have eW : (𝒢.deformationOperator t (𝒢.action t g x)).prod (0 : X →L[ℝ] RealCoordinateSpace 0) =
      conjugate (𝒢.configurationAction g) (((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)).prodCongr (.refl ℝ (RealCoordinateSpace 0)))
        ((𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace 0)) := by
    rw [deformationOperator_action hv hx g, conjugate_prod_zero]
  rw [eW] at hWS ⊢
  set a := 𝒢.configurationAction g
  set b := ((𝒢.equationAction g).prodCongr (𝒢.gaugeFixingAction g)).prodCongr (.refl ℝ (RealCoordinateSpace 0))
  set U := (𝒢.deformationOperator t x).prod (0 : X →L[ℝ] RealCoordinateSpace 0)
  have hS' : (conjugate a b (R t)).IsInvertible := isInvertible_conjugate a b hS
  have hW : (conjugate a b U).IsInvertible := isInvertible_conjugate a b hU
  have hc : IsFiniteRankLimit (conjugate a b (R t) - R t) := by
    have h := isFiniteRankLimit_sub hWS (isFiniteRankLimit_conjugate a b hUS)
    rw [← conjugate_sub_conjugate] at h
    have e : conjugate a b U - R t - (conjugate a b U - conjugate a b (R t)) = conjugate a b (R t) - R t := by abel
    rwa [e] at h
  have hR := (Fact.out : RelativeSignCalculus) X ((Y × L') × RealCoordinateSpace 0)
  have h1 := (hR.2.1 (R t) (conjugate a b (R t)) (conjugate a b U) hS hS' hW hc hWS).1
  have h2 := (hR.2.2 (R t) U hS hU hUS).2.1 X ((Y × L') × RealCoordinateSpace 0) a b
  rw [h1, hgauge, h2, one_mul]

end
end DeformationOperatorEquivariance

open DeformationOperatorEquivariance in
theorem signedZeroCountEqSumSigns_holds [Fact OrbitDirectionsEquivariant] [Fact OrbitMapOpenSeparated] [Fact RelativeSignCalculus] [Fact IndexCalculus] [Fact IndexStability]
    [Fact ApproximableIsClosedIdeal] : SignedZeroCountEqSumSigns := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 R hg t
  have hv := hg.isAdmissible
  have ho := hg.invariantOrientation
  refine ⟨fun x g hz hs => ⟨isInvertible_deformationOperator_prod_zero hv ho hz hs, relativeSign_deformationOperator_action hv ho hz.1 g (isInvertible_deformationOperator_prod_zero hv ho hz hs)⟩, ?_⟩
  intro n x hx hinj hcov
  have hQ := ((Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hv).2.2.1
  have hsurj : ∀ y, (t, y) ∈ 𝒢.zeroSet → Function.Surjective (𝒢.linearizedEquation t y) := by
    intro y hy
    obtain ⟨i, g, rfl⟩ := hcov y hy
    exact surjective_linearizedEquation_action hv (hx i).1.1 g (hx i).2
  set f : Fin n → 𝒢.OrbitSpace := fun i => 𝒢.toOrbitSpace (t, x i) with hf
  have hrange : 𝒢.orbitZeroSetOn {t} = range f := by
    ext q
    constructor
    · rintro ⟨⟨s, y⟩, ⟨hz, hs⟩, rfl⟩
      obtain rfl : s = t := hs
      obtain ⟨i, g, rfl⟩ := hcov y hz
      exact ⟨i, (hQ _ _).2 ⟨rfl, g, rfl⟩⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(t, x i), ⟨(hx i).1, rfl⟩, rfl⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    obtain ⟨-, g, hg'⟩ := (hQ _ _).1 hij
    exact hinj i j g hg'
  refine ⟨⟨by rw [hrange]; exact finite_range f, hsurj⟩, ?_⟩
  unfold ParametrizedGaugeSystem.signedZeroCount
  rw [hrange, finsum_mem_range hfinj, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hU := isInvertible_deformationOperator_prod_zero hv ho (hx i).1 (hx i).2
  rcases relativeSign_eq_one_or_neg_one (R t) ((𝒢.deformationOperator t (x i)).prod 0) with h | h
  · rw [h, if_pos]
    intro y hy hq
    obtain ⟨-, g, rfl⟩ := (hQ _ _).1 hq.symm
    rw [relativeSign_deformationOperator_action hv ho (hx i).1.1 g hU, h]
  · rw [h, if_neg]
    intro hall
    have := hall (x i) (hx i).1 rfl
    omega

instance instFactSignedZeroCountEqSumSigns
    [Fact OrbitDirectionsEquivariant] [Fact OrbitMapOpenSeparated] [Fact RelativeSignCalculus] [Fact IndexCalculus] [Fact IndexStability]
    [Fact ApproximableIsClosedIdeal] : Fact SignedZeroCountEqSumSigns := ⟨signedZeroCountEqSumSigns_holds⟩

end MonopoleEquations
