import MonopoleEquations.SectionSpacesAndFibreAlgebras.FiniteRankLimitConjugation
open scoped Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace InvariantOrientationSymmetryValuedGauge

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def equivProdZeroDimensional (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : E ≃L[ℝ] E × RealCoordinateSpace 0 :=
  (ContinuousLinearEquiv.prodUnique ℝ E (RealCoordinateSpace 0)).symm

theorem stabilization_zero_eq_conjugate_prod_zero (r : ℕ) (T : E →L[ℝ] F) :
    stabilization T 0 r = conjugate (equivProdZeroDimensional E) (.refl ℝ (F × RealCoordinateSpace r)) (T.prod (0 : E →L[ℝ] RealCoordinateSpace r)) := by
  ext x <;> simp [stabilization, conjugate, equivProdZeroDimensional]

theorem prod_zero_eq_stabilization_zero_comp (r : ℕ) (T : E →L[ℝ] F) :
    T.prod (0 : E →L[ℝ] RealCoordinateSpace r) = stabilization T 0 r ∘L ((equivProdZeroDimensional E : E ≃L[ℝ] E × RealCoordinateSpace 0) : E →L[ℝ] E × RealCoordinateSpace 0) := by
  ext x <;> simp [stabilization, equivProdZeroDimensional]

theorem isFiniteIndex_prod_zero_and_index_eq_zero_of_index_eq [Fact IndexCalculus] {r : ℕ} {T : E →L[ℝ] F} (hT : IsFiniteIndex T) (hi : index T = r) :
    IsFiniteIndex (T.prod (0 : E →L[ℝ] RealCoordinateSpace r)) ∧ index (T.prod (0 : E →L[ℝ] RealCoordinateSpace r)) = 0 := by
  have he := ((Fact.out : IndexCalculus) E (E × RealCoordinateSpace 0) ((equivProdZeroDimensional E : E ≃L[ℝ] E × RealCoordinateSpace 0) : E →L[ℝ] E × RealCoordinateSpace 0)).1
    ContinuousLinearMap.isInvertible_equiv
  have hs := ((Fact.out : IndexCalculus) E F T).2.2.2.1 hT 0 r
  have hc := ((Fact.out : IndexCalculus) E (E × RealCoordinateSpace 0) ((equivProdZeroDimensional E : E ≃L[ℝ] E × RealCoordinateSpace 0) : E →L[ℝ] E × RealCoordinateSpace 0)).2.2.2.2.1
    (F × RealCoordinateSpace r) (stabilization T 0 r) he.1 hs.1
  rw [prod_zero_eq_stabilization_zero_comp]
  refine ⟨hc.1, ?_⟩
  rw [hc.2, hs.2, he.2, hi]; simp

theorem relativeSign_conjugate_prodCongr_eq_one_of_compact_sub [Fact RelativeSignCalculus] [Fact OrientationActionSignEqRelativeSign] [Fact ApproximableIsClosedIdeal] {B : E →L[ℝ] F} (hB : IsFiniteIndex B)
    {r : ℕ} {S : E →L[ℝ] F × RealCoordinateSpace r} (hS : S.IsInvertible) (hSB : IsFiniteRankLimit (S - B.prod 0))
    (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (hab : IsFiniteRankLimit (conjugate a b B - B)) (h1 : orientationActionSign B a b = 1) :
    relativeSign S (conjugate a (b.prodCongr (.refl ℝ (RealCoordinateSpace r))) S) = 1 := by
  set b' := b.prodCongr (.refl ℝ (RealCoordinateSpace r)) with hb'
  have hcS : IsFiniteRankLimit (conjugate a b' S - S) := by
    refine isFiniteRankLimit_conjugate_sub_self_of_sub a b' hSB ?_
    rw [hb', conjugate_prodCongr_refl_prod_zero, sub_prod_zero]; exact isFiniteRankLimit_prod_zero_of_isFiniteRankLimit r hab
  set T' := conjugate (equivProdZeroDimensional E) (.refl ℝ (F × RealCoordinateSpace r)) S with hT'
  have hT'i : T'.IsInvertible := isInvertible_conjugate_of_isInvertible _ _ hS
  have hc : IsFiniteRankLimit (T' - stabilization B 0 r) := by
    rw [stabilization_zero_eq_conjugate_prod_zero, hT', conjugate_sub]; exact isFiniteRankLimit_conjugate_of_isFiniteRankLimit _ _ hSB
  have h2 := (((Fact.out : OrientationActionSignEqRelativeSign) E F B hB).2 a b hab).1 0 r T' hT'i hc
  have hcomm : conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace 0))) (b.prodCongr (.refl ℝ (RealCoordinateSpace r))) T' =
      conjugate (equivProdZeroDimensional E) (.refl ℝ (F × RealCoordinateSpace r)) (conjugate a b' S) := by
    ext x <;> simp [conjugate, equivProdZeroDimensional, hT', hb']
  have h3 := (((Fact.out : RelativeSignCalculus) E (F × RealCoordinateSpace r)).2.2 S (conjugate a b' S) hS (isInvertible_conjugate_of_isInvertible _ _ hS) hcS).2.1
    (E × RealCoordinateSpace 0) (F × RealCoordinateSpace r) (equivProdZeroDimensional E) (.refl ℝ (F × RealCoordinateSpace r))
  rw [← h3, ← hT', ← hcomm, ← h2, h1]

theorem relativeSign_eq_one_of_continuous_of_mem_closure [Fact RelativeSignCalculus] {V : Type} [TopologicalSpace V] {Φ : V → E →L[ℝ] F}
    (hΦ : Continuous Φ) {S : E →L[ℝ] F} (hS : S.IsInvertible) {W : Set V} {v₀ : V}
    (hv0 : v₀ ∈ closure W) (hinv : (Φ v₀).IsInvertible) (hc0 : IsFiniteRankLimit (Φ v₀ - S))
    (hW : ∀ v ∈ W, IsFiniteRankLimit (Φ v - S) ∧ relativeSign S (Φ v) = 1) : relativeSign S (Φ v₀) = 1 := by
  have h := (((Fact.out : RelativeSignCalculus) E F).2.2 S (Φ v₀) hS hinv hc0).1
  have hT : Tendsto (fun v => (S, Φ v)) (𝓝 v₀) (𝓝 (S, Φ v₀)) :=
    (continuous_const.prodMk hΦ).tendsto v₀
  have h2 := hT.eventually h
  obtain ⟨v, hvW, hv⟩ := ((mem_closure_iff_frequently.mp hv0).and_eventually h2).exists
  rw [← hv (hW v hvW).1]; exact (hW v hvW).2

end InvariantOrientationSymmetryValuedGauge
end MonopoleEquations
