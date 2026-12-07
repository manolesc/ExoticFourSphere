import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
import MonopoleEquations.ThickenedFiniteIndexSystems.OrientationActionSignFiniteRankLimit
import MonopoleEquations.ThickenedFiniteIndexSystems.ProdSplitShuffle
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationActionSignAlgebra

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem conjugate_prodCongr_refl (m n : ℕ) (X : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)) :
    conjugate ((ContinuousLinearEquiv.refl ℝ E).prodCongr (.refl ℝ (RealCoordinateSpace m)))
      ((ContinuousLinearEquiv.refl ℝ F).prodCongr (.refl ℝ (RealCoordinateSpace n))) X = X := by
  ext x <;> simp [conjugate]

theorem isInvertible_prodMap {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {T : E →L[ℝ] F} {T' : E' →L[ℝ] F'}
    (hT : T.IsInvertible) (hT' : T'.IsInvertible) : (T.prodMap T').IsInvertible := by
  obtain ⟨M, rfl⟩ := hT
  obtain ⟨M', rfl⟩ := hT'
  exact ⟨M.prodCongr M', by ext x <;> simp⟩

theorem prodMap_sub_prodMap {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (X Y : E →L[ℝ] F) (X' Y' : E' →L[ℝ] F') :
    X.prodMap X' - Y.prodMap Y' = (X - Y).prodMap (X' - Y') := by
  ext x <;> simp

theorem orientationActionSign_refl (hR : RelativeSignCalculus) (B : E →L[ℝ] F) :
    orientationActionSign B (.refl ℝ E) (.refl ℝ F) = 1 := by
  unfold orientationActionSign
  rw [if_pos]
  intro m n T hT _
  rw [conjugate_prodCongr_refl]
  exact (hR _ _).1 T hT

theorem orientationActionSign_eq_relativeSign (hE : OrientationActionSignEqRelativeSign) {B : E →L[ℝ] F} (hB : IsFiniteIndex B) {a : E ≃L[ℝ] E}
    {b : F ≃L[ℝ] F} (hab : IsFiniteRankLimit (conjugate a b B - B)) {m n : ℕ} {T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)}
    (hT : T.IsInvertible) (hTB : IsFiniteRankLimit (T - stabilization B m n)) :
    orientationActionSign B a b = relativeSign T (conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) T) :=
  ((hE E F B hB).2 a b hab).1 m n T hT hTB

theorem isFiniteRankLimit_conjugate_sub_of_stabilization (hC : ApproximableIsClosedIdeal) {B : E →L[ℝ] F} {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}
    (hab : IsFiniteRankLimit (conjugate a b B - B)) {m n : ℕ} {T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)}
    (hTB : IsFiniteRankLimit (T - stabilization B m n)) :
    IsFiniteRankLimit (conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) T - T) :=
  isFiniteRankLimit_conjugate_sub_of_sub hC _ _ hTB (by rw [conjugate_prodCongr_stabilization, stabilization_sub]; exact isFiniteRankLimit_stabilization hC hab m n)

theorem orientationActionSign_congr_of_isFiniteRankLimit_sub (hC : ApproximableIsClosedIdeal) (hE : OrientationActionSignEqRelativeSign) (hS : IndexStability) {B : E →L[ℝ] F}
    (hB : IsFiniteIndex B) {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F} (hab : IsFiniteRankLimit (conjugate a b B - B))
    (B' : E →L[ℝ] F) (hB' : IsFiniteRankLimit (B' - B)) : orientationActionSign B' a b = orientationActionSign B a b := by
  have hK : IsCompactOperator (B' - B) := (hC E F F).2.2.2.2.2.2.2.1 _ hB'
  have hFB' : IsFiniteIndex B' := by simpa using ((hS E F B hB).2.1 (B' - B) hK).1
  have hab' : IsFiniteRankLimit (conjugate a b B' - B') := isFiniteRankLimit_conjugate_sub_of_sub hC a b hB' hab
  obtain ⟨m, n, T, hT, hTB⟩ := (hE E F B hB).1
  have hTB' : IsFiniteRankLimit (T - stabilization B' m n) := by
    have : T - stabilization B' m n = (T - stabilization B m n) - stabilization (B' - B) m n := by
      rw [← stabilization_sub]; abel
    rw [this]; exact isFiniteRankLimit_sub hC hTB (isFiniteRankLimit_stabilization hC hB' m n)
  rw [orientationActionSign_eq_relativeSign hE hFB' hab' hT hTB', orientationActionSign_eq_relativeSign hE hB hab hT hTB]

theorem orientationActionSign_trans (hC : ApproximableIsClosedIdeal) (hE : OrientationActionSignEqRelativeSign) (hR : RelativeSignCalculus) {B : E →L[ℝ] F}
    (hB : IsFiniteIndex B) {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F} (hab : IsFiniteRankLimit (conjugate a b B - B))
    (a' : E ≃L[ℝ] E) (b' : F ≃L[ℝ] F) (hab' : IsFiniteRankLimit (conjugate a' b' B - B)) :
    IsFiniteRankLimit (conjugate (a.trans a') (b.trans b') B - B) ∧
      orientationActionSign B (a.trans a') (b.trans b') = orientationActionSign B a b * orientationActionSign B a' b' := by
  have h1 : IsFiniteRankLimit (conjugate (a.trans a') (b.trans b') B - B) := by
    have h2 := isFiniteRankLimit_conjugate_sub_of_sub hC a' b' hab hab'
    have : conjugate (a.trans a') (b.trans b') B - B =
        (conjugate a' b' (conjugate a b B) - conjugate a b B) + (conjugate a b B - B) := by
      rw [conjugate_conjugate]; abel
    rw [this]; exact isFiniteRankLimit_add hC h2 hab
  refine ⟨h1, ?_⟩
  obtain ⟨m, n, T, hT, hTB⟩ := (hE E F B hB).1
  have hT1 := isInvertible_conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) hT
  have hT1T := isFiniteRankLimit_conjugate_sub_of_stabilization hC hab hTB
  have hT1B : IsFiniteRankLimit (conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) T -
      stabilization B m n) := by
    have h := isFiniteRankLimit_add hC hT1T hTB
    rwa [sub_add_sub_cancel] at h
  have hU := isInvertible_conjugate (a'.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b'.prodCongr (.refl ℝ (RealCoordinateSpace n))) hT1
  have hUT1 := isFiniteRankLimit_conjugate_sub_of_stabilization hC hab' hT1B
  have hUT := isFiniteRankLimit_add hC hUT1 hT1T
  rw [sub_add_sub_cancel] at hUT
  have hcj : conjugate ((a.trans a').prodCongr (.refl ℝ (RealCoordinateSpace m))) ((b.trans b').prodCongr (.refl ℝ (RealCoordinateSpace n))) T
      = conjugate (a'.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b'.prodCongr (.refl ℝ (RealCoordinateSpace n)))
          (conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) T) := by
    ext x <;> simp [conjugate]
  rw [orientationActionSign_eq_relativeSign hE hB h1 hT hTB, hcj, orientationActionSign_eq_relativeSign hE hB hab hT hTB,
    orientationActionSign_eq_relativeSign hE hB hab' hT1 hT1B]
  exact ((hR _ _).2.1 _ _ _ hT hT1 hU hT1T hUT).1

theorem isFiniteIndex_conjugate (hI : IndexCalculus) {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
    {B : E →L[ℝ] F} (hB : IsFiniteIndex B) (s : E ≃L[ℝ] E') (r : F ≃L[ℝ] F') : IsFiniteIndex (conjugate s r B) := by
  have hs : IsFiniteIndex (s.symm : E' →L[ℝ] E) := ((hI E' E _).1 ContinuousLinearMap.isInvertible_equiv).1
  have hr : IsFiniteIndex (r : F →L[ℝ] F') := ((hI F F' _).1 ContinuousLinearMap.isInvertible_equiv).1
  have h1 : IsFiniteIndex (B ∘L (s.symm : E' →L[ℝ] E)) := ((hI E' E _).2.2.2.2.1 F B hs hB).1
  exact ((hI E' F _).2.2.2.2.1 F' (r : F →L[ℝ] F') h1 hr).1

theorem orientationActionSign_conjugate (hC : ApproximableIsClosedIdeal) (hE : OrientationActionSignEqRelativeSign) (hR : RelativeSignCalculus) (hI : IndexCalculus)
    {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
    {B : E →L[ℝ] F} (hB : IsFiniteIndex B) {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F} (hab : IsFiniteRankLimit (conjugate a b B - B))
    (s : E ≃L[ℝ] E') (r : F ≃L[ℝ] F') :
    orientationActionSign (conjugate s r B) (s.symm.trans (a.trans s)) (r.symm.trans (b.trans r)) = orientationActionSign B a b := by
  have hsB := isFiniteIndex_conjugate hI hB s r
  have habt : IsFiniteRankLimit (conjugate (s.symm.trans (a.trans s)) (r.symm.trans (b.trans r)) (conjugate s r B) -
      conjugate s r B) := by
    have : conjugate (s.symm.trans (a.trans s)) (r.symm.trans (b.trans r)) (conjugate s r B) - conjugate s r B =
        conjugate s r (conjugate a b B - B) := by
      rw [conjugate_sub]; congr 1; ext x; simp [conjugate]
    rw [this]; exact isFiniteRankLimit_conjugate hC s r hab
  obtain ⟨m, n, T, hT, hTB⟩ := (hE E F B hB).1
  have hTt := isInvertible_conjugate (s.prodCongr (.refl ℝ (RealCoordinateSpace m))) (r.prodCongr (.refl ℝ (RealCoordinateSpace n))) hT
  have hTtB : IsFiniteRankLimit (conjugate (s.prodCongr (.refl ℝ (RealCoordinateSpace m))) (r.prodCongr (.refl ℝ (RealCoordinateSpace n))) T -
      stabilization (conjugate s r B) m n) := by
    rw [← conjugate_prodCongr_stabilization, ← conjugate_sub]; exact isFiniteRankLimit_conjugate hC _ _ hTB
  rw [orientationActionSign_eq_relativeSign hE hsB habt hTt hTtB, orientationActionSign_eq_relativeSign hE hB hab hT hTB]
  have : conjugate ((s.symm.trans (a.trans s)).prodCongr (.refl ℝ (RealCoordinateSpace m)))
      ((r.symm.trans (b.trans r)).prodCongr (.refl ℝ (RealCoordinateSpace n)))
      (conjugate (s.prodCongr (.refl ℝ (RealCoordinateSpace m))) (r.prodCongr (.refl ℝ (RealCoordinateSpace n))) T) =
      conjugate (s.prodCongr (.refl ℝ (RealCoordinateSpace m))) (r.prodCongr (.refl ℝ (RealCoordinateSpace n)))
        (conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) T) := by
    ext x <;> simp [conjugate]
  rw [this]
  exact ((hR _ _).2.2 T _ hT (isInvertible_conjugate _ _ hT) (isFiniteRankLimit_conjugate_sub_of_stabilization hC hab hTB)).2.1 _ _ _ _

theorem orientationActionSign_prodMap (hC : ApproximableIsClosedIdeal) (hE : OrientationActionSignEqRelativeSign) (hR : RelativeSignCalculus) (hI : IndexCalculus)
    {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
    {B : E →L[ℝ] F} (hB : IsFiniteIndex B) {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F} (hab : IsFiniteRankLimit (conjugate a b B - B))
    (B' : E' →L[ℝ] F') (a' : E' ≃L[ℝ] E') (b' : F' ≃L[ℝ] F') (hB' : IsFiniteIndex B')
    (hab' : IsFiniteRankLimit (conjugate a' b' B' - B')) :
    orientationActionSign (B.prodMap B') (a.prodCongr a') (b.prodCongr b') = orientationActionSign B a b * orientationActionSign B' a' b' := by
  have hP : IsFiniteIndex (B.prodMap B') := ((hI E F B).2.2.2.2.2 E' F' B' hB hB').1
  have hPab : IsFiniteRankLimit (conjugate (a.prodCongr a') (b.prodCongr b') (B.prodMap B') - B.prodMap B') := by
    have : conjugate (a.prodCongr a') (b.prodCongr b') (B.prodMap B') - B.prodMap B' =
        (conjugate a b B - B).prodMap (conjugate a' b' B' - B') := by
      ext x <;> simp [conjugate]
    rw [this]; exact isFiniteRankLimit_prodMap hC hab hab'
  obtain ⟨m, n, T, hT, hTB⟩ := (hE E F B hB).1
  obtain ⟨m', n', T', hT', hTB'⟩ := (hE E' F' B' hB').1
  have hPi := isInvertible_conjugate (prodSplitShuffle E E' m m').symm (prodSplitShuffle F F' n n').symm
    (isInvertible_prodMap hT hT')
  have hPB : IsFiniteRankLimit (conjugate (prodSplitShuffle E E' m m').symm (prodSplitShuffle F F' n n').symm (T.prodMap T') -
      stabilization (B.prodMap B') (m + m') (n + n')) := by
    rw [← conjugate_prodSplitShuffle_prodMap_stabilization B B' m n m' n', ← conjugate_sub, prodMap_sub_prodMap]
    exact isFiniteRankLimit_conjugate hC _ _ (isFiniteRankLimit_prodMap hC hTB hTB')
  rw [orientationActionSign_eq_relativeSign hE hP hPab hPi hPB, conjugate_prodCongr_prodSplitShuffle_prodMap, orientationActionSign_eq_relativeSign hE hB hab hT hTB,
    orientationActionSign_eq_relativeSign hE hB' hab' hT' hTB']
  have hC1 := isFiniteRankLimit_conjugate_sub_of_stabilization hC hab hTB
  have hC2 := isFiniteRankLimit_conjugate_sub_of_stabilization hC hab' hTB'
  have hI1 := isInvertible_conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) hT
  have hI2 := isInvertible_conjugate (a'.prodCongr (.refl ℝ (RealCoordinateSpace m'))) (b'.prodCongr (.refl ℝ (RealCoordinateSpace n')))
    hT'
  have hCP := isFiniteRankLimit_prodMap hC hC1 hC2
  rw [← prodMap_sub_prodMap] at hCP
  rw [((hR _ _).2.2 _ _ (isInvertible_prodMap hT hT') (isInvertible_prodMap hI1 hI2) hCP).2.1 _ _
    _ _]
  exact ((hR _ _).2.2 T _ hT hI1 hC1).2.2.1 _ _ T' _ hT' hI2 hC2

end OrientationActionSignAlgebra

theorem orientationActionSignCalculus_of_facts [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus]
    [Fact OrientationActionSignEqRelativeSign] : OrientationActionSignCalculus := by
  have hC : ApproximableIsClosedIdeal := Fact.out
  have hI : IndexCalculus := Fact.out
  have hS : IndexStability := Fact.out
  have hR : RelativeSignCalculus := Fact.out
  have hE : OrientationActionSignEqRelativeSign := Fact.out
  intro E _ _ _ F _ _ _ B hB
  refine ⟨OrientationActionSignAlgebra.orientationActionSign_refl hR B, fun a b hab => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun B' hB' => OrientationActionSignAlgebra.orientationActionSign_congr_of_isFiniteRankLimit_sub hC hE hS hB hab B' hB'
  · exact fun a' b' hab' => OrientationActionSignAlgebra.orientationActionSign_trans hC hE hR hB hab a' b' hab'
  · intro E' _ _ _ F' _ _ _ s r
    exact OrientationActionSignAlgebra.orientationActionSign_conjugate hC hE hR hI hB hab s r
  · intro E' _ _ _ F' _ _ _ B' a' b' hB' hab'
    exact OrientationActionSignAlgebra.orientationActionSign_prodMap hC hE hR hI hB hab B' a' b' hB' hab'

instance instFactOrientationActionSignCalculus
    [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus] [Fact OrientationActionSignEqRelativeSign] :
    Fact OrientationActionSignCalculus := ⟨orientationActionSignCalculus_of_facts⟩

end MonopoleEquations
