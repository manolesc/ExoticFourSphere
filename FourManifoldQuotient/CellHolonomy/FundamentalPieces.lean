import FourManifoldQuotient.CellHolonomy.PantsTables
import FourManifoldQuotient.CellHolonomy.CodimTwoHolonomyExtensionStatement
import FourManifoldQuotient.EtaleQuotientGluing.NeckTubeModel

open Set Metric unitInterval

namespace FourManifoldQuotient

noncomputable def coordChange (p : ℂ × ℂ) : ComplexTwoSpace := (p.1, -2 / (p.2 - 1 - p.1))

structure RelatedPairFamily (Y : Set ComplexTwoSpace) (R : ComplexTwoSpace → ComplexTwoSpace → Prop) : Type 1 where
  Param : Type
  [instTopologicalSpaceParam : TopologicalSpace Param]
  [pathConnectedSpace_param : PathConnectedSpace Param]
  fst : C(Param, ↥Y)
  snd : C(Param, ↥Y)
  rel : ∀ z, R (fst z) (snd z)
  argChange : C(Param, ℝ)
  phase_snd_eq_exp_mul : ∀ z, phase (snd z).1.1 = Circle.exp (argChange z) * phase (fst z).1.1

attribute [instance] RelatedPairFamily.instTopologicalSpaceParam RelatedPairFamily.pathConnectedSpace_param

def RelatedPairFamily.HasPair {Y : Set ComplexTwoSpace} {R : ComplexTwoSpace → ComplexTwoSpace → Prop} (f : RelatedPairFamily Y R) (p p' : ComplexTwoSpace) (d : ℝ) : Prop :=
  ∃ z, (f.fst z).1 = p ∧ (f.snd z).1 = p' ∧ f.argChange z = d

def midFaceBaseRegion : Set ℂ := {w | ‖w‖ ≤ 4 ∧ 1 / 2 ≤ ‖w - 1‖ ∧ 1 / 2 ≤ ‖w + 1‖}
def midAnnularRegion : Set ℂ := {x | 1 / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ 4 ∧ 1 / 2 ≤ ‖x - 1‖ ∧ 1 / 2 ≤ ‖x + 1‖}
noncomputable def subThreeDivAddOne (u : ℂ) : ℂ := (u - 3) / (u + 1)
noncomputable def conjFractionalLinear (w : ℂ) : ℂ := (3 - (starRingEnd ℂ) w) / (1 + (starRingEnd ℂ) w)
noncomputable def tubeNearZeroOne (ε : ℝ) (w : ℂ) (ϑ : Circle) : ComplexTwoSpace := coordChange (ε * ϑ, 1 + ε * ϑ * w)
noncomputable def tubeNearZeroNegOne (ε : ℝ) (w : ℂ) (ϑ : Circle) : ComplexTwoSpace := coordChange (ε * ϑ, -1 + ε * ϑ * w)
noncomputable def tubeAtInfinitySub (ε : ℝ) (w : ℂ) (ϑ : Circle) : ComplexTwoSpace := coordChange (ϑ / ε, w - ϑ / ε)
noncomputable def tubeAtInfinityAdd (ε : ℝ) (w : ℂ) (ϑ : Circle) : ComplexTwoSpace := coordChange (ϑ / ε, w + ϑ / ε)

def IsArgChangePath (β : C(I, ComplexTwoSpace)) (Y : Set ComplexTwoSpace) (p p' : ComplexTwoSpace) (d : ℝ) : Prop :=
  (∀ t, β t ∈ Y) ∧ β 0 = p ∧ β 1 = p' ∧
    ∃ θ : C(I, ℝ), (∀ t, Circle.exp (θ t) = phase (β t).1) ∧ θ 1 - θ 0 = d

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def offFixedLocus (c : TubularInvolution X) (P : Set ComplexTwoSpace) (m : ComplexTwoSpace → X) : Set ComplexTwoSpace := {p | p ∈ P ∧ c.involution (m p) ≠ m p}
def SameQuotientImage (c : TubularInvolution X) (m : ComplexTwoSpace → X) (p p' : ComplexTwoSpace) : Prop := m p' = m p ∨ m p' = c.involution (m p)

def cellSliceSet (c : TubularInvolution X) (m : ComplexTwoSpace → X) (κ : CircleProdCircle × (ℝ × ℝ) → X) (t : CircleProdCircle) : Set ComplexTwoSpace :=
  {p | ∃ r : ℝ × ℝ, ‖r‖ < 40 ∧ (m p = κ (t, r) ∨ m p = c.involution (κ (t, r)))}

structure FundamentalPiece (c : TubularInvolution X) : Type 1 where
  piece : Set ComplexTwoSpace
  map : ComplexTwoSpace → X
  subset_genericLocus : piece ⊆ genericLocus
  isCompact_piece : IsCompact piece
  continuousOn_map : ContinuousOn map piece
  cornerFreePart : Set ComplexTwoSpace
  cornerFreePart_subset : cornerFreePart ⊆ piece
  isCompact_cornerFreePart : IsCompact cornerFreePart
  cellChart : Fin 2 → CircleProdCircle × (ℝ × ℝ) → X
  isOpenEmbedding_cellChart : ∀ i, Topology.IsOpenEmbedding
    (fun p : ↥((univ : Set CircleProdCircle) ×ˢ ball (0 : ℝ × ℝ) 40) => cellChart i p.1)
  cellChart_ne_involution_cellChart : ∀ i j t t' r r', ‖r‖ < 40 → ‖r'‖ < 40 → cellChart i (t, r) ≠ c.involution (cellChart j (t', r')) ∧
    (cellChart i (t, r) = cellChart j (t', r') → i = j)
  exists_map_eq_or_mem_cell : ∀ x, (∃ p ∈ cornerFreePart, map p = x ∨ map p = c.involution x) ∨
    ∃ i t r, ‖r‖ ≤ 36 ∧ (cellChart i (t, r) = x ∨ cellChart i (t, r) = c.involution x)
  retraction : C(↥genericLocus × I, ComplexTwoSpace)
  retraction_mem : ∀ p, retraction p ∈ piece
  retraction_zero : ∀ p : ↥genericLocus, p.1 ∈ piece → retraction (p, 0) = p.1
  retraction_mem_offFixed_of_ne_zero : ∀ p t, t ≠ 0 → retraction (p, t) ∈ offFixedLocus c piece map
  faceGluingOneFour : RelatedPairFamily (offFixedLocus c piece map) (SameQuotientImage c map)
  faceGluingFourFive : RelatedPairFamily (offFixedLocus c piece map) (SameQuotientImage c map)
  faceGluingTwoFive : RelatedPairFamily (offFixedLocus c piece map) (SameQuotientImage c map)
  faceGluingThreeFive : RelatedPairFamily (offFixedLocus c piece map) (SameQuotientImage c map)
  faceGluingOneThree : RelatedPairFamily (offFixedLocus c piece map) (SameQuotientImage c map)
  faceGluingTwoThree : RelatedPairFamily (offFixedLocus c piece map) (SameQuotientImage c map)
  related_of_sameQuotient : ∀ p ∈ offFixedLocus c cornerFreePart map, ∀ p' ∈ offFixedLocus c cornerFreePart map, SameQuotientImage c map p p' →
    Relation.EqvGen (fun u u' => ∃ d, faceGluingOneFour.HasPair u u' d ∨ faceGluingFourFive.HasPair u u' d ∨ faceGluingTwoFive.HasPair u u' d ∨
      faceGluingThreeFive.HasPair u u' d ∨ faceGluingOneThree.HasPair u u' d ∨ faceGluingTwoThree.HasPair u u' d) p p'
  margin : ℝ
  margin_pos : 0 < margin
  margin_lt : margin < 1 / 10
  faceGluingFourFive_has_middle : ∀ u ∈ midFaceBaseRegion, ∀ ϑ, faceGluingFourFive.HasPair (tubeAtInfinitySub margin u ϑ) (tubeNearZeroOne margin (subThreeDivAddOne u) ϑ) 0
  faceGluingTwoFive_has_middle : ∀ w ∈ midFaceBaseRegion, ∀ ϑ, faceGluingTwoFive.HasPair (tubeNearZeroNegOne margin w ϑ) (tubeNearZeroNegOne margin (conjFractionalLinear w) (-ϑ)) Real.pi
  faceGluingThreeFive_has_middle : ∀ w ∈ midFaceBaseRegion, ∀ ϑ, faceGluingThreeFive.HasPair (tubeAtInfinityAdd margin w ϑ) (tubeAtInfinityAdd margin (conjFractionalLinear w) (-ϑ)) Real.pi
  offsetOneFour : ℂ × Circle → ℂ
  offsetTwoFour : ℂ × Circle → ℂ
  continuousOn_offsetOneFour : ContinuousOn offsetOneFour (midAnnularRegion ×ˢ univ)
  continuousOn_offsetTwoFour : ContinuousOn offsetTwoFour (midAnnularRegion ×ˢ univ)
  norm_offsetOneFour_lt_and_re_pos : ∀ x ∈ midAnnularRegion, ∀ ϑ, ‖offsetOneFour (x, ϑ)‖ < 1 / 4 ∧ 0 < (offsetOneFour (x, ϑ) / ϑ).re
  norm_offsetTwoFour_lt_and_re_neg : ∀ x ∈ midAnnularRegion, ∀ ϑ, ‖offsetTwoFour (x, ϑ)‖ < 1 / 4 ∧ (offsetTwoFour (x, ϑ) * x / ϑ).re < 0
  faceGluingOneFour_has_middle : ∀ x ∈ midAnnularRegion, ∀ ϑ, faceGluingOneFour.HasPair (coordChange (x, -1 + x + offsetOneFour (x, ϑ)))
    (coordChange (-1 / (starRingEnd ℂ) x, 1 + -1 / (starRingEnd ℂ) x + offsetTwoFour (x, ϑ))) Real.pi
  exists_pair_on_circle : ∃ w w' : ℂ, ‖w + 1‖ = 2 ∧ ‖w' + 1‖ = 2 ∧ w ≠ 1 ∧ w' ≠ 1 ∧
    (∀ ϑ : Circle, ∃ d, faceGluingOneFour.HasPair (tubeNearZeroNegOne margin w ϑ) (tubeAtInfinityAdd margin w' (-ϑ)) d) ∧
    (∀ v, ‖v + 1‖ = 2 → v.re ≤ w.re → ∀ ϑ, ∃ d, faceGluingTwoFive.HasPair (tubeNearZeroNegOne margin v ϑ) (tubeNearZeroNegOne margin v (-ϑ)) d) ∧
    (∀ v, ‖v + 1‖ = 2 → v.re ≤ w'.re → ∀ ϑ, ∃ d, faceGluingThreeFive.HasPair (tubeAtInfinityAdd margin v ϑ) (tubeAtInfinityAdd margin v (-ϑ)) d)
  exists_argPath_loop : ∃ (t : CircleProdCircle) (p1 p2 p2' p3 p3' p1' : ComplexTwoSpace) (d1 d2 d3 b1 b2 b3 : ℝ) (β1 β2 β3 : C(I, ComplexTwoSpace)),
    faceGluingFourFive.HasPair p1 p2 d1 ∧ faceGluingOneFour.HasPair p3 p2' d2 ∧ faceGluingThreeFive.HasPair p3' p1' d3 ∧
    IsArgChangePath β1 (offFixedLocus c piece map) p2 p2' b1 ∧ IsArgChangePath β2 (offFixedLocus c piece map) p3 p3' b2 ∧
    IsArgChangePath β3 (offFixedLocus c piece map) p1' p1 b3 ∧
    ∀ s, β1 s ∈ cellSliceSet c map (cellChart 0) t ∧ β2 s ∈ cellSliceSet c map (cellChart 0) t ∧ β3 s ∈ cellSliceSet c map (cellChart 0) t
  windingFace : ℤ
  windingCell : ℤ
  windingPiece : ℤ
  exists_three_path_slice_cycle : ∃ (t : CircleProdCircle) (p1 p2 p2' p3 p3' p1' : ComplexTwoSpace) (d1 d2 d3 b1 b2 b3 : ℝ) (β1 β2 β3 : C(I, ComplexTwoSpace)),
    faceGluingTwoFive.HasPair p1 p2 d1 ∧ faceGluingOneThree.HasPair p2' p3 d2 ∧ faceGluingFourFive.HasPair p3' p1' d3 ∧
    IsArgChangePath β1 (offFixedLocus c piece map) p2 p2' b1 ∧ IsArgChangePath β2 (offFixedLocus c piece map) p3 p3' b2 ∧
    IsArgChangePath β3 (offFixedLocus c piece map) p1' p1 b3 ∧ d1 + b1 + d2 + b2 + d3 + b3 = 2 * Real.pi * windingFace ∧
    ∀ s, β1 s ∈ cellSliceSet c map (cellChart 1) t ∧ β2 s ∈ cellSliceSet c map (cellChart 1) t ∧ β3 s ∈ cellSliceSet c map (cellChart 1) t
  exists_corner_identification_cycle : ∃ c1 c2 e1 e2 d d1 d2 d3, faceGluingTwoThree.HasPair c1 c2 d ∧ faceGluingOneFour.HasPair c1 e1 d1 ∧ faceGluingOneFour.HasPair c2 e2 d2 ∧
    faceGluingOneThree.HasPair e2 e1 d3 ∧ d + d2 + d3 - d1 = 2 * Real.pi * windingCell
  exists_vertex_identification_cycle : ∃ p p15 p45 d1 d2 d3, faceGluingTwoThree.HasPair p45 p d1 ∧ faceGluingTwoThree.HasPair p p15 d2 ∧ faceGluingFourFive.HasPair p45 p15 d3 ∧
    d1 + d2 - d3 = 2 * Real.pi * windingPiece
  faceCount_combination_eq_zero_or_one : windingFace + windingPiece - 2 * windingCell = 0 ∨ windingFace + windingPiece - 2 * windingCell = 1
  meridianSign : ℤ
  meridianSign_eq_one_or_neg_one : meridianSign = 1 ∨ meridianSign = -1
  exists_meridian_path : ∃ (t : CircleProdCircle) (r φ₀ : ℝ) (β : C(I, ComplexTwoSpace)) (p p' : ComplexTwoSpace) (d : ℝ), 0 < r ∧ r < 1 ∧
    faceGluingOneThree.HasPair p p' d ∧ IsArgChangePath β (offFixedLocus c piece map) p p' d ∧
    ∀ s : I, map (β s) = c.tube (t, r * Circle.exp (φ₀ + meridianSign * Real.pi * s))
  circleLoopSign : ℤ
  circleLoopSign_eq_one_or_neg_one : circleLoopSign = 1 ∨ circleLoopSign = -1
  circleLoopDegree : ℤ
  exists_circleLoop_paths : ∃ (t₁ : Circle) (z : ℂ) (φ : Fin 3 → C(I, ℝ)) (β : Fin 3 → C(I, ComplexTwoSpace))
    (c1 c2 e1 e2 p15 p45 : ComplexTwoSpace) (d1 d2 d3 b0 b1 b2 : ℝ), z ≠ 0 ∧ ‖z‖ < 1 ∧
    φ 0 1 = φ 1 0 ∧ φ 1 1 = φ 2 0 ∧ φ 2 1 - φ 0 0 = 2 * Real.pi * circleLoopSign ∧ faceGluingOneFour.HasPair c1 e1 d1 ∧ faceGluingOneFour.HasPair c2 e2 d2 ∧ faceGluingFourFive.HasPair p45 p15 d3 ∧
    IsArgChangePath (β 0) (offFixedLocus c piece map) e2 e1 b0 ∧ IsArgChangePath (β 1) (offFixedLocus c piece map) c1 p15 b1 ∧
    IsArgChangePath (β 2) (offFixedLocus c piece map) p45 c2 b2 ∧ b0 - d1 + b1 - d3 + b2 + d2 = 2 * Real.pi * circleLoopDegree ∧
    ∀ (k : Fin 3) (s : I), ∃ η : ℂ, (η = 1 ∨ η = -1) ∧ map (β k s) =
      c.tube ((t₁, Circle.exp (φ k s)), η * z)

def FundamentalPiece.baseMeridianExponent {c : TubularInvolution X} (S : FundamentalPiece c) : ℤ :=
  2 + 2 * (2 * (S.windingFace + S.windingPiece - 2 * S.windingCell) - 1) * (S.circleLoopDegree - S.windingPiece + 2 * S.windingCell)
def FundamentalPiece.meridianExponent {c : TubularInvolution X} (S : FundamentalPiece c) (A : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  - S.meridianSign * A 1 1 + S.circleLoopSign * S.baseMeridianExponent * A 0 1

def FillingMeridianGenerates : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X] (c : TubularInvolution X) (S : FundamentalPiece c)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (Sg : Type) [TopologicalSpace Sg] [ChartedSpace RealFourSpace Sg]
    [ClosedFourManifold Sg] (Fl : QuotientFilling c A Sg), (A.det = 1 ∨ A.det = -1) →
    (S.meridianExponent A = 1 ∨ S.meridianExponent A = -1) → IsTorusTubeEmbedding Fl.solidTorusMap ∧ MeridianGenerates Fl.solidTorusMap

end FourManifoldQuotient
