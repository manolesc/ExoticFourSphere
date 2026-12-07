import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAndRepresentations
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ}

def InfinitesimalGaugeAlgebra.spComponent (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin r) : ℍ := imaginaryQuaternion fun k => ξ (.inl (a, k))
def alternatingSymbolThree : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0,0,0], ![0,0,1], ![0,-1,0]], ![![0,0,-1], ![0,0,0], ![1,0,0]], ![![0,1,0], ![-1,0,0], ![0,0,0]]]
def bifundamentalAction (x y : ℍ) (θ : ℝ) (v : BifundamentalIndex → ℍ) (i : BifundamentalIndex) : ℍ :=
  -(v i * x) + ∑ l, imCoords (y * imaginaryUnits l - imaginaryUnits l * y) i.2 • v (i.1, l) + θ • ∑ b, complexMulMatrix Complex.I i.1 b • v (b, i.2)
def doubletAction (x : ℍ) (θ : ℝ) (v : Fin 2 → ℍ) (a : Fin 2) : ℍ :=
  -(v a * x) + θ • ∑ b, complexMulMatrix Complex.I a b • v b
def trifundamentalAction (x y z : ℍ) (v : Fin 4 → ℍ) (m : Fin 4) : ℍ :=
  -(v m * x) + ∑ n, quaternionCoords (y * quaternionBasis n - quaternionBasis n * z) m • v n

def BifundamentalRepIsQuaternionicUnitary : Prop := bifundamentalRep.IsQuaternionicUnitary
def BifundamentalDoubletFirstRepIsQuaternionicUnitary : Prop := bifundamentalDoubletFirstRep.IsQuaternionicUnitary
def BifundamentalDoubletSecondRepIsQuaternionicUnitary : Prop := bifundamentalDoubletSecondRep.IsQuaternionicUnitary
def BifundamentalTrifundamentalRepIsQuaternionicUnitary : Prop := bifundamentalTrifundamentalRep.IsQuaternionicUnitary
def CircleQuaternionRepIsQuaternionicUnitary : Prop := circleQuaternionRep.IsQuaternionicUnitary

def BifundamentalRepInfinitesimalActionEq : Prop := ∀ ξ v i, bifundamentalRep.infinitesimalAction ξ v i = bifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ (.inr 0)) (fun j => v j) i
def BifundamentalDoubletFirstRepInfinitesimalActionEq : Prop := ∀ ξ v,
  (∀ i, bifundamentalDoubletFirstRep.infinitesimalAction ξ v (.inl i) = bifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ (.inr 0)) (fun j => v (.inl j)) i) ∧
  ∀ a, bifundamentalDoubletFirstRep.infinitesimalAction ξ v (.inr a) = doubletAction (ξ.spComponent 0) (ξ (.inr 1)) (fun b => v (.inr b)) a
def BifundamentalDoubletSecondRepInfinitesimalActionEq : Prop := ∀ ξ v,
  (∀ i, bifundamentalDoubletSecondRep.infinitesimalAction ξ v (.inl i) = bifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ (.inr 0)) (fun j => v (.inl j)) i) ∧
  ∀ a, bifundamentalDoubletSecondRep.infinitesimalAction ξ v (.inr a) = doubletAction (ξ.spComponent 1) (ξ (.inr 1)) (fun b => v (.inr b)) a
def BifundamentalTrifundamentalRepInfinitesimalActionEq : Prop := ∀ ξ v,
  (∀ i, bifundamentalTrifundamentalRep.infinitesimalAction ξ v (.inl i) = bifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ (.inr 0)) (fun j => v (.inl j)) i) ∧
  ∀ m, bifundamentalTrifundamentalRep.infinitesimalAction ξ v (.inr m) = trifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ.spComponent 2) (fun n => v (.inr n)) m
def CircleQuaternionRepInfinitesimalActionEq : Prop := ∀ ξ v i, circleQuaternionRep.infinitesimalAction ξ v i = -(ξ (.inr 0) • (v i * imaginaryUnits 0))

def quaternionMomentMatrix (c : ℍ) (k j : Fin 3) : ℝ := ⟪imaginaryUnits k * -(c * imaginaryUnits j), c⟫
def bifundamentalMomentFirst (R : BifundamentalIndex → ℍ) (k j : Fin 3) : ℝ := ∑ i, quaternionMomentMatrix (R i) k j
def bifundamentalMomentSecond (R : BifundamentalIndex → ℍ) (k m : Fin 3) : ℝ :=
  2 * ∑ a, ∑ l, ∑ n, alternatingSymbolThree m l n * ⟪imaginaryUnits k * R (a, l), R (a, n)⟫
def bifundamentalMomentCircle (R : BifundamentalIndex → ℍ) (k : Fin 3) : ℝ := 2 * ∑ l, ⟪imaginaryUnits k * R (0, l), R (1, l)⟫
def doubletMomentSp (x : Fin 2 → ℍ) (k j : Fin 3) : ℝ := quaternionMomentMatrix (x 0) k j + quaternionMomentMatrix (x 1) k j
def doubletMomentCircle (x : Fin 2 → ℍ) (k : Fin 3) : ℝ := 2 * ⟪imaginaryUnits k * x 0, x 1⟫
def trifundamentalMomentFirst (A : Fin 4 → ℍ) (k j : Fin 3) : ℝ := ∑ m, quaternionMomentMatrix (A m) k j
def trifundamentalMomentSecond (A : Fin 4 → ℍ) (k j : Fin 3) : ℝ := ∑ m, ∑ n, quaternionCoords (imaginaryUnits j * quaternionBasis n) m * ⟪imaginaryUnits k * A n, A m⟫
def trifundamentalMomentThird (A : Fin 4 → ℍ) (k j : Fin 3) : ℝ := -∑ m, ∑ n, quaternionCoords (quaternionBasis n * imaginaryUnits j) m * ⟪imaginaryUnits k * A n, A m⟫

def BifundamentalRepMomentMapEq : Prop := ∀ v k,
  (∀ j, bifundamentalRep.momentMap v k (.inl (0, j)) = bifundamentalMomentFirst (fun i => v i) k j) ∧
  (∀ j, bifundamentalRep.momentMap v k (.inl (1, j)) = bifundamentalMomentSecond (fun i => v i) k j) ∧
  bifundamentalRep.momentMap v k (.inr 0) = bifundamentalMomentCircle (fun i => v i) k
def BifundamentalDoubletFirstRepMomentMapEq : Prop := ∀ v k,
  (∀ j, bifundamentalDoubletFirstRep.momentMap v k (.inl (0, j)) = bifundamentalMomentFirst (fun i => v (.inl i)) k j + doubletMomentSp (fun b => v (.inr b)) k j) ∧
  (∀ j, bifundamentalDoubletFirstRep.momentMap v k (.inl (1, j)) = bifundamentalMomentSecond (fun i => v (.inl i)) k j) ∧
  bifundamentalDoubletFirstRep.momentMap v k (.inr 0) = bifundamentalMomentCircle (fun i => v (.inl i)) k ∧
  bifundamentalDoubletFirstRep.momentMap v k (.inr 1) = doubletMomentCircle (fun b => v (.inr b)) k
def BifundamentalDoubletSecondRepMomentMapEq : Prop := ∀ v k,
  (∀ j, bifundamentalDoubletSecondRep.momentMap v k (.inl (0, j)) = bifundamentalMomentFirst (fun i => v (.inl i)) k j) ∧
  (∀ j, bifundamentalDoubletSecondRep.momentMap v k (.inl (1, j)) = bifundamentalMomentSecond (fun i => v (.inl i)) k j + doubletMomentSp (fun b => v (.inr b)) k j) ∧
  bifundamentalDoubletSecondRep.momentMap v k (.inr 0) = bifundamentalMomentCircle (fun i => v (.inl i)) k ∧
  bifundamentalDoubletSecondRep.momentMap v k (.inr 1) = doubletMomentCircle (fun b => v (.inr b)) k
def BifundamentalTrifundamentalRepMomentMapEq : Prop := ∀ v k,
  (∀ j, bifundamentalTrifundamentalRep.momentMap v k (.inl (0, j)) = bifundamentalMomentFirst (fun i => v (.inl i)) k j + trifundamentalMomentFirst (fun m => v (.inr m)) k j) ∧
  (∀ j, bifundamentalTrifundamentalRep.momentMap v k (.inl (1, j)) = bifundamentalMomentSecond (fun i => v (.inl i)) k j + trifundamentalMomentSecond (fun m => v (.inr m)) k j) ∧
  (∀ j, bifundamentalTrifundamentalRep.momentMap v k (.inl (2, j)) = trifundamentalMomentThird (fun m => v (.inr m)) k j) ∧
  bifundamentalTrifundamentalRep.momentMap v k (.inr 0) = bifundamentalMomentCircle (fun i => v (.inl i)) k

def matrixEntriesSqSum (M : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ k, ∑ j, M k j ^ 2
def vectorEntriesSqSum (w : Fin 3 → ℝ) : ℝ := ∑ k, w k ^ 2
def normSqSum {ι : Type} [Fintype ι] (v : ι → ℍ) : ℝ := ∑ i, ‖v i‖ ^ 2
def bifundamentalRightMomentCircle (R : BifundamentalIndex → ℍ) (j : Fin 3) : ℝ := 2 * ∑ l, ⟪-(R (0, l) * imaginaryUnits j), R (1, l)⟫
def bifundamentalCrossInner (R : BifundamentalIndex → ℍ) (m : Fin 3) : ℝ :=
  ∑ k, ∑ l, alternatingSymbolThree m k l * (⟪R (0, k), R (1, l)⟫ - ⟪R (1, k), R (0, l)⟫)
def bifundamentalColumnInnerSum (R : BifundamentalIndex → ℍ) (k l : Fin 3) : ℝ := ∑ a, ⟪R (a, k), R (a, l)⟫
def bifundamentalRowNormSq (R : BifundamentalIndex → ℍ) (a : Fin 2) : ℝ := ∑ k, ‖R (a, k)‖ ^ 2
def bifundamentalRowInner (R : BifundamentalIndex → ℍ) : ℝ := ∑ k, ⟪R (0, k), R (1, k)⟫
def bifundamentalDoubletProduct (R : BifundamentalIndex → ℍ) (x : Fin 2 → ℍ) (a b : Fin 2) : ℍ := ∑ k, star (R (a, k)) * x b * imaginaryUnits k

def doubletFirstSumOfSquares (R : BifundamentalIndex → ℍ) (x : Fin 2 → ℍ) : ℝ :=
  2 / 3 * (normSqSum R - 2 * normSqSum x) ^ 2 + 2 * (bifundamentalRowNormSq R 0 - bifundamentalRowNormSq R 1) ^ 2 + 8 * bifundamentalRowInner R ^ 2 + 2 * vectorEntriesSqSum (bifundamentalCrossInner R)
    + 8 * ∑ i, ∑ b, ⟪R i, x b⟫ ^ 2 + vectorEntriesSqSum (bifundamentalRightMomentCircle R)
def doubletFirstDefectDensity (R : BifundamentalIndex → ℍ) (x : Fin 2 → ℍ) : ℝ := doubletFirstSumOfSquares R x + vectorEntriesSqSum (bifundamentalMomentCircle R) + vectorEntriesSqSum (doubletMomentCircle x)
def BifundamentalDoubletFirstSumOfSquares : Prop := ∀ (R : BifundamentalIndex → ℍ) (x : Fin 2 → ℍ),
  matrixEntriesSqSum (bifundamentalMomentFirst R + doubletMomentSp x) + matrixEntriesSqSum (bifundamentalMomentSecond R) / 2 + vectorEntriesSqSum (bifundamentalMomentCircle R) + 2 * vectorEntriesSqSum (doubletMomentCircle x) - (normSqSum R + normSqSum x) ^ 2 / 3
    = doubletFirstSumOfSquares R x
def BifundamentalDoubletSecondSumOfSquares : Prop := ∀ (R : BifundamentalIndex → ℍ) (x : Fin 2 → ℍ),
  matrixEntriesSqSum (bifundamentalMomentFirst R) + matrixEntriesSqSum (bifundamentalMomentSecond R + doubletMomentSp x) / 2 + vectorEntriesSqSum (bifundamentalMomentCircle R) + 47 / 72 * vectorEntriesSqSum (doubletMomentCircle x) - (normSqSum R + normSqSum x) ^ 2 / 9
    = 5 / 9 * (normSqSum R - 5 / 4 * normSqSum x) ^ 2 + (bifundamentalRowNormSq R 0 - bifundamentalRowNormSq R 1) ^ 2 + 4 * bifundamentalRowInner R ^ 2
      + 2 * matrixEntriesSqSum (fun k l => bifundamentalColumnInnerSum R k l - if k = l then normSqSum R / 3 else 0) + 2 * vectorEntriesSqSum (bifundamentalCrossInner R)
      + matrixEntriesSqSum (bifundamentalMomentSecond R + (5 / 6 : ℝ) • doubletMomentSp x) / 4 + 7 / 6 * ∑ a, ∑ b, ‖bifundamentalDoubletProduct R x a b‖ ^ 2

def doubletCouplingsTwoThree : GaugeFactor 2 2 → ℝ := Sum.elim ![1, 1 / 2] ![2, 3]

def BifundamentalDoubletFirstMomentMapDefect : Prop := ∀ v, bifundamentalDoubletFirstRep.weightedMomentMapNormSq doubletCouplingsTwoThree v =
  ‖v‖ ^ 4 / 3 + doubletFirstDefectDensity (fun i => v (.inl i)) (fun b => v (.inr b))
def BifundamentalDoubletFirstMomentMapLowerBound : Prop := ∀ v, 1 / 3 * ‖v‖ ^ 4 ≤ bifundamentalDoubletFirstRep.weightedMomentMapNormSq doubletCouplingsTwoThree v
def BifundamentalDoubletSecondMomentMapLowerBound : Prop := ∀ v, 1 / 9 * ‖v‖ ^ 4 ≤ bifundamentalDoubletSecondRep.weightedMomentMapNormSq doubletCouplingsTwoThree v
def BifundamentalDoubletFirstIsProper : Prop := bifundamentalDoubletFirstRep.IsProper
def BifundamentalDoubletSecondIsProper : Prop := bifundamentalDoubletSecondRep.IsProper
def BifundamentalTrifundamentalIsProper : Prop := bifundamentalTrifundamentalRep.IsProper
def BifundamentalTrifundamentalIsProperCoords : Prop := ∀ (R : BifundamentalIndex → ℍ) (A : Fin 4 → ℍ),
  bifundamentalMomentFirst R + trifundamentalMomentFirst A = 0 → bifundamentalMomentSecond R + trifundamentalMomentSecond A = 0 → trifundamentalMomentThird A = 0 → bifundamentalMomentCircle R = 0 → R = 0 ∧ A = 0
end MonopoleEquations
