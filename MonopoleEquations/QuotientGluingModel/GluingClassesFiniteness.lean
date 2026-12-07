import MonopoleEquations.QuotientGluingModel.CoverCoordinatesAndCollar
open Set FourManifoldQuotient
namespace MonopoleEquations.BubbleGluing

def GluingClassesFiniteAndGenerated : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ a : LabeledPiece × ComplexTwoSpace,
  {b | g.RelAfterSectors a b}.Finite ∧ {b | g.RelAfterSectors a b}.ncard ≤ 8 ∧
  ∀ b, g.RelAfterSectors a b → Relation.ReflTransGen (fun x y => g.PairGluingSymm x y ∨ g.FoldGluing x y ∨ g.SectorGluingSymm x y) a b

end MonopoleEquations.BubbleGluing
