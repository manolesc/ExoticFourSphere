import FourManifoldQuotient.CellHolonomy.AlternatingRankSum
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Product

open scoped ContinuousMap
open Set ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace FourManifoldQuotient.LineArrangementComplement

theorem hasFiniteHomology_of_hasAlternatingRankSum {Y : Type} [TopologicalSpace Y] {c : ℤ} (h : HasAlternatingRankSum Y c) : HasFiniteHomology Y := by
  obtain ⟨d, hd, -⟩ := h
  exact ⟨d, hd⟩

theorem hasAlternatingRankSum_map_homeomorph [Fact AlternatingRankSumBasicProperties] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {c : ℤ} (h : HasAlternatingRankSum X c) : HasAlternatingRankSum Y c :=
  (Fact.out : AlternatingRankSumBasicProperties).2.2.2.1 X Y c e.toHomotopyEquiv h

theorem hasAlternatingRankSum_unique [Fact AlternatingRankSumBasicProperties] {Y : Type} [TopologicalSpace Y] {c c' : ℤ}
    (h : HasAlternatingRankSum Y c) (h' : HasAlternatingRankSum Y c') : c = c' :=
  (Fact.out : AlternatingRankSumBasicProperties).2.1 Y c c' h h'

theorem hasAlternatingRankSum_one_of_contractible [Fact AlternatingRankSumBasicProperties] (Y : Type) [TopologicalSpace Y] [ContractibleSpace Y] :
    HasAlternatingRankSum Y 1 :=
  (Fact.out : AlternatingRankSumBasicProperties).2.2.2.2.1 Y

theorem nonempty_homotopyEquiv_prod_contractible (Y C : Type) [TopologicalSpace Y] [TopologicalSpace C]
    [ContractibleSpace C] : Nonempty (Y × C ≃ₕ Y) := by
  obtain ⟨c0, ⟨H⟩⟩ := id_nullhomotopic C
  refine ⟨⟨ContinuousMap.fst, ⟨fun y => (y, c0), by fun_prop⟩, ?_, ?_⟩⟩
  · have H2 := ((ContinuousMap.Homotopy.refl (ContinuousMap.id Y)).prodMap H).symm
    refine ⟨?_⟩
    convert H2 using 1 <;> ext <;> rfl
  · exact ContinuousMap.Homotopic.refl _

theorem hasAlternatingRankSum_prod_contractible [Fact AlternatingRankSumBasicProperties] {Y : Type} (C : Type) [TopologicalSpace Y]
    [TopologicalSpace C] [ContractibleSpace C] {c : ℤ} (h : HasAlternatingRankSum Y c) : HasAlternatingRankSum (Y × C) c := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_prod_contractible Y C
  exact (Fact.out : AlternatingRankSumBasicProperties).2.2.2.1 Y (Y × C) c e.symm h

theorem hasAlternatingRankSum_prod_Ioo_prod_circle_zero [Fact AlternatingRankSumBasicProperties] [Fact AlternatingRankSumProdCircleZero] {Y : Type} [TopologicalSpace Y]
    {c : ℤ} (h : HasAlternatingRankSum Y c) : HasAlternatingRankSum ((Y × ↥(Ioo (0 : ℝ) 1)) × Circle) 0 := by
  have : ContractibleSpace ↥(Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 zero_lt_one)
  have h1 := hasAlternatingRankSum_prod_contractible ↥(Ioo (0 : ℝ) 1) h
  exact ((Fact.out : AlternatingRankSumProdCircleZero) _ (Or.inl (hasFiniteHomology_of_hasAlternatingRankSum h1))).1

theorem hasAlternatingRankSum_prod_ball [Fact AlternatingRankSumBasicProperties] {Y : Type} [TopologicalSpace Y]
    {c : ℤ} (h : HasAlternatingRankSum Y c) : HasAlternatingRankSum (Y × ↥(Metric.ball (0 : ℂ) 1)) c := by
  have : ContractibleSpace ↥(Metric.ball (0 : ℂ) 1) := Metric.contractibleSpace_ball zero_lt_one
  exact hasAlternatingRankSum_prod_contractible _ h

end FourManifoldQuotient.LineArrangementComplement
