import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.IndexWindowLevels

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement NondegenerateHeightFunction

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {lam0 : ℕ}

theorem NondegenerateHeightFunction.DescendingDiscData.nonempty_forall_bandWidth (F : T.DescendingDiscData lam0) (L : F.CollarLevel) :
    Nonempty (∀ p : T.CriticalPointOfIndex lam0, F.BandWidth L.value p) :=
  ⟨fun p => (F.nonempty_bandWidth_of_lt L.value_lt_criticalValue p).some⟩

namespace NondegenerateHeightFunction

variable (T) (lam0)

lemma isCriticalLayer_two_mul_add_one (i : Fin (T.cardCriticalPointOfIndex lam0)) : T.IsCriticalLayer lam0 (2 * i.1 + 1) :=
  ⟨by omega, by have := i.2; omega⟩

lemma criticalLayerPoint_two_mul_add_one (i : Fin (T.cardCriticalPointOfIndex lam0)) : T.criticalLayerPoint lam0 (T.isCriticalLayer_two_mul_add_one lam0 i) = T.enumByValue lam0 i := by
  unfold NondegenerateHeightFunction.criticalLayerPoint; congr 1; ext; show (2 * i.1 + 1) / 2 = i.1; omega

def criticalLayerEquiv : {m : Fin (2 * T.cardCriticalPointOfIndex lam0 + 1) // T.IsCriticalLayer lam0 m} ≃ T.CriticalPointOfIndex lam0 where
  toFun m := T.enumByValue lam0 ⟨m.1.1 / 2, m.2.2⟩
  invFun p := ⟨⟨2 * ((T.enumByValue lam0).symm p).1 + 1, by have := ((T.enumByValue lam0).symm p).2; omega⟩,
    T.isCriticalLayer_two_mul_add_one lam0 ((T.enumByValue lam0).symm p)⟩
  left_inv m := by
    apply Subtype.ext; apply Fin.ext
    have h1 : (m.1.1 : ℕ) % 2 = 1 := m.2.1
    simp only [Equiv.symm_apply_apply]
    show 2 * (m.1.1 / 2) + 1 = m.1.1
    omega
  right_inv p := by
    show T.enumByValue lam0 ⟨(2 * ((T.enumByValue lam0).symm p).1 + 1) / 2, _⟩ = p
    have : (⟨(2 * ((T.enumByValue lam0).symm p).1 + 1) / 2, by have := ((T.enumByValue lam0).symm p).2; omega⟩ : Fin (T.cardCriticalPointOfIndex lam0)) =
        (T.enumByValue lam0).symm p := Fin.ext (by simp only; omega)
    rw [this, Equiv.apply_symm_apply]

@[simp] lemma criticalLayerEquiv_symm_val (p : T.CriticalPointOfIndex lam0) :
    (((T.criticalLayerEquiv lam0).symm p).1 : ℕ) = 2 * ((T.enumByValue lam0).symm p).1 + 1 := rfl

@[simp] lemma criticalLayerPoint_criticalLayerEquiv_symm (p : T.CriticalPointOfIndex lam0) : T.criticalLayerPoint lam0 ((T.criticalLayerEquiv lam0).symm p).2 = p := by
  show T.criticalLayerPoint lam0 (T.isCriticalLayer_two_mul_add_one lam0 ((T.enumByValue lam0).symm p)) = p
  rw [criticalLayerPoint_two_mul_add_one, Equiv.apply_symm_apply]

variable {T} {lam0}

end NondegenerateHeightFunction

namespace NondegenerateHeightFunction.DescendingDiscData

open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CellularFiltration

variable (F : T.DescendingDiscData lam0) (L : F.CollarLevel) (wd : ∀ p : T.CriticalPointOfIndex lam0, F.BandWidth L.value p)

abbrev topLayer : ℕ := 2 * T.cardCriticalPointOfIndex lam0 + 1

def discClass (p : T.CriticalPointOfIndex lam0) : ↑(levelRelHomology (X := F.topSublevel) (ModuleCat.{0} ℤ) integerCoefficients (F.refinedFiltration L wd) (F.refinedFiltration_subset_succ L wd) (topLayer (T := T) (lam0 := lam0)) lam0) :=
  (homologyMapOfLE (ModuleCat.{0} ℤ) integerCoefficients (X := F.topSublevel) (G := F.refinedFiltration L wd) (hmono := F.refinedFiltration_subset_succ L wd)
      (m := 2 * ((T.enumByValue lam0).symm p).1 + 1 + 1) (N := topLayer (T := T) (lam0 := lam0))
      (by have := ((T.enumByValue lam0).symm p).2; show 2 * ((T.enumByValue lam0).symm p).1 + 1 + 1 ≤ 2 * T.cardCriticalPointOfIndex lam0 + 1; omega) lam0)
    (F.criticalLayerDiscClass L wd (T.isCriticalLayer_two_mul_add_one lam0 ((T.enumByValue lam0).symm p)))

theorem exists_basis_levelRelHomology :
    ∃ B : Module.Basis (T.CriticalPointOfIndex lam0) ℤ
        ↑(levelRelHomology (X := F.topSublevel) (ModuleCat.{0} ℤ) integerCoefficients (F.refinedFiltration L wd) (F.refinedFiltration_subset_succ L wd) (topLayer (T := T) (lam0 := lam0)) lam0),
      ∀ p, B p = F.discClass L wd p := by
  obtain ⟨B, hB⟩ := F.exists_basis_levelRelHomology_criticalLayerDiscClass L wd (topLayer (T := T) (lam0 := lam0))
  refine ⟨B.reindex (T.criticalLayerEquiv lam0), fun p => ?_⟩
  rw [Module.Basis.reindex_apply, hB]
  rfl

end NondegenerateHeightFunction.DescendingDiscData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
