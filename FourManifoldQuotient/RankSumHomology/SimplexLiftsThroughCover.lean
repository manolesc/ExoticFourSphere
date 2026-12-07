import FourManifoldQuotient.RankSumHomology.AlternatingLengthSum
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.FundamentalGroupFirstHomology
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open CategoryTheory Simplicial Opposite
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularSimplex ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

namespace FourManifoldQuotient
namespace DoubleCoverTransfer

instance instSimplyConnectedSpaceStdSimplex (n : ℕ) : SimplyConnectedSpace (stdSimplex ℝ (Fin (n + 1))) := by
  haveI : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, (stdSimplex.vertex 0).2⟩
  exact SimplyConnectedSpace.ofContractible _

instance instLocallyPathConnectedSpaceStdSimplex (n : ℕ) : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace

variable {Y B : Type} [TopologicalSpace Y] [TopologicalSpace B] {p : Y → B}

def topCatHom (hp : IsCoveringMap p) : topCatObj Y ⟶ topCatObj B := TopCat.ofHom ⟨p, hp.continuous⟩

noncomputable abbrev mapSimplex (hp : IsCoveringMap p) {n : ℕ} (s : Simplex (topCatObj Y) n) : Simplex (topCatObj B) n :=
  (TopCat.toSSet.map (topCatHom hp)).app (op ⦋n⦌) s

theorem mapSimplex_toContinuousMap_apply (hp : IsCoveringMap p) {n : ℕ} (s : Simplex (topCatObj Y) n) (x : stdSimplex ℝ (Fin (n + 1))) :
    (mapSimplex hp s).toContinuousMap x = p (s.toContinuousMap x) := rfl

theorem mapSimplex_face (hp : IsCoveringMap p) {n : ℕ} (i : Fin (n + 2)) (s : Simplex (topCatObj Y) (n + 1)) :
    mapSimplex hp ((TopCat.toSSet.obj (topCatObj Y)).δ i s) = (TopCat.toSSet.obj (topCatObj B)).δ i (mapSimplex hp s) := by
  apply Simplex.ext; ext x; rfl

theorem eq_of_mapSimplex_eq_of_apply_eq (hp : IsCoveringMap p) {n : ℕ} {s s' : Simplex (topCatObj Y) n} (h : mapSimplex hp s = mapSimplex hp s')
    (x : stdSimplex ℝ (Fin (n + 1))) (hx : s.toContinuousMap x = s'.toContinuousMap x) : s = s' := by
  apply Simplex.ext
  have he : p ∘ (s.toContinuousMap : _ → Y) = p ∘ (s'.toContinuousMap : _ → Y) := by
    funext y
    have := congrArg (fun σ : Simplex (topCatObj B) n => σ.toContinuousMap y) h
    exact this
  exact ContinuousMap.ext (congrFun (hp.eq_of_comp_eq s.toContinuousMap.continuous s'.toContinuousMap.continuous he x hx))

theorem exists_mapSimplex_eq_and_apply_eq (hp : IsCoveringMap p) {n : ℕ} (σ : Simplex (topCatObj B) n)
    (x : stdSimplex ℝ (Fin (n + 1))) (y : Y) (hy : p y = σ.toContinuousMap x) :
    ∃ s : Simplex (topCatObj Y) n, mapSimplex hp s = σ ∧ s.toContinuousMap x = y := by
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts (σ.toContinuousMap : C(_, B)) x y hy
  refine ⟨Simplex.ofContinuousMap (X := topCatObj Y) F, ?_, ?_⟩
  · apply Simplex.ext; ext z
    rw [mapSimplex_toContinuousMap_apply, Simplex.toContinuousMap_ofContinuousMap]
    exact congrFun hF z
  · rw [Simplex.toContinuousMap_ofContinuousMap]; exact hF0

def simplexFiber (hp : IsCoveringMap p) {n : ℕ} (σ : Simplex (topCatObj B) n) : Set (Simplex (topCatObj Y) n) :=
  {s | mapSimplex hp s = σ}

theorem ncard_simplexFiber (hp : IsCoveringMap p) (hfib : ∀ b, (p ⁻¹' {b}).ncard = 2) {n : ℕ}
    (σ : Simplex (topCatObj B) n) : (simplexFiber hp σ).ncard = 2 := by
  rw [← hfib (σ.toContinuousMap (stdSimplex.vertex 0))]
  refine Set.ncard_congr (fun s _ => s.toContinuousMap (stdSimplex.vertex 0)) ?_ ?_ ?_
  · intro s hs
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [← mapSimplex_toContinuousMap_apply hp, show mapSimplex hp s = σ from hs]
  · intro s s' hs hs' he
    exact eq_of_mapSimplex_eq_of_apply_eq hp (hs.trans hs'.symm) _ he
  · intro y hy
    obtain ⟨s, hs, hsy⟩ := exists_mapSimplex_eq_and_apply_eq hp σ _ y hy
    exact ⟨s, hs, hsy⟩

theorem simplexFiber_finite (hp : IsCoveringMap p) (hfib : ∀ b, (p ⁻¹' {b}).ncard = 2) {n : ℕ}
    (σ : Simplex (topCatObj B) n) : (simplexFiber hp σ).Finite :=
  Set.finite_of_ncard_ne_zero (by rw [ncard_simplexFiber hp hfib]; norm_num)

noncomputable def simplexFiberFinset (hp : IsCoveringMap p) (hfib : ∀ b, (p ⁻¹' {b}).ncard = 2) {n : ℕ}
    (σ : Simplex (topCatObj B) n) : Finset (Simplex (topCatObj Y) n) :=
  (simplexFiber_finite hp hfib σ).toFinset

theorem mem_simplexFiberFinset (hp : IsCoveringMap p) (hfib : ∀ b, (p ⁻¹' {b}).ncard = 2) {n : ℕ}
    (σ : Simplex (topCatObj B) n) (s : Simplex (topCatObj Y) n) : s ∈ simplexFiberFinset hp hfib σ ↔ mapSimplex hp s = σ := by
  simp [simplexFiberFinset, simplexFiber]

theorem card_simplexFiberFinset (hp : IsCoveringMap p) (hfib : ∀ b, (p ⁻¹' {b}).ncard = 2) {n : ℕ}
    (σ : Simplex (topCatObj B) n) : (simplexFiberFinset hp hfib σ).card = 2 := by
  rw [simplexFiberFinset, ← Set.ncard_eq_toFinset_card _ (simplexFiber_finite hp hfib σ), ncard_simplexFiber hp hfib]

theorem mapSimplex_surjective (hp : IsCoveringMap p) (hfib : ∀ b, (p ⁻¹' {b}).ncard = 2) (n : ℕ) :
    Function.Surjective (mapSimplex hp (n := n)) := by
  intro σ
  obtain ⟨s, hs⟩ := Finset.card_pos.1 (by rw [card_simplexFiberFinset hp hfib]; norm_num : 0 < (simplexFiberFinset hp hfib σ).card)
  exact ⟨s, (mem_simplexFiberFinset hp hfib σ s).1 hs⟩

theorem bijOn_face_simplexFiberFinset (hp : IsCoveringMap p) (hfib : ∀ b, (p ⁻¹' {b}).ncard = 2) {n : ℕ}
    (i : Fin (n + 2)) (σ : Simplex (topCatObj B) (n + 1)) :
    Set.BijOn (fun s => (TopCat.toSSet.obj (topCatObj Y)).δ i s) (simplexFiberFinset hp hfib σ)
      (simplexFiberFinset hp hfib ((TopCat.toSSet.obj (topCatObj B)).δ i σ)) := by
  have hx : ∀ (s : Simplex (topCatObj Y) (n + 1)) (z : stdSimplex ℝ (Fin (n + 1))),
      Simplex.toContinuousMap (n := n) ((TopCat.toSSet.obj (topCatObj Y)).δ i s) z =
        s.toContinuousMap (stdSimplex.map (SimplexCategory.δ i) z) :=
    fun s z => Simplex.toContinuousMap_map _ _ _
  refine ⟨fun s hs => ?_, fun s hs s' hs' he => ?_, fun t ht => ?_⟩
  · rw [Finset.mem_coe, mem_simplexFiberFinset] at hs ⊢
    rw [mapSimplex_face, hs]
  · rw [Finset.mem_coe, mem_simplexFiberFinset] at hs hs'
    refine eq_of_mapSimplex_eq_of_apply_eq hp (hs.trans hs'.symm) (stdSimplex.map (SimplexCategory.δ i) (stdSimplex.vertex 0)) ?_
    rw [← hx, ← hx]; exact congrArg (fun τ : Simplex (topCatObj Y) n => τ.toContinuousMap (stdSimplex.vertex 0)) he
  · rw [Finset.mem_coe, mem_simplexFiberFinset] at ht
    have hy : p (Simplex.toContinuousMap (n := n) t (stdSimplex.vertex 0)) = σ.toContinuousMap (stdSimplex.map (SimplexCategory.δ i) (stdSimplex.vertex 0)) := by
      rw [← mapSimplex_toContinuousMap_apply hp, ht]; exact Simplex.toContinuousMap_map _ _ _
    obtain ⟨s, hs, hsy⟩ := exists_mapSimplex_eq_and_apply_eq hp σ _ _ hy
    refine ⟨s, by rw [Finset.mem_coe, mem_simplexFiberFinset]; exact hs, ?_⟩
    refine eq_of_mapSimplex_eq_of_apply_eq hp (by rw [mapSimplex_face, hs, ht]) (stdSimplex.vertex 0) ?_
    rw [hx, hsy]

end DoubleCoverTransfer
end FourManifoldQuotient
