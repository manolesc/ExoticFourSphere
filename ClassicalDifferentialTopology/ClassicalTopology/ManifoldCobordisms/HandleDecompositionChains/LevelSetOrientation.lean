import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.OrientationFrameSign
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.AdaptedChartTransfer

open scoped Manifold Topology ContDiff
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

open ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.RegularValuePreimage

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
  (F : M → ℝ) (b : ℝ) [IsRegularValue n F b]
  (ξ : (x : M) → TangentSpace (𝓡 (n + 1)) x) (hξ : Continuous (fun x => (⟨x, ξ x⟩ : TangentBundle (𝓡 (n + 1)) M)))
  (hpos : ∀ x, F x = b → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) F x (ξ x) ≠ 0) (oW : ContinuousTangentOrientation (n + 1) M)

theorem frameSign_levelOrientation (z : ↥(F ⁻¹' {b})) (f : Fin n → TangentSpace (𝓡 n) z) :
    frameSign (tangentBasis (n := n) z) ((levelOrientation F b ξ hξ hpos oW).toFun z) f =
      frameSign (tangentBasis (n := n + 1) (z : M)) (oW.toFun z) (transverseFrame Subtype.val (fun z : ↥(F ⁻¹' {b}) => ξ z) z f) := by
  classical
  by_cases hli : LinearIndependent ℝ f
  · have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) :=
      (hli.span_eq_top_of_card_eq_finrank' (by simp [finrank_tangentSpace])).ge
    set bf : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) z) := Module.Basis.mk hli hsp with hbf
    have hf : (bf : Fin n → TangentSpace (𝓡 n) z) = f := by rw [hbf]; exact Module.Basis.coe_mk hli hsp
    rw [← hf, frameSign_basis_eq_basisSign, basisSign_levelOrientation]
  · have h1 : (tangentBasis (n := n) z).det f = 0 := AlternatingMap.map_linearDependent _ _ hli
    have h2 : (tangentBasis (n := n + 1) (z : M)).det (transverseFrame Subtype.val (fun z : ↥(F ⁻¹' {b}) => ξ z) z f) = 0 := by
      refine AlternatingMap.map_linearDependent _ _ fun hli' => hli ?_
      have htail : LinearIndependent ℝ (fun i => mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(F ⁻¹' {b}) → M) z (f i)) := by
        have := hli'.comp Fin.succ (Fin.succ_injective _)
        simpa [transverseFrame, Function.comp_def] using this
      exact LinearIndependent.of_comp (mfderiv (𝓡 n) (𝓡 (n + 1)) (Subtype.val : ↥(F ⁻¹' {b}) → M) z).toLinearMap htail
    unfold frameSign
    rw [h1, h2, realSign_zero, mul_zero, mul_zero]

section

variable {r s : ℕ} {P Q : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin r)) P] [IsManifold (𝓡 r) ∞ P]
  [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin s)) Q] [IsManifold (𝓡 s) ∞ Q]

def levelPairFrame (φ : P → ↥(F ⁻¹' {b})) (ψ : Q → ↥(F ⁻¹' {b})) (hn : r + s = n) (p : P) (q : Q) :
    Fin (n + 1) → TangentSpace (𝓡 (n + 1)) ((φ p : ↥(F ⁻¹' {b})) : M) :=
  transverseFrame Subtype.val (fun z : ↥(F ⁻¹' {b}) => ξ z) (φ p) fun i =>
    Fin.append (fun i => mfderiv (𝓡 r) (𝓡 n) φ p (tangentBasis p i)) (fun j => mfderiv (𝓡 s) (𝓡 n) ψ q (tangentBasis q j)) (Fin.cast hn.symm i)

theorem intersectionSign_levelOrientation (oP : ContinuousTangentOrientation r P) (oQ : ContinuousTangentOrientation s Q)
    (φ : P → ↥(F ⁻¹' {b})) (ψ : Q → ↥(F ⁻¹' {b})) (hn : r + s = n) (p : P) (q : Q) :
    intersectionSign oP oQ (levelOrientation F b ξ hξ hpos oW) φ ψ hn p q =
      basisSign (tangentBasis p) (oP.toFun p) * basisSign (tangentBasis q) (oQ.toFun q) *
        frameSign (tangentBasis (n := n + 1) ((φ p : ↥(F ⁻¹' {b})) : M)) (oW.toFun (φ p)) (levelPairFrame F b ξ φ ψ hn p q) := by
  unfold intersectionSign levelPairFrame
  rw [← frameSign_levelOrientation F b ξ hξ hpos oW (φ p), frameSign, mul_assoc]

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
