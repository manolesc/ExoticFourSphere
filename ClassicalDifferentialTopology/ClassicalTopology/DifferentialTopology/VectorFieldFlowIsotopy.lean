import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.IntersectionNumber
import ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow.FlowDiffeomorphism

noncomputable section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

namespace SmoothIdentityIsotopy

variable {n : ℕ} {V : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]

section

variable [T2Space V] [CompactSpace V] [IsManifold (𝓡 n) ∞ V]
  (X : (v : V) → TangentSpace (𝓡 n) v)
  (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun v => (⟨v, X v⟩ : TangentBundle (𝓡 n) V)))

include hX in
theorem exists_isMIntegralCurve_of_compactSpace : ∀ v : V, ∃ γ : ℝ → V, γ 0 = v ∧ IsMIntegralCurve γ X :=
  VectorFieldFlow.exists_isMIntegralCurve_of_compactSpace (hX.of_le (by simp))

def ofVectorField : SmoothIdentityIsotopy n V where
  toFun t := VectorFieldFlow.flowDiffeomorph (exists_isMIntegralCurve_of_compactSpace X hX) hX (by simp) t
  map_zero := by
    ext v
    exact VectorFieldFlow.flow_zero (hc := exists_isMIntegralCurve_of_compactSpace X hX) v
  contMDiff := by
    have h := VectorFieldFlow.contMDiff_flow_uncurry (hc := exists_isMIntegralCurve_of_compactSpace X hX) hX (by simp)
    exact h.comp (contMDiff_snd.prodMk contMDiff_fst)
  contMDiff_symm := by
    have h := VectorFieldFlow.contMDiff_flow_uncurry (hc := exists_isMIntegralCurve_of_compactSpace X hX) hX (by simp)
    have hneg : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ (fun p : V × ℝ => ((-p.2, p.1) : ℝ × V)) :=
      (contMDiff_iff_contDiff.mpr contDiff_neg |>.comp contMDiff_snd).prodMk contMDiff_fst
    exact h.comp hneg

theorem ofVectorField_apply (t : ℝ) (v : V) :
    (ofVectorField X hX).toFun t v = VectorFieldFlow.flow (exists_isMIntegralCurve_of_compactSpace X hX) t v := rfl

theorem isMIntegralCurve_ofVectorField (v : V) :
    IsMIntegralCurve (fun t => (ofVectorField X hX).toFun t v) X :=
  VectorFieldFlow.isMIntegralCurve_flow (hc := exists_isMIntegralCurve_of_compactSpace X hX) v

end

section

variable (H H' : SmoothIdentityIsotopy n V)

protected def trans : SmoothIdentityIsotopy n V where
  toFun t := (H.toFun t).trans (H'.toFun t)
  map_zero := by
    ext v; simp [H.map_zero, H'.map_zero]
  contMDiff := by
    have h1 := H.contMDiff
    have h2 := H'.contMDiff
    exact h2.comp (h1.prodMk contMDiff_snd)
  contMDiff_symm := by
    have h1 := H.contMDiff_symm
    have h2 := H'.contMDiff_symm
    exact h1.comp (h2.prodMk contMDiff_snd)

@[simp] theorem trans_apply (t : ℝ) (v : V) :
    (SmoothIdentityIsotopy.trans H H').toFun t v = H'.toFun t (H.toFun t v) := rfl

end

end SmoothIdentityIsotopy

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
