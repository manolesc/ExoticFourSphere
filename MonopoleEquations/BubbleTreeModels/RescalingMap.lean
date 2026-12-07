import MonopoleEquations.BubbleTreeModels.PlateauFunction
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion Uniformity
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace EnergyMeasureConvergence

theorem tendsto_comp_of_tendsto {κ : Type} {l' : Filter κ} {F G : κ → RealFourSpace →L[ℝ] RealFourSpace} {F0 G0 : RealFourSpace →L[ℝ] RealFourSpace}
    (hF : Tendsto F l' (𝓝 F0)) (hG : Tendsto G l' (𝓝 G0)) :
    Tendsto (fun n => (F n).comp (G n)) l' (𝓝 (F0.comp G0)) :=
  (isBoundedBilinearMap_comp.continuous.tendsto (F0, G0)).comp (hF.prodMk_nhds hG)

theorem det_smul_comp (c : ℝ) (A O : RealFourSpace →L[ℝ] RealFourSpace) : (c • A.comp O).det = c ^ 4 * (A.det * O.det) := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, finrank_euclideanSpace, Fintype.card_fin]

theorem rescalingMap_apply (e : Frame) (Z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (w : RealFourSpace) :
    rescalingMap e Z lam pq w = Z + (lam • (e Z).comp (leftRightMulCLM (star pq.1) (star pq.2))) w := rfl

theorem rescalingMap_sub (e : Frame) (Z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (w y : RealFourSpace) :
    rescalingMap e Z lam pq w - rescalingMap e Z lam pq y = lam • e Z (leftRightMulCLM (star pq.1) (star pq.2) (w - y)) := by
  simp only [rescalingMap, map_sub, smul_sub]; abel

end EnergyMeasureConvergence
end MonopoleEquations
