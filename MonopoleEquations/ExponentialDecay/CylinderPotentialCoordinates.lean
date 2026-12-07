import MonopoleEquations.ExponentialDecay.ExpBoundedCylinderCalculus
import MonopoleEquations.ExponentialDecay.HalfCylinderSolutions
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderExpBoundedPotentials
open PlanarFieldEquations

theorem exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1 / 2)
  nlinarith

theorem five_half_lt_exp_one : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9

theorem isSmoothPositiveOn_mono {m : WarpedMetric} {U V : Set ℂ} (h : m.IsSmoothPositiveOn U) (hV : IsOpen V) (hVU : V ⊆ U) : m.IsSmoothPositiveOn V :=
  ⟨hV, h.contDiffOn_logConformalFactor.mono hVU, h.contDiffOn_firstFiberWarp.mono hVU, h.contDiffOn_secondFiberWarp.mono hVU, fun z hz => h.fiberWarps_pos z (hVU hz)⟩

theorem conformalCoordChange_mono {U V U' V' : Set ℂ} {m m' : WarpedMetric} {ψ : ℂ → ℂ} {α : ℂ → ℝ} (h : ConformalCoordChange U m U' m' ψ α)
    (hV : IsOpen V) (hVU : V ⊆ U) (hV' : IsOpen V') (hV'U : V' ⊆ U') (hmap : MapsTo ψ V V') :
    ConformalCoordChange V m V' m' ψ α where
  isSmoothPositiveOn_source := isSmoothPositiveOn_mono h.isSmoothPositiveOn_source hV hVU
  isSmoothPositiveOn_target := isSmoothPositiveOn_mono h.isSmoothPositiveOn_target hV' hV'U
  differentiableOn := h.differentiableOn.mono hVU
  mapsTo := hmap
  contDiffOn_arg := h.contDiffOn_arg.mono hVU
  deriv_eq := fun z hz => h.deriv_eq z (hVU hz)
  firstFiberWarp_eq := fun z hz => h.firstFiberWarp_eq z (hVU hz)
  secondFiberWarp_eq := fun z hz => h.secondFiberWarp_eq z (hVU hz)

theorem complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem continuous_complexCoord : Continuous planeComplexCoord := by
  have : planeComplexCoord = fun x : RealFourSpace => ((x 0 : ℝ) : ℂ) + ((x 2 : ℝ) : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [planeComplexCoord]
  rw [this]; fun_prop

theorem gaugeAction_congr {m : WarpedMetric} {g g' : ℂ → GaugeAmbientAlgebra 2 2} {c c' : ℂ → FieldSpace} {z : ℂ} (hg : g =ᶠ[𝓝 z] g')
    (hc : c z = c' z) : planarGaugeAction m g c z = planarGaugeAction m g' c' z := by
  have ht : Tendsto planeComplexCoord (𝓝 (complexEmbedding z)) (𝓝 z) := by
    have := continuous_complexCoord.tendsto (complexEmbedding z); rwa [complexCoord_complexEmbedding] at this
  have h1 : (fun x => g (planeComplexCoord x)) =ᶠ[𝓝 (complexEmbedding z)] (fun x => g' (planeComplexCoord x)) := hg.comp_tendsto ht
  have h2 : g z = g' z := hg.eq_of_nhds
  have e1 : ∀ i, m.orthonormalFrame.directionalDeriv i (fun x => g (planeComplexCoord x)) (complexEmbedding z) = m.orthonormalFrame.directionalDeriv i (fun x => g' (planeComplexCoord x)) (complexEmbedding z) :=
    fun i => by unfold Frame.directionalDeriv; rw [h1.fderiv_eq]
  have e2 : g (planeComplexCoord (complexEmbedding z)) = g' (planeComplexCoord (complexEmbedding z)) := by rw [complexCoord_complexEmbedding]; exact h2
  have e3 : liftedPotential c (complexEmbedding z) = liftedPotential c' (complexEmbedding z) := by unfold liftedPotential; rw [complexCoord_complexEmbedding, hc]
  unfold planarGaugeAction gaugeTransform
  rw [e3, h2, hc]
  congr 3
  funext i
  rw [e1 i]; simp only [e2]

def potentialCoord (i : Fin 4) : FieldSpace →L[ℝ] GaugeAlgebra := PiLp.proj 2 (fun _ : Fin 4 => GaugeAlgebra) i ∘L orthogonalSumFst _ _

def spinorCoord : FieldSpace →L[ℝ] MatterSpace := orthogonalSumSnd _ _

theorem potentialCoord_apply (i : Fin 4) (x : FieldSpace) : potentialCoord i x = x.fst i := rfl
theorem spinorCoord_apply (x : FieldSpace) : spinorCoord x = x.snd := rfl
theorem fst_add_apply (x y : FieldSpace) (i : Fin 4) : (x + y).fst i = x.fst i + y.fst i := by
  rw [← potentialCoord_apply, map_add]; rfl
theorem snd_add (x y : FieldSpace) : (x + y).snd = x.snd + y.snd := by
  rw [← spinorCoord_apply, map_add]; rfl

theorem imaginaryUnits_one_mul_self : (imaginaryUnits 1 * imaginaryUnits 1 : ℍ) = -1 := by
  ext <;> simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> simp [quaternionMk]

theorem imaginaryUnitGauge_mul_self : imaginaryUnitGauge * imaginaryUnitGauge = ((fun _ => (-1 : ℍ)), (1 : Fin 2 → ℂ)) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i <;> simp [imaginaryUnitGauge, imaginaryUnits_one_mul_self]
  · simp [imaginaryUnitGauge]

theorem imaginaryUnitGauge_mul_self_commute (x : GaugeAmbientAlgebra 2 2) : imaginaryUnitGauge * imaginaryUnitGauge * x = x * (imaginaryUnitGauge * imaginaryUnitGauge) := by
  rw [imaginaryUnitGauge_mul_self]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp

end CylinderExpBoundedPotentials
end MonopoleEquations
