import MonopoleEquations.ThinTubeGluing.LinearizedGaugeCoefficients
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LinearizedGaugeCoefficients
variable (y : Fin 4 → ℝ) (Xi : RealFourSpace × MatterSpace → MatterSpace →L[ℝ] GaugeAlgebra)

theorem sub_mem_seedSlice {x : RealFourSpace} {a b : MatterSpace} (ha : a ∈ seedSlice y x) (hb : b ∈ seedSlice y x) : a - b ∈ seedSlice y x := by
  intro η
  rw [inner_sub_right, ha η, hb η, sub_zero]

theorem infinitesimalGaugeAction_snd (e : Frame) (c : RealFourSpace → FieldSpace) (ξ : RealFourSpace → GaugeAlgebra) (x : RealFourSpace) :
    (infinitesimalGaugeAction e c ξ x).snd = infinitesimalRepresentation (ξ x) (c x).snd := rfl

theorem infinitesimalGaugeAction_fst (e : Frame) (c : RealFourSpace → FieldSpace) (ξ : RealFourSpace → GaugeAlgebra) (x : RealFourSpace) (i : Fin 4) :
    (infinitesimalGaugeAction e c ξ x).fst i = -(fderiv ℝ ξ x (e.basisVector i x) + InfinitesimalGaugeAlgebra.bracket ((c x).fst i) (ξ x)) := rfl

theorem eq_neg_infinitesimalGaugeAlongField_of_mem_seedSlice {c v : RealFourSpace → FieldSpace} {e : Frame} {ξ : RealFourSpace → GaugeAlgebra} {x : RealFourSpace}
    (hXi : ∀ φ, φ - infinitesimalRepresentation (Xi (x, (c x).snd - rotatingSeedOfType y x) φ) (rotatingSeedOfType y x + ((c x).snd - rotatingSeedOfType y x)) ∈ seedSlice y x)
    (hco : ∀ η : GaugeAlgebra, infinitesimalRepresentation η (rotatingSeedOfType y x + ((c x).snd - rotatingSeedOfType y x)) ∈ seedSlice y x → η = 0)
    (hc : (c x).snd - rotatingSeedOfType y x ∈ seedSlice y x) (hcv : ((c + v) x).snd - rotatingSeedOfType y x ∈ seedSlice y x) :
    ξ x = -infinitesimalGaugeAlongField y Xi c x ((v - infinitesimalGaugeAction e c ξ) x).snd := by
  have hsd : rotatingSeedOfType y x + ((c x).snd - rotatingSeedOfType y x) = (c x).snd := add_sub_cancel _ _
  rw [hsd] at hXi hco
  have hφ : (v x).snd ∈ seedSlice y x := by
    have := sub_mem_seedSlice y hcv hc
    convert this using 1
    simp [Pi.add_apply]
  set p := ((v - infinitesimalGaugeAction e c ξ) x).snd with hp
  have hp' : p = (v x).snd - infinitesimalRepresentation (ξ x) (c x).snd := by
    simp [hp, Pi.sub_apply, infinitesimalGaugeAction_snd]
  have h2 := sub_mem_seedSlice y hφ (hXi p)
  have h3 : (v x).snd - (p - infinitesimalRepresentation (Xi (x, (c x).snd - rotatingSeedOfType y x) p) (c x).snd) =
      infinitesimalRepresentation (ξ x + Xi (x, (c x).snd - rotatingSeedOfType y x) p) (c x).snd := by
    rw [hp', map_add, add_apply]
    abel
  rw [h3] at h2
  have h4 := hco _ h2
  show ξ x = -Xi (x, (c x).snd - rotatingSeedOfType y x) p
  exact eq_neg_of_add_eq_zero_left h4

theorem eq_firstOrderOp_of_eq_neg_infinitesimalGauge {c v : RealFourSpace → FieldSpace} {e : Frame} {ξ : RealFourSpace → GaugeAlgebra} {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace}
    (hx : x ∈ U) (hXd : DifferentiableAt ℝ (infinitesimalGaugeAlongField y Xi c) x)
    (hpd : DifferentiableAt ℝ (v - infinitesimalGaugeAction e c ξ) x)
    (hξ : ∀ x' ∈ U, ξ x' = -infinitesimalGaugeAlongField y Xi c x' ((v - infinitesimalGaugeAction e c ξ) x').snd) :
    v x = firstOrderOp (firstOrderCoefficient y Xi c e) (zerothOrderCoefficient y Xi c e) (v - infinitesimalGaugeAction e c ξ) x := by
  set p := v - infinitesimalGaugeAction e c ξ with hpdef
  have hev : ξ =ᶠ[𝓝 x] fun x' => -infinitesimalGaugeAlongField y Xi c x' (matterProjection (p x')) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun x' hx' => hξ x' hx'
  have hq : HasFDerivAt (fun x' => matterProjection (p x')) (matterProjection.comp (fderiv ℝ p x)) x :=
    matterProjection.hasFDerivAt.comp x hpd.hasFDerivAt
  have hd := (hXd.hasFDerivAt.clm_apply hq).neg
  have hfd : fderiv ℝ ξ x = -((infinitesimalGaugeAlongField y Xi c x).comp (matterProjection.comp (fderiv ℝ p x)) +
      (fderiv ℝ (infinitesimalGaugeAlongField y Xi c) x).flip (matterProjection (p x))) := by
    rw [hev.fderiv_eq]; exact hd.fderiv
  have hξx : ξ x = -infinitesimalGaugeAlongField y Xi c x (matterProjection (p x)) := hξ x hx
  have hv : v x = p x + infinitesimalGaugeAction e c ξ x := by simp [hpdef]
  rw [hv, firstOrderOp, firstOrderCoefficient_apply, zerothOrderCoefficient_apply]
  have key : infinitesimalGaugeAction e c ξ x = connectionInclusion (WithLp.toLp 2 fun i => infinitesimalGaugeAlongField y Xi c x ((fderiv ℝ p x (e.basisVector i x)).snd)) +
      (connectionInclusion (WithLp.toLp 2 fun i => fderiv ℝ (infinitesimalGaugeAlongField y Xi c) x (e.basisVector i x) (p x).snd +
        InfinitesimalGaugeAlgebra.bracket ((c x).fst i) (infinitesimalGaugeAlongField y Xi c x (p x).snd)) - matterInclusion (infinitesimalRepresentation (infinitesimalGaugeAlongField y Xi c x (p x).snd) (c x).snd)) := by
    refine (WithLp.ext_iff _).2 (Prod.ext ?_ ?_)
    · refine (WithLp.ext_iff _).2 (funext fun i => ?_)
      have h1 := infinitesimalGaugeAction_fst e c ξ x i
      simp [connectionInclusion, matterInclusion, orthogonalSumProd, hfd, hξx, matterProjection] at h1 ⊢
      rw [h1]; abel
    · simp [connectionInclusion, matterInclusion, orthogonalSumProd, infinitesimalGaugeAction_snd, hξx, matterProjection]
  rw [key]
  abel

end LinearizedGaugeCoefficients
end MonopoleEquations
