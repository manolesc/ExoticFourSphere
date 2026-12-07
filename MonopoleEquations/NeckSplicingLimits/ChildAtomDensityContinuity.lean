import MonopoleEquations.NeckSplicingLimits.BlowUpSequencesEnergyAtoms
import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChildAtomRescaling
variable {r s : ℕ}

theorem det_ne_zero_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (hL : L.IsInvertible) : L.det ≠ 0 := by
  obtain ⟨Le, rfl⟩ := hL
  exact (LinearEquiv.isUnit_det' Le.toLinearEquiv).ne_zero

theorem continuousOn_coframe {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) : ContinuousOn e.coframe W := by
  intro x hx
  obtain ⟨L, hL⟩ := he.isInvertible x hx
  have h1 : ContinuousAt e x := (he.contDiffOn.continuousOn.continuousAt (he.isOpen.mem_nhds hx))
  have h2 : ContinuousAt ContinuousLinearMap.inverse (e x) := by
    rw [← hL]; exact (contDiffAt_map_inverse (n := 0) L).continuousAt
  exact (h2.comp h1).continuousWithinAt

theorem contDiffOn_basisVector {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) (i : Fin 4) :
    ContDiffOn ℝ ∞ (e.basisVector i) W :=
  he.contDiffOn.clm_apply contDiffOn_const

theorem continuousOn_directionalDeriv {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : RealFourSpace → F} (hf : ContDiffOn ℝ ∞ f W) (i : Fin 4) :
    ContinuousOn (e.directionalDeriv i f) W :=
  (hf.continuousOn_fderiv_of_isOpen he.isOpen (by simp)).clm_apply (contDiffOn_basisVector he i).continuousOn

theorem continuousOn_structureCoeff {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) (i j k : Fin 4) :
    ContinuousOn (e.structureCoeff i j k) W := by
  have hl : ContinuousOn (fun y => VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) y) W := by
    simp only [VectorField.lieBracket]
    exact (continuousOn_directionalDeriv he (contDiffOn_basisVector he j) i).sub (continuousOn_directionalDeriv he (contDiffOn_basisVector he i) j)
  exact (continuous_apply k).comp_continuousOn
    ((PiLp.continuous_ofLp 2 _).comp_continuousOn ((continuousOn_coframe he).clm_apply hl))

theorem continuousOn_fieldStrength {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContinuousOn (fieldStrength e A) W := by
  have comp : ∀ j, ContDiffOn ℝ ∞ (fun z => A z j) W := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp_contDiffOn hA
  have cj : ∀ j, ContinuousOn (fun z => A z j) W := fun j => (comp j).continuousOn
  unfold fieldStrength
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun m => ?_)
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun n => ?_)
  have hbr : ContinuousOn (fun y => InfinitesimalGaugeAlgebra.bracket (A y m) (A y n)) W :=
    (InfinitesimalGaugeAlgebra.bracket.continuous.comp_continuousOn (cj m)).clm_apply (cj n)
  have hs : ContinuousOn (fun y => ∑ k, e.structureCoeff m n k y • A y k) W :=
    continuousOn_finsetSum _ fun k _ => (continuousOn_structureCoeff he m n k).smul (cj k)
  exact (((continuousOn_directionalDeriv he (comp n) m).sub (continuousOn_directionalDeriv he (comp m) n)).add hbr).sub hs

theorem continuousOn_antiSelfDualEnergyDensity {e : Frame} {W : Set RealFourSpace} (he : e.IsSmoothOn W) {A : GaugePotential r s}
    (hA : ContDiffOn ℝ ∞ A W) : ContinuousOn (antiSelfDualEnergyDensity e A) W := by
  unfold antiSelfDualEnergyDensity antiSelfDualFieldStrength
  exact (((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp_continuousOn (continuousOn_fieldStrength he hA)).norm).pow 2

theorem continuousOn_volumeDensity {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContinuousOn e.volumeDensity U := by
  unfold Frame.volumeDensity
  exact ((ContinuousLinearMap.continuous_det.comp_continuousOn he.contDiffOn.continuousOn).abs).inv₀
    fun x hx => abs_ne_zero.2 (det_ne_zero_of_isInvertible (he.isInvertible x hx))

theorem antiSelfDualEnergyDensity_nonneg (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : 0 ≤ antiSelfDualEnergyDensity e A x := by
  unfold antiSelfDualEnergyDensity; positivity

theorem antiSelfDualEnergyCoordDensity_nonneg (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : 0 ≤ antiSelfDualEnergyCoordDensity e A x := by
  unfold antiSelfDualEnergyCoordDensity Frame.volumeDensity; exact mul_nonneg (antiSelfDualEnergyDensity_nonneg e A x) (by positivity)

theorem continuous_rescalingMap (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) : Continuous (rescalingMap e z lam pq) := by
  unfold rescalingMap
  exact continuous_const.add
    (((e z).continuous.comp (leftRightMulCLM (star pq.1) (star pq.2)).continuous).const_smul lam)

theorem exists_eventually_norm_sub_le_of_tendstoSmoothLocally {ι : Type} {l : Filter ι} {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame}
    (h : TendstoSmoothLocally l U e e') {x : RealFourSpace} (hx : x ∈ U) :
    ∃ ρ > 0, ∀ ε > 0, ∀ᶠ n in l, ∀ y ∈ ball x ρ, ‖e n y - e' y‖ ≤ ε := by
  obtain ⟨ρ, hρ, hc⟩ := h.tendsto_iteratedFDeriv x hx 0
  refine ⟨ρ, hρ, fun ε hε => (hc ε hε).mono fun n hn y hy => ?_⟩
  have := hn.2 0 le_rfl y hy
  rwa [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at this

theorem tendstoUniformlyOn_abs_det_mul_volumeDensity {ι : Type} {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace}
    {e : ι → Frame} {e' : Frame} {x₀ : RealFourSpace} {ρ R : ℝ} {ψ : ι → RealFourSpace → RealFourSpace}
    (hL : Tendsto L l (𝓝 L₀)) (hρ : 0 < ρ)
    (he : ∀ ε > 0, ∀ᶠ n in l, ∀ y ∈ ball x₀ ρ, ‖e n y - e' y‖ ≤ ε) (he' : ContinuousAt e' x₀)
    (hmap : ∀ δ > 0, ∀ᶠ n in l, MapsTo (ψ n) (ball 0 R) (ball x₀ δ)) (hdet : (e' x₀).det ≠ 0) :
    TendstoUniformlyOn (fun n y => |(L n).det| * (e n).volumeDensity (ψ n y)) (fun _ => |L₀.det| * e'.volumeDensity x₀) l
      (ball 0 R) := by
  let Φ : (RealFourSpace →L[ℝ] RealFourSpace) × (RealFourSpace →L[ℝ] RealFourSpace) → ℝ := fun p => |p.1.det| * |p.2.det|⁻¹
  have hΦ : ContinuousAt Φ (L₀, e' x₀) := by
    refine ((ContinuousLinearMap.continuous_det.comp continuous_fst).abs.continuousAt).mul ?_
    exact ((ContinuousLinearMap.continuous_det.comp continuous_snd).abs.continuousAt).inv₀
      (abs_ne_zero.2 hdet)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.continuousAt_iff.1 hΦ ε hε
  obtain ⟨δ₁, hδ₁, hδe⟩ := Metric.continuousAt_iff.1 he' (δ / 2) (by positivity)
  have h1 : ∀ᶠ n in l, dist (L n) L₀ < δ := (Metric.tendsto_nhds.1 hL) δ hδ
  have h2 := hmap (min δ₁ ρ) (lt_min hδ₁ hρ)
  have h3 := he (δ / 4) (by positivity)
  filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
  intro y hy
  have hψ := hn2 hy
  have hψ1 : dist (ψ n y) x₀ < δ₁ := lt_of_lt_of_le (mem_ball.1 hψ) (min_le_left _ _)
  have hψ2 : ψ n y ∈ ball x₀ ρ := mem_ball.2 (lt_of_lt_of_le (mem_ball.1 hψ) (min_le_right _ _))
  have k1 := hn3 (ψ n y) hψ2
  have k2 := hδe hψ1
  rw [dist_eq_norm] at k2
  have k3 : dist (e n (ψ n y)) (e' x₀) < δ := by
    rw [dist_eq_norm]
    calc ‖e n (ψ n y) - e' x₀‖ = ‖(e n (ψ n y) - e' (ψ n y)) + (e' (ψ n y) - e' x₀)‖ := by
          congr 1; abel
      _ ≤ ‖e n (ψ n y) - e' (ψ n y)‖ + ‖e' (ψ n y) - e' x₀‖ := norm_add_le _ _
      _ < δ := by linarith
  have k4 : dist (L n, e n (ψ n y)) (L₀, e' x₀) < δ := by
    rw [Prod.dist_eq]; exact max_lt hn1 k3
  have := hδΦ k4
  rw [dist_comm]
  simpa [Φ, Frame.volumeDensity] using this

end ChildAtomRescaling
end MonopoleEquations
