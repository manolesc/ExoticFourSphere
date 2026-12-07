import MonopoleEquations.RadialAndCylinderGauges.RadialGaugeCurvatureIntegral
import MonopoleEquations.RoundFourSphere.ParallelTransportProperties
import MonopoleEquations.RoundFourSphere.ParallelTransportSmoothness
open scoped ContDiff Topology
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace RadialGaugeOnDisc
open PlanarFieldEquations

def radialComponent (z₀ : ℂ) (a b : ℂ → GaugeAlgebra) (p : ℝ × ℂ) : GaugeAlgebra :=
  (p.2 - z₀).re • a (z₀ + p.1 • (p.2 - z₀)) + (p.2 - z₀).im • b (z₀ + p.1 • (p.2 - z₀))

def radialGauge (z₀ : ℂ) (a b : ℂ → GaugeAlgebra) (z : ℂ) : GaugeAmbientAlgebra 2 2 := star (parallelTransport fun σ => radialComponent z₀ a b (σ, z))

def raySegmentDomain (z₀ : ℂ) (ρ : ℝ) : Set (ℝ × ℂ) := {p | z₀ + p.1 • (p.2 - z₀) ∈ ball z₀ ρ ∧ p.2 ∈ ball z₀ ρ}

variable {z₀ : ℂ} {ρ : ℝ} {a b : ℂ → GaugeAlgebra}

theorem isOpen_raySegmentDomain : IsOpen (raySegmentDomain z₀ ρ) :=
  (isOpen_ball.preimage (by fun_prop)).inter (isOpen_ball.preimage continuous_snd)

theorem icc_prod_ball_subset_raySegmentDomain : Icc (0 : ℝ) 1 ×ˢ ball z₀ ρ ⊆ raySegmentDomain z₀ ρ := fun _ hp => ⟨center_add_smul_sub_mem_ball hp.2 hp.1, hp.2⟩

theorem contDiffOn_radialComponent (ha : ContDiffOn ℝ ∞ a (ball z₀ ρ)) (hb : ContDiffOn ℝ ∞ b (ball z₀ ρ)) :
    ContDiffOn ℝ ∞ (radialComponent z₀ a b) (raySegmentDomain z₀ ρ) := by
  have hm : ContDiff ℝ ∞ (fun p : ℝ × ℂ => z₀ + p.1 • (p.2 - z₀)) := by fun_prop
  have hmaps : MapsTo (fun p : ℝ × ℂ => z₀ + p.1 • (p.2 - z₀)) (raySegmentDomain z₀ ρ) (ball z₀ ρ) :=
    fun _ hp => hp.1
  have hre : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (p.2 - z₀).re) :=
    Complex.reCLM.contDiff.comp (contDiff_snd.sub contDiff_const)
  have him : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (p.2 - z₀).im) :=
    Complex.imCLM.contDiff.comp (contDiff_snd.sub contDiff_const)
  exact (hre.contDiffOn.smul (ha.comp hm.contDiffOn hmaps)).add
    (him.contDiffOn.smul (hb.comp hm.contDiffOn hmaps))

theorem continuousOn_radialComponent_Icc (ha : ContDiffOn ℝ ∞ a (ball z₀ ρ)) (hb : ContDiffOn ℝ ∞ b (ball z₀ ρ))
    {z : ℂ} (hz : z ∈ ball z₀ ρ) : ContinuousOn (fun σ => radialComponent z₀ a b (σ, z)) (Icc 0 1) :=
  (contDiffOn_radialComponent ha hb).continuousOn.comp (by fun_prop : Continuous fun σ : ℝ => (σ, z)).continuousOn
    (fun _ hσ => icc_prod_ball_subset_raySegmentDomain ⟨hσ, hz⟩)

theorem isSmoothUnitaryGauge_radialGauge (ha : ContDiffOn ℝ ∞ a (ball z₀ ρ)) (hb : ContDiffOn ℝ ∞ b (ball z₀ ρ)) :
    IsSmoothUnitaryGauge (ball z₀ ρ) (radialGauge z₀ a b) := by
  refine ⟨?_, fun z hz => ?_⟩
  · have h := (parallelTransportContDiff 2 2).2 ℂ (ball z₀ ρ) (raySegmentDomain z₀ ρ) (radialComponent z₀ a b) isOpen_ball isOpen_raySegmentDomain
      icc_prod_ball_subset_raySegmentDomain (contDiffOn_radialComponent ha hb)
    exact ParallelTransportIntegralEquation.starL.contDiff.comp_contDiffOn h
  · obtain ⟨⟨T, hT⟩, hall, -⟩ := parallelTransportProperties 2 2 _ (continuousOn_radialComponent_Icc ha hb hz)
    obtain ⟨htrc, hun, -, -⟩ := hall T hT
    show star _ ∈ _
    rw [htrc]
    exact Unitary.star_mem (hun 1 ⟨zero_le_one, le_rfl⟩)

theorem radialGauge_apply_center : radialGauge z₀ a b z₀ = 1 := by
  have h : (fun σ => radialComponent z₀ a b (σ, z₀)) = 0 := by funext σ; simp [radialComponent]
  have h0 := (parallelTransportProperties 2 2 (0 : ℝ → GaugeAlgebra) continuousOn_const).2.2.2.2.1
  simp only [radialGauge, h, h0, star_one]

theorem fderiv_radialGauge_apply_sub_center (ha : ContDiffOn ℝ ∞ a (ball z₀ ρ)) (hb : ContDiffOn ℝ ∞ b (ball z₀ ρ))
    {z : ℂ} (hz : z ∈ ball z₀ ρ) :
    fderiv ℝ (radialGauge z₀ a b) z (z - z₀) =
      radialGauge z₀ a b z * InfinitesimalGaugeAlgebra.toGaugeAlgebra ((z - z₀).re • a z + (z - z₀).im • b z) := by
  obtain ⟨⟨T, hT⟩, hall, -⟩ := parallelTransportProperties 2 2 _ (continuousOn_radialComponent_Icc ha hb hz)
  obtain ⟨htrc, -, -, hrep⟩ := hall T hT
  have heq : ∀ l ∈ Icc (0 : ℝ) 1, radialGauge z₀ a b (z₀ + l • (z - z₀)) = star (T l) := by
    intro l hl
    have hf : (fun σ => radialComponent z₀ a b (σ, z₀ + l • (z - z₀))) =
        fun σ => (fun _ => l) σ • (fun σ => radialComponent z₀ a b (σ, z)) ((fun σ => σ * l) σ) := by
      funext σ
      simp only [radialComponent, add_sub_cancel_left, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_add,
        smul_smul]
    have h := hrep (fun σ => σ * l) (fun _ => l)
      (fun σ hσ => ⟨mul_nonneg hσ.1 hl.1, mul_le_one₀ hσ.2 hl.1 hl.2⟩) continuousOn_const
      (fun σ _ => by simpa using ((hasDerivAt_id σ).mul_const l).hasDerivWithinAt)
    simp only [one_mul, zero_mul, hT.1, star_one, mul_one] at h
    simp only [radialGauge]
    rw [hf, h]
  have hW : HasDerivWithinAt (fun l : ℝ => radialGauge z₀ a b (z₀ + l • (z - z₀)))
      (star (-(InfinitesimalGaugeAlgebra.toGaugeAlgebra (radialComponent z₀ a b (1, z))) * T 1)) (Icc 0 1) 1 :=
    (ParallelTransportEquation.hasDerivWithinAt_star (hT.2 1 ⟨zero_le_one, le_rfl⟩)).congr (fun l hl => heq l hl)
      (heq 1 ⟨zero_le_one, le_rfl⟩)
  have hd : DifferentiableAt ℝ (radialGauge z₀ a b) z :=
    ((isSmoothUnitaryGauge_radialGauge ha hb).contDiffOn.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hz)
  have hin : HasDerivAt (fun l : ℝ => z₀ + l • (z - z₀)) (z - z₀) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (z - z₀)).const_add z₀
  have hA : HasDerivAt (fun l : ℝ => radialGauge z₀ a b (z₀ + l • (z - z₀))) (fderiv ℝ (radialGauge z₀ a b) z (z - z₀)) 1 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 hin (by simp)
  have hu := (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩).eq_deriv _ hA.hasDerivWithinAt hW
  have hg : radialGauge z₀ a b z = star (T 1) := by simp only [radialGauge]; exact congrArg star htrc
  have hb1 : radialComponent z₀ a b (1, z) = (z - z₀).re • a z + (z - z₀).im • b z := by simp [radialComponent]
  rw [hu, hg, hb1, star_mul, star_neg, ParallelTransportEquation.star_toGaugeAlgebra, neg_neg]

theorem contDiffOn_gaugeTransformComponent {U : Set ℂ} (hU : IsOpen U) {g : ℂ → GaugeAmbientAlgebra 2 2} {a : ℂ → GaugeAlgebra}
    (hg : ContDiffOn ℝ ∞ g U) (ha : ContDiffOn ℝ ∞ a U) (v : ℂ) : ContDiffOn ℝ ∞ (gaugeTransformComponent g a v) U := by
  have hs : ContDiffOn ℝ ∞ (fun z => star (g z)) U := ParallelTransportIntegralEquation.starL.contDiff.comp_contDiffOn hg
  have hd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ g z) U := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hg).2
  have h1 : ContDiffOn ℝ ∞ (fun z => g z * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a z) * star (g z)) U :=
    (hg.mul (InfinitesimalGaugeAlgebra.toGaugeAlgebra.contDiff.comp_contDiffOn ha)).mul hs
  have h2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ g z v * star (g z)) U :=
    (hd.clm_apply contDiffOn_const).mul hs
  have := (InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp_contDiffOn h1).sub (InfinitesimalGaugeAlgebra.ofGaugeAlgebra.contDiff.comp_contDiffOn h2)
  refine this.congr fun z _ => ?_
  simp [gaugeTransformComponent, ParallelTransportEquation.adjointAction_eq_ofGaugeAlgebra_mul_star]

theorem gaugeTransformComponent_radialGauge_radial_eq_zero (ha : ContDiffOn ℝ ∞ a (ball z₀ ρ)) (hb : ContDiffOn ℝ ∞ b (ball z₀ ρ))
    {z : ℂ} (hz : z ∈ ball z₀ ρ) :
    (z - z₀).re • gaugeTransformComponent (radialGauge z₀ a b) a 1 z + (z - z₀).im • gaugeTransformComponent (radialGauge z₀ a b) b Complex.I z = 0 := by
  have key := fderiv_radialGauge_apply_sub_center ha hb hz
  have hx := re_smul_one_add_im_smul_I (z - z₀)
  have hL : ∀ L : ℂ →L[ℝ] GaugeAmbientAlgebra 2 2, L (z - z₀) = (z - z₀).re • L 1 + (z - z₀).im • L Complex.I := by
    intro L; conv_lhs => rw [← hx]
    rw [map_add, map_smul, map_smul]
  rw [hL] at key
  simp only [gaugeTransformComponent, ParallelTransportEquation.adjointAction_eq_ofGaugeAlgebra_mul_star]
  set g := radialGauge z₀ a b z
  set D := fderiv ℝ (radialGauge z₀ a b) z
  have : (z - z₀).re • (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra (a z) * star g) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (D 1 * star g)) +
      (z - z₀).im • (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra (b z) * star g) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (D Complex.I * star g)) =
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ((z - z₀).re • a z + (z - z₀).im • b z) * star g -
        ((z - z₀).re • D 1 + (z - z₀).im • D Complex.I) * star g) := by
    simp only [map_add, map_smul, map_sub, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, sub_mul,
      smul_sub]
    abel
  rw [this, key, sub_self, map_zero]

end RadialGaugeOnDisc
end MonopoleEquations
