import MonopoleEquations.ThinTubeGluing.DeckTransformSymmetry
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeNormalForm

theorem centralSignFlip_mul_self : centralSignFlip * centralSignFlip = 1 :=
  Prod.ext (funext fun a => by fin_cases a <;> simp [centralSignFlip, centralElement]) (funext fun b => by fin_cases b <;> simp [centralSignFlip, centralElement])
theorem star_centralSignFlip : star centralSignFlip = centralSignFlip :=
  Prod.ext (funext fun a => by fin_cases a <;> simp [centralSignFlip, centralElement]) (funext fun b => by fin_cases b <;> simp [centralSignFlip, centralElement])
theorem star_mul_comm_of_central {κ : GaugeAmbientAlgebra 2 2} (hc : ∀ g, κ * g = g * κ) (g : GaugeAmbientAlgebra 2 2) : star κ * g = g * star κ := by
  have := hc (star g)
  rw [← star_star g, ← star_mul, ← this, star_mul, star_star]
theorem mul_mul_comm_of_central {κ κ' : GaugeAmbientAlgebra 2 2} (hc : ∀ g, κ * g = g * κ) (hc' : ∀ g, κ' * g = g * κ') (g : GaugeAmbientAlgebra 2 2) :
    κ * κ' * g = g * (κ * κ') := by
  rw [mul_assoc, hc', ← mul_assoc, hc, mul_assoc]
theorem star_mul_mul_self_of_central {κ X : GaugeAmbientAlgebra 2 2} (hκ : κ ∈ unitary (GaugeAmbientAlgebra 2 2)) (hc : ∀ g, κ * g = g * κ) :
    star κ * X * κ = X := by
  rw [star_mul_comm_of_central hc, mul_assoc, (Unitary.mem_iff.1 hκ).1, mul_one]
theorem mul_star_telescope_of_star_mul_self_eq_one {X h U1 U2 W : GaugeAmbientAlgebra 2 2} (h1 : star U1 * U1 = 1) (h2 : star U2 * U2 = 1) :
    X * h * star U1 * (U1 * h * star U2) * (U2 * h * star W) = X * (h * h * h) * star W := by
  have c1 : ∀ Z, star U1 * (U1 * Z) = Z := fun Z => by rw [← mul_assoc, h1, one_mul]
  have c2 : ∀ Z, star U2 * (U2 * Z) = Z := fun Z => by rw [← mul_assoc, h2, one_mul]
  simp only [mul_assoc, c1, c2]

theorem ofCoords_mem_tube [Fact CoverCoordinateDeckProperties] {ρ : ℝ} {u₀ : ℂ} (hρ : ‖threeHalvesPow u₀‖ < ρ) (δ μ : ℝ) : ofCoords u₀ δ μ ∈ tube ρ := by
  show threeHalvesRadius _ < ρ; rw [threeHalvesRadius, complexCoord_ofCoords]; exact hρ
theorem contDiff_ofCoords_add [Fact CoverCoordinateDeckProperties] (u₀ : ℂ) (a b : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => ofCoords u₀ (p.1 + a) (p.2 + b) :=
  (contDiff_ofCoords.comp (f := fun p : ℝ × ℝ => (u₀, p.1 + a, p.2 + b))
    (contDiff_const.prodMk ((contDiff_fst.add contDiff_const).prodMk (contDiff_snd.add contDiff_const))) :)

theorem exists_mem_ineffectiveKernel_gauge_mul_star_eq [Fact CoverCoordinateDeckProperties] {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) {ρ : ℝ} {u₀ : ℂ}
    (hρ : ‖threeHalvesPow u₀‖ < ρ) {G : RealFourSpace → GaugeAmbientAlgebra 2 2} (hG : IsSmoothUnitaryOn G (tube ρ)) {Φ : RealFourSpace → MatterSpace}
    (hsl : ∀ δ μ, toZetaFrame (ofCoords u₀ δ μ) (bifundamentalDoubletFirstRep.groupAction (G (ofCoords u₀ δ μ)) (Φ (ofCoords u₀ δ μ))) - firstRepBasePointAtOne ∈ normalSlice ∧
      ‖toZetaFrame (ofCoords u₀ δ μ) (bifundamentalDoubletFirstRep.groupAction (G (ofCoords u₀ δ μ)) (Φ (ofCoords u₀ δ μ))) - firstRepBasePointAtOne‖ ≤ δ₀ / 2)
    {a b : ℝ} {m : GaugeAmbientAlgebra 2 2} (hm : m ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hΦ : ∀ δ μ, Φ (ofCoords u₀ δ μ) = bifundamentalDoubletFirstRep.groupAction m (Φ (ofCoords u₀ (δ + a) (μ + b)))) :
    ∃ γ ∈ ineffectiveKernel, ∀ δ μ, G (ofCoords u₀ δ μ) * m * star (G (ofCoords u₀ (δ + a) (μ + b))) = γ := by
  have hδ₀ : 0 < δ₀ := hT.radius_pos_and_le.1
  set f : ℝ × ℝ → GaugeAmbientAlgebra 2 2 := fun p => G (ofCoords u₀ p.1 p.2) * m * star (G (ofCoords u₀ (p.1 + a) (p.2 + b))) with hf
  have hcG : ∀ a' b', Continuous fun p : ℝ × ℝ => G (ofCoords u₀ (p.1 + a') (p.2 + b')) := fun a' b' =>
    hG.contDiffOn.continuousOn.comp_continuous (contDiff_ofCoords_add u₀ a' b').continuous fun p => ofCoords_mem_tube hρ _ _
  have hc : Continuous f := by
    have h0 := hcG 0 0
    simp only [add_zero] at h0
    exact (h0.mul continuous_const).mul (hcG a b).star
  have hG' : ∀ p, f p ∈ ineffectiveKernel := by
    intro p
    obtain ⟨δ, μ⟩ := p
    simp only [hf]
    have hx := ofCoords_mem_tube hρ δ μ
    have hx' := ofCoords_mem_tube hρ (δ + a) (μ + b)
    have hz : ∀ w, toZetaFrame (ofCoords u₀ (δ + a) (μ + b)) w = toZetaFrame (ofCoords u₀ δ μ) w := fun w => by
      rw [toZetaFrame_eq_quaternionMul, toZetaFrame_eq_quaternionMul, complexCoord_ofCoords, complexCoord_ofCoords]
    obtain ⟨s1, s1'⟩ := hsl δ μ
    obtain ⟨s2, s2'⟩ := hsl (δ + a) (μ + b)
    rw [hz] at s2 s2'
    refine mem_ineffectiveKernel_of_groupAction_normalSlice hT (mul_mem (mul_mem (hG.mem_unitary _ hx) hm) (Unitary.star_mem (hG.mem_unitary _ hx'))) s1
      (by linarith) s2 (by linarith) ?_
    rw [← toZetaFrame_groupAction, bifundamentalDoubletFirstRep_groupAction_mul, bifundamentalDoubletFirstRep_groupAction_mul, groupAction_star_groupAction_of_mem_unitary (hG.mem_unitary _ hx'), ← hΦ]
  refine ⟨f (0, 0), hG' _, fun δ μ => ?_⟩
  exact eq_of_continuous_mem_ineffectiveKernel hc hG' (δ, μ) (0, 0)

end TubeNormalForm
end MonopoleEquations
