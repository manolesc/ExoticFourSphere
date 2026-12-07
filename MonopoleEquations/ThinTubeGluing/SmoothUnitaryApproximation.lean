import MonopoleEquations.ThinTubeGluing.OpenBoxCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace OpenBoxGaugeCover

theorem contDiffOn_star {U : Set RealFourSpace} {b : RealFourSpace → GaugeAmbientAlgebra 2 2} (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun x => star (b x)) U :=
  (GaugeAlgebraBracketFormulas.starCLM : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2).contDiff.comp_contDiffOn hb

theorem isSmoothUnitaryOn_mul_star {U : Set RealFourSpace} {a b : RealFourSpace → GaugeAmbientAlgebra 2 2} (ha : IsSmoothUnitaryOn a U) (hb : IsSmoothUnitaryOn b U) :
    IsSmoothUnitaryOn (fun x => a x * star (b x)) U :=
  ⟨ha.contDiffOn.mul (contDiffOn_star hb.contDiffOn), fun x hx =>
    Submonoid.mul_mem _ (ha.mem_unitary x hx) (Unitary.star_mem (hb.mem_unitary x hx))⟩

theorem fieldGaugeTransform_smooth_affine_comp_kernel [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] {U : Set RealFourSpace} (hU : IsOpen U) {c : RealFourSpace → FieldSpace}
    (hc : ContDiffOn ℝ ∞ c U) {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryOn g U) :
    ContDiffOn ℝ ∞ (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c) U ∧
    (∀ x ∈ U, ∀ c' : RealFourSpace → FieldSpace, fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c' x - fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c x = fieldSymmetryAction (1, 1, g x) (c' x - c x)) ∧
    (∀ g', IsSmoothUnitaryOn g' U → EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g' (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c)) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => g' x * g x) c) U) ∧
    (∀ γ ∈ ineffectiveKernel, EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => γ * g x) c) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c) U) := by
  obtain ⟨-, hop⟩ := (Fact.out : DeformationOperatorCalculus)
  have hN : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => (fun (_ : RealFourSpace) (_ : MatterSpace) => (0 : EquationSpace)) p.1 p.2)
      (U ×ˢ univ) := contDiffOn_const
  have hNe : ∀ x ∈ U, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ v, (fun (_ : RealFourSpace) (_ : MatterSpace) => (0 : EquationSpace)) x (bifundamentalDoubletFirstRep.groupAction g v) =
      equationSymmetryAction (1, 1, g) ((fun (_ : RealFourSpace) (_ : MatterSpace) => (0 : EquationSpace)) x v) := by
    intros; simp
  obtain ⟨-, -, -, -, -, H⟩ := hop branchedCoverMetric.orthonormalFrame U (fun _ _ => 0) c (orthonormalFrame_isSmoothOn hU) hN hc hNe
  obtain ⟨h1, -, h3, h4, h5, -⟩ := H g hg
  exact ⟨h1, fun x hx c' => (h3 x hx).2.2 c', h4, fun γ hγ => (h5 γ hγ).1⟩

def StabilizerConstantOfSmallDefect (δ : ℝ) : Prop := ∀ (U : Set RealFourSpace) (c : RealFourSpace → FieldSpace) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) (x₀ : RealFourSpace), IsOpen U →
  IsPreconnected U → ContDiffOn ℝ ∞ c U → IsSmoothUnitaryOn g U → x₀ ∈ U → framedDistSeedOrbit x₀ (c x₀).snd ≤ δ →
  EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c) c U → ∃ γ ∈ ineffectiveKernel, ∀ x ∈ U, g x = γ

theorem exists_mem_ineffectiveKernel_eq_mul_of_eqOn [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] {δ : ℝ} (hS : StabilizerConstantOfSmallDefect δ) {U : Set RealFourSpace} (hU : IsOpen U)
    (hUc : IsPreconnected U) {ci cj : RealFourSpace → FieldSpace} (hci : ContDiffOn ℝ ∞ ci U) (hcj : ContDiffOn ℝ ∞ cj U)
    {x₀ : RealFourSpace} (hx₀ : x₀ ∈ U) (hd : framedDistSeedOrbit x₀ (cj x₀).snd ≤ δ) {a b : RealFourSpace → GaugeAmbientAlgebra 2 2} (ha : IsSmoothUnitaryOn a U)
    (hb : IsSmoothUnitaryOn b U) (hae : EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame a ci) cj U) (hbe : EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame b ci) cj U) :
    ∃ γ ∈ ineffectiveKernel, ∀ x ∈ U, a x = γ * b x := by
  have hgU := isSmoothUnitaryOn_mul_star ha hb
  have hgb : ∀ x ∈ U, a x * star (b x) * b x = a x := fun x hx => by
    rw [mul_assoc, Unitary.star_mul_self_of_mem (hb.mem_unitary x hx), mul_one]
  obtain ⟨-, -, hcomp, -⟩ := fieldGaugeTransform_smooth_affine_comp_kernel hU hci hb
  have heq : EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => a x * star (b x)) cj) cj U := by
    intro x hx
    rw [fieldGaugeTransform_congr_field branchedCoverMetric.orthonormalFrame _ (hbe hx).symm, hcomp _ hgU hx]
    have hev : (fun y => a y * star (b y) * b y) =ᶠ[𝓝 x] a :=
      Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => hgb y hy)
    rw [fieldGaugeTransform_congr_of_eventuallyEq branchedCoverMetric.orthonormalFrame ci hev]; exact hae hx
  obtain ⟨γ, hγ, hγg⟩ := hS U cj _ x₀ hU hUc hcj hgU hx₀ hd heq
  refine ⟨γ, hγ, fun x hx => ?_⟩
  rw [← hγg x hx, hgb x hx]

theorem exists_isSmoothUnitaryOn_norm_sub_le [Fact DeformationOperatorCalculus] [Fact CoverCoordinateDeckProperties] {J r : ℝ} {c : RealFourSpace → FieldSpace} (hc : ContDiffOn ℝ ∞ c (tube J))
    {zi zj : ℂ → FieldSpace} (hi : IsGaugeNearModel J r c zi) (hj : IsGaugeNearModel J r c zj) :
    ∃ G, IsSmoothUnitaryOn G (tube J) ∧ ∀ x ∈ box 1 (J - 1), ‖fieldGaugeTransform branchedCoverMetric.orthonormalFrame G (pullback zi) x - pullback zj x‖ ≤ 2 * r := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hTT, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  have hU := (hTT J).1
  obtain ⟨g, hg, r1, hr1, hb1⟩ := hi
  obtain ⟨g', hg', r2, hr2, hb2⟩ := hj
  have hGU := isSmoothUnitaryOn_mul_star hg' hg
  refine ⟨_, hGU, fun x hx => ?_⟩
  have hxT : x ∈ tube J := by
    show threeHalvesRadius x < J
    linarith [hx.2.2]
  obtain ⟨hc1, -, hcomp, -⟩ := fieldGaugeTransform_smooth_affine_comp_kernel hU hc hg
  obtain ⟨-, hiso, -, -⟩ := fieldGaugeTransform_smooth_affine_comp_kernel hU hc1 hGU
  have e1 := hiso x hxT (pullback zi)
  have hn1 : ‖fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => g' x * star (g x)) (pullback zi) x -
      fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => g' x * star (g x)) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c) x‖ ≤ r1 := by
    have hk : ((1, 1, g' x * star (g x)) : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) :=
      SymmetryGroupAction.mem_unitary_spinGaugeMonoid_iff.2 ⟨(unitary ℍ).one_mem, (unitary ℍ).one_mem, hGU.mem_unitary x hxT⟩
    rw [e1, SymmetryGroupAction.norm_fieldSymmetryAction hk, norm_sub_rev]
    exact hb1 x hx
  have hev : (fun y => g' y * star (g y) * g y) =ᶠ[𝓝 x] g' :=
    Filter.eventually_of_mem (hU.mem_nhds hxT) (fun y hy => by
      show g' y * star (g y) * g y = g' y
      rw [mul_assoc, Unitary.star_mul_self_of_mem (hg.mem_unitary y hy), mul_one])
  have e2 : fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => g' x * star (g x)) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame g c) x = fieldGaugeTransform branchedCoverMetric.orthonormalFrame g' c x := by
    rw [hcomp _ hGU hxT, fieldGaugeTransform_congr_of_eventuallyEq branchedCoverMetric.orthonormalFrame c hev]
  have hn2 := hb2 x hx
  rw [e2] at hn1
  calc ‖fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => g' x * star (g x)) (pullback zi) x - pullback zj x‖
      ≤ ‖fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => g' x * star (g x)) (pullback zi) x - fieldGaugeTransform branchedCoverMetric.orthonormalFrame g' c x‖ +
        ‖fieldGaugeTransform branchedCoverMetric.orthonormalFrame g' c x - pullback zj x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * r := by linarith

end OpenBoxGaugeCover
end MonopoleEquations
