import MonopoleEquations.QuotientGluingModel.HorizontalNegFoldingMap
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HorizontalNegFoldConnectivity
open MonopoleEquations.BubbleGluing

def pointOfCircleProd (z : Circle × ℂ) : ComplexTwoSpace := ((z.1 : ℂ), z.2)

lemma continuous_pointOfCircleProd : Continuous pointOfCircleProd := by unfold pointOfCircleProd; fun_prop

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma snd_ne_zero_and_ne_one_of_mem_movedPointParams {z : Circle × ℂ} (hz : z ∈ movedPointParams g) : z.2 ≠ 0 ∧ z.2 ≠ 1 := by
  have h := hz.1
  constructor
  · intro h0; rw [h0, norm_zero] at h; linarith
  · intro h1; rw [h1, norm_one] at h; linarith

lemma pointOfCircleProd_mem_normalizedTubeDomain_and_offFixedPiece (hmem : TubeCoordMembership) (hg : g.IsAdmissible) (M : QuotientModel g C X)
    (hoff : ∀ p ∈ g.normalizedTubeDomain .horizontalNeg, ‖p.1‖ = 1 → g.normalizedTubeChart .horizontalNeg p ∈ g.middlePieceAwayFromCorners → (g.normalizedTubeChart .horizontalNeg p ∈ M.offFixedPiece ↔ ‖p.2‖ ≠ 1))
    {z : Circle × ℂ} (hz : z ∈ movedPointParams g) :
    pointOfCircleProd z ∈ g.normalizedTubeDomain .horizontalNeg ∧ g.normalizedTubeChart .horizontalNeg (pointOfCircleProd z) ∈ M.offFixedPieceAwayFromCorners ∧ g.normalizedTubeChart .horizontalNeg (pointOfCircleProd z) ∈ M.offFixedPiece := by
  have h := ((hmem g hg .horizontalNeg (pointOfCircleProd z) (Circle.coe_ne_zero z.1) (snd_ne_zero_and_ne_one_of_mem_movedPointParams hz).1 (snd_ne_zero_and_ne_one_of_mem_movedPointParams hz).2).2.1
    (Circle.norm_coe z.1)).2 hz.2
  have hY := (hoff _ h.1 (Circle.norm_coe z.1) h.2).2 hz.1.ne'
  exact ⟨h.1, ⟨h.2, hY.2⟩, hY⟩

lemma horizontalNegFoldingMap_pointOfCircleProd_mem (hmem : TubeCoordMembership) (hg : g.IsAdmissible) (M : QuotientModel g C X)
    (hoff : ∀ p ∈ g.normalizedTubeDomain .horizontalNeg, ‖p.1‖ = 1 → g.normalizedTubeChart .horizontalNeg p ∈ g.middlePieceAwayFromCorners → (g.normalizedTubeChart .horizontalNeg p ∈ M.offFixedPiece ↔ ‖p.2‖ ≠ 1))
    {z : Circle × ℂ} (hz : z ∈ movedPointParams g) :
    horizontalNegFoldingMap (pointOfCircleProd z) ∈ g.normalizedTubeDomain .horizontalNeg ∧ ‖(horizontalNegFoldingMap (pointOfCircleProd z)).1‖ = 1 ∧ g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap (pointOfCircleProd z)) ∈ g.middlePieceAwayFromCorners ∧
      g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap (pointOfCircleProd z)) ∈ M.offFixedPiece := by
  obtain ⟨N, w⟩ := z
  obtain ⟨hw0, -⟩ := snd_ne_zero_and_ne_one_of_mem_movedPointParams hz
  have hn1 : ‖(horizontalNegFoldingMap (pointOfCircleProd (N, w))).1‖ = 1 := by
    show ‖(conj (N : ℂ))⁻¹‖ = 1
    rw [norm_inv, Complex.norm_conj, Circle.norm_coe, inv_one]
  have hn2 : ‖(horizontalNegFoldingMap (pointOfCircleProd (N, w))).2‖ = ‖w‖⁻¹ := by
    show ‖(conj w)⁻¹‖ = _
    rw [norm_inv, Complex.norm_conj]
  have hlt : ‖w‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz.1
  have hpos : 0 < ‖w‖⁻¹ := inv_pos.2 (by linarith [hz.1])
  have h0' : (horizontalNegFoldingMap (pointOfCircleProd (N, w))).1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hn1; norm_num at hn1
  have h2' : (horizontalNegFoldingMap (pointOfCircleProd (N, w))).2 ≠ 0 := by
    intro h; rw [h, norm_zero] at hn2; linarith
  have h3' : (horizontalNegFoldingMap (pointOfCircleProd (N, w))).2 ≠ 1 := by
    intro h; rw [h, norm_one] at hn2; linarith
  have hr := neighborOffset_inv_conj g w hw0
  have her : ∀ j, cutLevel .horizontalNeg j ≤ g.neighborOffset .horizontalNeg j (horizontalNegFoldingMap (pointOfCircleProd (N, w))).2 := by
    intro j; fin_cases j
    · show (35 : ℝ) ≤ g.neighborOffset .horizontalNeg 0 (conj w)⁻¹
      rw [hr.1]; exact hz.2 1
    · show (35 : ℝ) ≤ g.neighborOffset .horizontalNeg 1 (conj w)⁻¹
      rw [hr.2.1]; exact hz.2 0
    · show (0 : ℝ) ≤ g.neighborOffset .horizontalNeg 2 (conj w)⁻¹
      rw [hr.2.2]; exact hz.2 2
  have h := ((hmem g hg .horizontalNeg _ h0' h2' h3').2.1 hn1).2 her
  have hY := (hoff _ h.1 hn1 h.2).2 (by rw [hn2]; exact hlt.ne)
  exact ⟨h.1, hn1, h.2, hY⟩

lemma fst_div_mul_exp_mem_slitPlane (hB : BasicCutoffProperties) (hS : IsOrderFourSymmetry) (hmem : TubeCoordMembership) (hg : g.IsAdmissible) (M : QuotientModel g C X)
    (hoff : ∀ p ∈ g.normalizedTubeDomain .horizontalNeg, ‖p.1‖ = 1 → g.normalizedTubeChart .horizontalNeg p ∈ g.middlePieceAwayFromCorners → (g.normalizedTubeChart .horizontalNeg p ∈ M.offFixedPiece ↔ ‖p.2‖ ≠ 1))
    {N : Circle} {w : ℂ} (hz : (N, w) ∈ movedPointParams g) :
    (g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap (pointOfCircleProd (N, w)))).1 / (g.normalizedTubeChart .horizontalNeg (pointOfCircleProd (N, w))).1 *
      exp (((2 * g.twists.radialTwist (logNorm w) : ℝ) : ℂ) * I) ∈ slitPlane := by
  obtain ⟨hw0, -⟩ := snd_ne_zero_and_ne_one_of_mem_movedPointParams hz
  have hA := norm_horizontalFirstCoordCorrection_le hB g.params hg.1.isSmall _ (fromNormalized_mem_horizontalTubeDomain (pointOfCircleProd_mem_normalizedTubeDomain_and_offFixedPiece hmem hg M hoff hz).1)
  have hA' := norm_horizontalFirstCoordCorrection_le hB g.params hg.1.isSmall _ (fromNormalized_mem_horizontalTubeDomain (horizontalNegFoldingMap_pointOfCircleProd_mem hmem hg M hoff hz).1)
  have e1 : (g.normalizedTubeChart .horizontalNeg (pointOfCircleProd (N, w))).1 = -(w * exp (((-g.twists.radialTwist (logNorm w) : ℝ) : ℂ) * I) *
      (1 - horizontalFirstCoordCorrection g.params (g.fromNormalized .horizontalNeg (pointOfCircleProd (N, w)))))⁻¹ := by
    rw [fst_normalizedTubeChart hS, show pointOfCircleProd (N, w) = ((N : ℂ), w) from rfl, snd_fromNormalized]
  have e2 : (g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap (pointOfCircleProd (N, w)))).1 = -((conj w)⁻¹ * exp (((g.twists.radialTwist (logNorm w) : ℝ) : ℂ) * I) *
      (1 - horizontalFirstCoordCorrection g.params (g.fromNormalized .horizontalNeg (horizontalNegFoldingMap (pointOfCircleProd (N, w))))))⁻¹ := by
    rw [fst_normalizedTubeChart hS, show pointOfCircleProd (N, w) = ((N : ℂ), w) from rfl, snd_fromNormalized_foldingMap]
  rw [e1, e2]
  exact mem_slitPlane_iff.2 (Or.inl (re_inv_rotated_ratio_pos w hw0 _ _ _ hA hA'))

end MonopoleEquations.HorizontalNegFoldConnectivity

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.HorizontalNegFoldConnectivity in
theorem horizontalNegFoldedPairFamily [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] [Fact ClosedPieceMapCompatible] [Fact IsOrderFourSymmetry] [Fact ParameterBoundsHold]
    [Fact TubeStripPropertiesHold] [Fact BasicCutoffProperties] : HorizontalNegFoldedPairFamily := by
  intro g hg C X _ _ _ M
  have hB : BasicCutoffProperties := Fact.out
  have hS : IsOrderFourSymmetry := Fact.out
  have hmem : TubeCoordMembership := Fact.out
  have hoff := ((Fact.out : OffFixedPieceCharacterization) g hg C X M).2.2.1
  have hPcMt : g.middlePieceAwayFromCorners ⊆ g.middleDomain := ((Fact.out : ClosedPieceMapCompatible) g hg C X M).2.1
  have hr : 100 ≤ g.heightUnit := by
    have := ((Fact.out : ParameterBoundsHold) g hg).depth_ge
    unfold GluingData.heightUnit; linarith
  have hstrip := (Fact.out : TubeStripPropertiesHold) g hg
  have hca : ∀ q ∈ g.normalizedTubeDomain .horizontalNeg, ContinuousAt (g.normalizedTubeChart .horizontalNeg) q :=
    fun q hq => (hstrip.isSmoothLocalDiffeomorphAt_normalizedTubeChart .horizontalNeg q hq).contMDiffAt.continuousAt
  have hg1 : Continuous fun z : movedPointParams g => pointOfCircleProd z.1 := continuous_pointOfCircleProd.comp continuous_subtype_val
  have hcA : Continuous fun z : movedPointParams g => g.normalizedTubeChart .horizontalNeg (pointOfCircleProd z.1) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    exact ContinuousAt.comp (f := fun z : movedPointParams g => pointOfCircleProd z.1) (hca _ (pointOfCircleProd_mem_normalizedTubeDomain_and_offFixedPiece hmem hg M hoff z.2).1)
      hg1.continuousAt
  have hcB : Continuous fun z : movedPointParams g => g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap (pointOfCircleProd z.1)) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    have h1 : ContinuousAt (fun z : movedPointParams g => horizontalNegFoldingMap (pointOfCircleProd z.1)) z :=
      ContinuousAt.comp (f := fun z : movedPointParams g => pointOfCircleProd z.1)
        (continuousAt_horizontalNegFoldingMap (Circle.coe_ne_zero _) (snd_ne_zero_and_ne_one_of_mem_movedPointParams z.2).1) hg1.continuousAt
    exact ContinuousAt.comp (f := fun z : movedPointParams g => horizontalNegFoldingMap (pointOfCircleProd z.1))
      (hca _ (horizontalNegFoldingMap_pointOfCircleProd_mem hmem hg M hoff z.2).1) h1
  have hsl : ∀ z : movedPointParams g, (g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap (pointOfCircleProd z.1))).1 / (g.normalizedTubeChart .horizontalNeg (pointOfCircleProd z.1)).1 *
      exp (((2 * g.twists.radialTwist (logNorm z.1.2) : ℝ) : ℂ) * I) ∈ slitPlane := fun z =>
    fst_div_mul_exp_mem_slitPlane hB hS hmem hg M hoff (N := z.1.1) (w := z.1.2) z.2
  have hx0 : ∀ z : movedPointParams g, (g.normalizedTubeChart .horizontalNeg (pointOfCircleProd z.1)).1 ≠ 0 := fun z => (phase_eq_of_rotated_div_mem_slitPlane _ _ _ (hsl z)).1
  have hβ : Continuous fun z : movedPointParams g => g.twists.radialTwist (logNorm z.1.2) :=
    g.twists.contDiff_radialTwist.continuous.comp (continuous_iff_continuousAt.2 fun z =>
      ContinuousAt.comp (f := fun z : movedPointParams g => z.1.2) (continuousAt_logNorm (snd_ne_zero_and_ne_one_of_mem_movedPointParams z.2).1)
        (continuous_snd.comp continuous_subtype_val).continuousAt)
  have hq : Continuous fun z : movedPointParams g => (g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap (pointOfCircleProd z.1))).1 / (g.normalizedTubeChart .horizontalNeg (pointOfCircleProd z.1)).1 *
      exp (((2 * g.twists.radialTwist (logNorm z.1.2) : ℝ) : ℂ) * I) :=
    ((continuous_fst.comp hcB).div (continuous_fst.comp hcA) hx0).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul hβ)).mul continuous_const))
  have hcΔ : Continuous fun z : movedPointParams g => -2 * g.twists.radialTwist (logNorm z.1.2) +
      arg ((g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap (pointOfCircleProd z.1))).1 / (g.normalizedTubeChart .horizontalNeg (pointOfCircleProd z.1)).1 *
        exp (((2 * g.twists.radialTwist (logNorm z.1.2) : ℝ) : ℂ) * I)) :=
    (continuous_const.mul hβ).add (continuous_iff_continuousAt.2 fun z =>
      ContinuousAt.comp (f := fun z : movedPointParams g => (g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap (pointOfCircleProd z.1))).1 /
        (g.normalizedTubeChart .horizontalNeg (pointOfCircleProd z.1)).1 * exp (((2 * g.twists.radialTwist (logNorm z.1.2) : ℝ) : ℂ) * I))
        (Complex.continuousAt_arg (hsl z)) hq.continuousAt)
  have hlr : ∀ z : movedPointParams g, g.scaledLogNorm (pointOfCircleProd z.1).1 < 1 := fun z => by
    show g.scaledLogNorm (z.1.1 : ℂ) < 1
    unfold GluingData.scaledLogNorm logNorm; rw [Circle.norm_coe, Real.log_one, zero_div]; norm_num
  have hrel : ∀ z : movedPointParams g, M.closedPieceMap (g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap (pointOfCircleProd z.1))) = M.tubularInvolution.involution (M.closedPieceMap (g.normalizedTubeChart .horizontalNeg (pointOfCircleProd z.1))) :=
    fun z => closedPieceMap_foldingMap_eq_involution M (pointOfCircleProd_mem_normalizedTubeDomain_and_offFixedPiece hmem hg M hoff z.2).1 (horizontalNegFoldingMap_pointOfCircleProd_mem hmem hg M hoff z.2).1 (hlr z) rfl
      (hPcMt (pointOfCircleProd_mem_normalizedTubeDomain_and_offFixedPiece hmem hg M hoff z.2).2.1.1) (hPcMt (horizontalNegFoldingMap_pointOfCircleProd_mem hmem hg M hoff z.2).2.2.1)
  refine ⟨{ Param := movedPointParams g
            pathConnectedSpace_param := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_movedPointParams hr)
            fst := ⟨fun z => ⟨_, (pointOfCircleProd_mem_normalizedTubeDomain_and_offFixedPiece hmem hg M hoff z.2).2.2⟩, hcA.subtype_mk _⟩
            snd := ⟨fun z => ⟨_, (horizontalNegFoldingMap_pointOfCircleProd_mem hmem hg M hoff z.2).2.2.2⟩, hcB.subtype_mk _⟩
            rel := fun z => Or.inr (hrel z)
            argChange := ⟨_, hcΔ⟩
            phase_snd_eq_exp_mul := fun z => (phase_eq_of_rotated_div_mem_slitPlane _ _ _ (hsl z)).2.2 }, ?_⟩
  intro u u' d
  constructor
  · rintro ⟨z, rfl, rfl, rfl⟩
    exact ⟨pointOfCircleProd z.1, (pointOfCircleProd_mem_normalizedTubeDomain_and_offFixedPiece hmem hg M hoff z.2).1, Circle.norm_coe _, z.2.1,
      (pointOfCircleProd_mem_normalizedTubeDomain_and_offFixedPiece hmem hg M hoff z.2).2.1, rfl, rfl, rfl⟩
  · rintro ⟨p, hp, h1, h2, hu, rfl, rfl, rfl⟩
    have hp0 : p.1 ≠ 0 := by intro h; rw [h, norm_zero] at h1; norm_num at h1
    have hz : ((⟨p.1, mem_sphere_zero_iff_norm.2 h1⟩ : Circle), p.2) ∈ movedPointParams g :=
      ⟨h2, ((hmem g hg .horizontalNeg p hp0 hp.1 hp.2.1).2.1 h1).1 ⟨hp, hu.1⟩⟩
    exact ⟨⟨_, hz⟩, rfl, rfl, rfl⟩

instance instFactHorizontalNegFoldedPairFamily
    [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] [Fact ClosedPieceMapCompatible] [Fact IsOrderFourSymmetry] [Fact ParameterBoundsHold] [Fact TubeStripPropertiesHold]
    [Fact BasicCutoffProperties] : Fact HorizontalNegFoldedPairFamily := ⟨horizontalNegFoldedPairFamily⟩

end MonopoleEquations.BubbleGluing
