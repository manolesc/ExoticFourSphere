import MonopoleEquations.QuotientGluingModel.HorizontalDeckPairSameQuotient
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace HorizontalDeckPairFamily
open BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma continuousAt_of_isSmoothLocalDiffeomorphAt {φ : ComplexTwoSpace → ComplexTwoSpace} {u : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt φ u) : ContinuousAt φ u :=
  IsLocalDiffeomorphAt.contMDiffAt h |>.continuousAt

lemma continuousAt_pairWithAngle (hg : g.IsAdmissible) (hMem : TubeCoordMembership) (hOff : OffFixedPieceCharacterization) (hIM : ClosedPieceMapCompatible) (hA : BasicCutoffProperties)
    (hS : BubbleGluing.TubeStripPropertiesHold) (hL : 1 ≤ g.depth) [ClosedFourManifold X] (M : QuotientModel g C X) {x : ℂ × ℝ × ℝ}
    (hx : AdmissibleParams M x) : ContinuousAt (pairWithAngle g) x := by
  obtain ⟨hd, hd', -, -, -, hsl, hN0, hne, -⟩ := mem_middleDomain_of_admissibleParams hg hMem hOff hIM hA hL M hx
  have c1 : ContinuousAt (g.normalizedTubeChart .horizontalDeck) (firstPoint x) := continuousAt_of_isSmoothLocalDiffeomorphAt ((hS g hg).isSmoothLocalDiffeomorphAt_normalizedTubeChart .horizontalDeck _ hd)
  have c2 : ContinuousAt (g.normalizedTubeChart .horizontalDeck) (partnerPoint g x) := continuousAt_of_isSmoothLocalDiffeomorphAt ((hS g hg).isSmoothLocalDiffeomorphAt_normalizedTubeChart .horizontalDeck _ hd')
  have cpa : Continuous (firstPoint : ℂ × ℝ × ℝ → ComplexTwoSpace) := by unfold firstPoint; fun_prop
  have hSc : Continuous g.areaCoord := continuous_areaCoord g
  have hSi : Continuous (areaCoordInv g) := continuous_areaCoordInv g
  have hgc : Continuous g.twists.angularTwist := g.twists.contDiff_angularTwist.continuous
  have hbc : Continuous g.twists.areaTwist := g.twists.contDiff_areaTwist.continuous
  have csb : Continuous (fun y : ℂ × ℝ × ℝ => partnerParam g y.2) := by unfold partnerParam; fun_prop
  have cpb : ContinuousAt (partnerPoint g) x := by
    unfold partnerPoint
    apply ContinuousAt.prodMk
    · apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simpa using hN0
    · fun_prop
  have a1 : ContinuousAt (fun y => g.normalizedTubeChart .horizontalDeck (firstPoint y)) x := c1.comp cpa.continuousAt
  have a2 : ContinuousAt (fun y => g.normalizedTubeChart .horizontalDeck (partnerPoint g y)) x := c2.comp cpb
  have a3 : ContinuousAt (fun y => arg ((g.normalizedTubeChart .horizontalDeck (partnerPoint g y)).1 / (g.normalizedTubeChart .horizontalDeck (firstPoint y)).1)) x :=
    (Complex.continuousAt_arg hsl).comp
      (f := fun y => (g.normalizedTubeChart .horizontalDeck (partnerPoint g y)).1 / (g.normalizedTubeChart .horizontalDeck (firstPoint y)).1) (a2.fst.div a1.fst hne)
  exact a1.prodMk (a2.prodMk a3)

lemma exp_arg_mul_I (z : ℂ) (hz : z ≠ 0) : exp (arg z * I) = z / (‖z‖ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [eq_div_iff this]; linear_combination h

lemma phase_eq_exp_arg_div_mul_phase {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : phase a = Circle.exp (arg (a / b)) * phase b := by
  apply Subtype.ext
  simp only [phase, Circle.coe_mul, Circle.coe_exp]
  rw [exp_arg_mul_I a ha, exp_arg_mul_I _ (div_ne_zero ha hb), exp_arg_mul_I b hb, norm_div]
  have h1 : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
  have h2 : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hb
  push_cast
  field_simp

end HorizontalDeckPairFamily

namespace BubbleGluing
open HorizontalDeckPairFamily

theorem horizontalDeckFoldedPairFamily_holds [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] [Fact ClosedPieceMapCompatible] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold]
    [Fact BasicCutoffProperties] : HorizontalDeckFoldedPairFamily := by
  intro g hg C X _ _ _ M
  have hMem : TubeCoordMembership := Fact.out
  have hOff : OffFixedPieceCharacterization := Fact.out
  have hIM : ClosedPieceMapCompatible := Fact.out
  have hS : BubbleGluing.TubeStripPropertiesHold := Fact.out
  have hA : BasicCutoffProperties := Fact.out
  have hPP : BubbleGluing.ParameterBoundsHold := Fact.out
  have hL : 1 ≤ g.depth := by linarith [(hPP g hg).depth_ge]
  set Sx := {x : ℂ × ℝ × ℝ | AdmissibleParams M x} with hSx
  have hset : Sx = sphere (0 : ℂ) 1 ×ˢ {q : ℝ × ℝ | IsFamilyParam g q} := by
    ext ⟨N, q⟩
    simp only [hSx, Set.mem_ofPred_eq, mem_prod, mem_sphere_zero_iff_norm]
    constructor
    · intro h; exact ⟨h.1, (admissibleParams_iff_isFamilyParam hg hMem hOff hL M h.1).mp h⟩
    · rintro ⟨h1, h2⟩; exact (admissibleParams_iff_isFamilyParam hg hMem hOff hL M h1).mpr h2
  have hpc : IsPathConnected Sx := by
    rw [hset]
    exact (isPathConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0
      zero_le_one).prod (isPathConnected_setOf_isFamilyParam hL)
  have hcont : ContinuousOn (pairWithAngle g) Sx := fun x hx =>
    (continuousAt_pairWithAngle hg hMem hOff hIM hA hS hL M hx).continuousWithinAt
  have hImg := hpc.image' hcont
  have : PathConnectedSpace (pairWithAngle g '' Sx) := isPathConnected_iff_pathConnectedSpace.mp hImg
  have hprop : ∀ y ∈ pairWithAngle g '' Sx, y.1 ∈ M.offFixedPiece ∧ y.2.1 ∈ M.offFixedPiece ∧ M.SameQuotient y.1 y.2.1 ∧
      phase y.2.1.1 = Circle.exp y.2.2 * phase y.1.1 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, h3⟩ := sameQuotient_firstPoint_partnerPoint hg hMem hOff hIM hA hL M hx
    obtain ⟨-, -, -, -, -, -, -, hne, hne'⟩ := mem_middleDomain_of_admissibleParams hg hMem hOff hIM hA hL M hx
    exact ⟨h1, h2, h3, phase_eq_exp_arg_div_mul_phase hne' hne⟩
  refine ⟨{ Param := pairWithAngle g '' Sx
            fst := ⟨fun z => ⟨z.1.1, (hprop z.1 z.2).1⟩, by fun_prop⟩
            snd := ⟨fun z => ⟨z.1.2.1, (hprop z.1 z.2).2.1⟩, by fun_prop⟩
            rel := fun z => (hprop z.1 z.2).2.2.1
            argChange := ⟨fun z => z.1.2.2, by fun_prop⟩
            phase_snd_eq_exp_mul := fun z => (hprop z.1 z.2).2.2.2 }, ?_⟩
  intro u u' d
  constructor
  · rintro ⟨⟨y, hy⟩, e1, e2, e3⟩
    obtain ⟨⟨N, s, θ⟩, hx, rfl⟩ := hy
    simp only [ContinuousMap.coe_mk] at e1 e2 e3
    subst e1 e2 e3
    exact ⟨⟨N, s, partnerParam g (s, θ), θ, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, areaCoord_partnerParam (s, θ), hx.2.2.2.2.1,
      hx.2.2.2.2.2, rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨N, s, s', θ, hN, h1, h2, h3, hs', hd, hY, rfl, rfl⟩, rfl⟩
    have e : s' = partnerParam g (s, θ) := (areaCoord_strictMono g).injective (by rw [hs', areaCoord_partnerParam])
    subst e
    exact ⟨⟨pairWithAngle g (N, s, θ), ⟨(N, s, θ), ⟨hN, h1, h2, h3, hd, hY⟩, rfl⟩⟩, rfl, rfl, rfl⟩

instance instFactHorizontalDeckFoldedPairFamily
    [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] [Fact ClosedPieceMapCompatible] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.ParameterBoundsHold] [Fact BasicCutoffProperties] :
    Fact HorizontalDeckFoldedPairFamily := ⟨horizontalDeckFoldedPairFamily_holds⟩

end BubbleGluing
end MonopoleEquations
