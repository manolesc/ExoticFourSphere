import MonopoleEquations.RadialAndCylinderGauges.FarFieldGroupAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace CylinderFarField
open PlanarFieldEquations

theorem exists_inSlice_gauge_on_right_halfPlane [Fact UnitaryGaugeOnConvex] [Fact ExistsPointwiseUnitaryGauge] [Fact ActionKernelProperties] [Fact FrameChangeActionProperties] (Φ : ℂ → MatterSpace) (hΦ : ContDiff ℝ ∞ Φ)
    (hper : ∀ w, Φ w = bifundamentalDoubletFirstRep.positiveAction negationLift (Φ (w + piMulI)))
    (hnear : ∀ δ' > 0, ∃ S : ℝ, ∀ w : ℂ, S < w.re → NearBasePointOrbit δ' (Φ w)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : ℝ, ∃ m : ℂ → GaugeAmbientAlgebra 2 2, ∃ γ ∈ actionKernel, IsSmoothUnitaryGauge {w | S < w.re} m ∧
      (∀ w : ℂ, S < w.re → m w * star imaginaryUnitGauge = γ * star imaginaryUnitGauge * m (w + piMulI)) ∧
      ∀ w : ℂ, S < w.re → InSlice δ (bifundamentalDoubletFirstRep.groupAction (m w) (Φ w)) := by
  obtain ⟨δc, hδc, Cc, hCc, hconv⟩ := (Fact.out : UnitaryGaugeOnConvex)
  obtain ⟨δp, hδp, Cp, hCp, -, huniq, -⟩ := (Fact.out : ExistsPointwiseUnitaryGauge)
  obtain ⟨-, -, -, -, -, -, -, -, hnG, -⟩ := (Fact.out : FrameChangeActionProperties)
  obtain ⟨-, -, hGam3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hconn⟩ := (Fact.out : ActionKernelProperties)
  have hCc0 : 0 < Cc := by linarith
  set δ' := min δc (min (δ / Cc) (Cp * δp / Cc)) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδc (lt_min (div_pos hδ hCc0) (div_pos (by nlinarith) hCc0))
  have hδ'c : δ' ≤ δc := min_le_left _ _
  have hδ'1 : Cc * δ' ≤ δ := by
    have : δ' ≤ δ / Cc := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hCc0] at this; linarith
  have hδ'2 : Cc * δ' ≤ Cp * δp := by
    have : δ' ≤ Cp * δp / Cc := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hCc0] at this; linarith
  obtain ⟨S, hS⟩ := hnear δ' hδ'0
  set U : Set ℂ := {w | S < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt S
  obtain ⟨m, hm, hsl⟩ := hconv U Φ δ' hUo hUc hΦ.contDiffOn hδ'c (fun w hw => hS w hw)
  have hshift : ∀ w ∈ U, w + piMulI ∈ U := fun w hw => by
    simp only [hU, Set.mem_setOf_eq, Complex.add_re] at hw ⊢
    simp [piMulI]; linarith
  let g : ℂ → GaugeAmbientAlgebra 2 2 := fun w => imaginaryUnitGauge * m (w + piMulI) * star imaginaryUnitGauge * star (m w)
  have hgG : ∀ w ∈ U, g w ∈ actionKernel := by
    intro w hw
    have hmw := hm.mem_unitary w hw
    have hmw' := hm.mem_unitary _ (hshift w hw)
    have hgu : g w ∈ unitary (GaugeAmbientAlgebra 2 2) :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hnG hmw') (Unitary.star_mem hnG))
        (Unitary.star_mem hmw)
    refine ⟨hgu, ?_⟩
    have h1 : InSlice (Cp * δp) (bifundamentalDoubletFirstRep.groupAction (m w) (Φ w)) := inSlice_mono (hsl w hw) hδ'2
    have h2 : InSlice (Cp * δp) (bifundamentalDoubletFirstRep.groupAction (g w) (bifundamentalDoubletFirstRep.groupAction (m w) (Φ w))) := by
      have e : bifundamentalDoubletFirstRep.groupAction (g w) (bifundamentalDoubletFirstRep.groupAction (m w) (Φ w)) =
          bifundamentalDoubletFirstRep.positiveAction negationLift (bifundamentalDoubletFirstRep.groupAction (m (w + piMulI)) (Φ (w + piMulI))) := by
        simp only [g, groupAction_mul_apply]
        rw [groupAction_star_groupAction hmw, hper w, positiveAction_negationLift_apply, groupAction_quaternionMul_apply, groupAction_star_groupAction hnG, groupAction_quaternionMul_apply,
          positiveAction_negationLift_apply, groupAction_quaternionMul_apply]
      rw [e]
      exact inSlice_positiveAction_negationLift (inSlice_mono (hsl _ (hshift w hw)) hδ'2)
    exact huniq _ _ hgu h1 h2
  have hgc : ContinuousOn g U := by
    have hmc : ContinuousOn m U := hm.contDiffOn.continuousOn
    have hmc' : ContinuousOn (fun w => m (w + piMulI)) U :=
      hmc.comp (continuous_id.add continuous_const).continuousOn (fun w hw => hshift w hw)
    exact ((continuousOn_const.mul hmc').mul continuousOn_const).mul (continuous_star.comp_continuousOn hmc)
  have hw0 : ((S + 1 : ℝ) : ℂ) ∈ U := by simp [hU]
  have hconst := (hconn ℂ U g hUc.isPreconnected hgc).1 hgG
  refine ⟨S, m, g ((S + 1 : ℝ) : ℂ), hgG _ hw0, hm, fun w hw => ?_, fun w hw => inSlice_mono (hsl w hw) hδ'1⟩
  set γ := g ((S + 1 : ℝ) : ℂ)
  have hγ := hGam3 γ (hgG _ hw0)
  have hgw : g w = γ := hconst w hw _ hw0
  have hmw := hm.mem_unitary w hw
  have e1 : imaginaryUnitGauge * m (w + piMulI) * star imaginaryUnitGauge = γ * m w := by
    rw [← hgw]; simp only [g]
    rw [mul_assoc (imaginaryUnitGauge * m (w + piMulI) * star imaginaryUnitGauge), Unitary.star_mul_self_of_mem hmw, mul_one]
  have e2 : m w = γ * (imaginaryUnitGauge * m (w + piMulI) * star imaginaryUnitGauge) := by
    rw [e1, ← mul_assoc, hγ.2.1, one_mul]
  rw [e2, mul_assoc, imaginaryUnitGauge_conj_eq, ← mul_assoc]

end CylinderFarField
end MonopoleEquations
