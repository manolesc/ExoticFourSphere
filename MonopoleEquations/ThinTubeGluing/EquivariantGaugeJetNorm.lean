import MonopoleEquations.ThinTubeGluing.ModelSolutionData
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace EquivariantGaugeLimit

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem integralJetNormSq_nonneg (K : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → A) : 0 ≤ integralJetNormSq K k f :=
  integral_nonneg fun x => jetNormSq_nonneg k f x

theorem jetNormSq_zero (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq 0 f x = ‖f x‖ ^ 2 := by
  simp [jetNormSq, norm_iteratedFDeriv_zero]

theorem integralJetNormSq_congr (K U : Set RealFourSpace) (k : ℕ) (f g : RealFourSpace → A) (hU : IsOpen U) (hK : MeasurableSet K)
    (hKU : K ⊆ U) (h : EqOn f g U) : integralJetNormSq K k f = integralJetNormSq K k g := by
  unfold integralJetNormSq
  refine setIntegral_congr_fun hK fun x hx => ?_
  have hfg : f =ᶠ[𝓝 x] g := h.eventuallyEq_of_mem (hU.mem_nhds (hKU hx))
  simp only [jetNormSq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hfg.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]

theorem apply_eq_of_eqOn_of_mem_closure {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {F G : X → Y} {U O : Set X} {x : X} (hF : ContinuousWithinAt F U x) (hG : ContinuousWithinAt G U x)
    (hOU : O ⊆ U) (hx : x ∈ closure O) (h : EqOn F G O) : F x = G x := by
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique ((hF.mono hOU).tendsto.congr' (eventuallyEq_nhdsWithin_of_eqOn h))
    (hG.mono hOU).tendsto

theorem iteratedFDeriv_eq_of_eqOn_of_mem_closure (U O : Set RealFourSpace) (hU : IsOpen U) (hO : IsOpen O) (hOU : O ⊆ U) (f g : RealFourSpace → A)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hfg : EqOn f g O) (x : RealFourSpace) (hx : x ∈ U)
    (hxc : x ∈ closure O) (j : ℕ) : iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x := by
  have cF : ContinuousOn (iteratedFDeriv ℝ j f) U :=
    ((hf.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top) hU.uniqueDiffOn)).congr
      fun y hy => (iteratedFDerivWithin_of_isOpen j hU hy).symm
  have cG : ContinuousOn (iteratedFDeriv ℝ j g) U :=
    ((hg.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top) hU.uniqueDiffOn)).congr
      fun y hy => (iteratedFDerivWithin_of_isOpen j hU hy).symm
  refine apply_eq_of_eqOn_of_mem_closure (cF x hx) (cG x hx) hOU hxc fun y hy => ?_
  exact ((hfg.eventuallyEq_of_mem (hO.mem_nhds hy)).iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds
end

theorem mixedIntegralJetNormSq_nonneg (K : Set RealFourSpace) (k : ℕ) (v : RealFourSpace → FieldSpace) : 0 ≤ mixedIntegralJetNormSq K k v :=
  add_nonneg (integralJetNormSq_nonneg _ _ _) (integralJetNormSq_nonneg _ _ _)

theorem mixedIntegralJetNormSq_congr (K U : Set RealFourSpace) (k : ℕ) (v w : RealFourSpace → FieldSpace) (hU : IsOpen U) (hK : MeasurableSet K)
    (hKU : K ⊆ U) (h : EqOn v w U) : mixedIntegralJetNormSq K k v = mixedIntegralJetNormSq K k w := by
  unfold mixedIntegralJetNormSq
  rw [integralJetNormSq_congr K U k (potentialPart v) (potentialPart w) hU hK hKU (fun x hx => by simp [potentialPart, h hx]),
    integralJetNormSq_congr K U (k + 1) (spinorPart v) (spinorPart w) hU hK hKU (fun x hx => by simp [spinorPart, h hx])]

theorem fieldGaugeTransform_congr_of_eventuallyEq (e : Frame) (g g' : RealFourSpace → GaugeAmbientAlgebra 2 2) (c : RealFourSpace → FieldSpace) (x : RealFourSpace) (h : g =ᶠ[𝓝 x] g') :
    fieldGaugeTransform e g c x = fieldGaugeTransform e g' c x := by
  have h1 : g x = g' x := h.eq_of_nhds
  have h2 : fderiv ℝ g x = fderiv ℝ g' x := h.fderiv_eq
  simp only [fieldGaugeTransform, gaugeTransform, Frame.directionalDeriv, h1, h2]

end EquivariantGaugeLimit
end MonopoleEquations
