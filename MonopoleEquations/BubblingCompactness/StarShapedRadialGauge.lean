import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeConnectionUniformBounds
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem pow_le_one_add_abs_pow (t : ℝ) {a m : ℕ} (h : a ≤ m) : t ^ a ≤ (1 + |t|) ^ m := by
  have h1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  calc t ^ a ≤ |t ^ a| := le_abs_self _
    _ = |t| ^ a := abs_pow _ _
    _ ≤ (1 + |t|) ^ a := by
        apply pow_le_pow_left₀ (abs_nonneg t)
        linarith
    _ ≤ (1 + |t|) ^ m := pow_le_pow_right₀ h1 h

def infinitesimalActionPi (P : QuaternionicRepresentation r s V) : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] (Fin 4 → (V →L[ℝ] V)) :=
  ContinuousLinearMap.pi fun i => P.infinitesimalAction ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i

theorem uniformContDiffBound_gaugeConnection [Fact UniformContDiffBoundClosure] (P : QuaternionicRepresentation r s V) {ι : Type} (l : Filter ι) (U : ι → Set RealFourSpace)
    (A : ι → GaugePotential r s) (k : ℕ) (h : UniformContDiffBound l U k A) : UniformContDiffBound l U k fun n => P.gaugeConnection (A n) :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (Fin 4 → (V →L[ℝ] V)) ℝ l U).2.2.2.1 k (infinitesimalActionPi P) A h

theorem uniformContDiffBound_of_succ {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {l : Filter ι} {U : ι → Set E} {k : ℕ} {f : ι → E → W}
    (h : UniformContDiffBound l U (k + 1) f) : UniformContDiffBound l U k f := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun n hn => ⟨hn.1, hn.2.1, fun j hj => hn.2.2 j (by omega)⟩⟩

end GaugeConnectionUniformBounds
open GaugeConnectionUniformBounds

theorem starShapedRadialGauge_holds [Fact RadialGaugeExists] [Fact RadialGaugeBound] [Fact GaugeInvarianceProperties] [Fact CovariantCoordinateBounds]
    [Fact UniformContDiffBoundClosure] : StarShapedRadialGauge := by
  intro r s V _ _ _ P τ hP ι l D q R hF hgood hjet
  have hGL := (Fact.out : GaugeInvarianceProperties) r s V P τ hP
  have hex : ∀ n, ∃ g : RealFourSpace → GaugeAmbientAlgebra r s, ((D n).IsSmooth ∧ StarConvex ℝ (q n) (D n).domain) →
      IsSmoothUnitaryOn g (D n).domain ∧ IsRadialGauge (D n).frame (gaugeTransform (D n).frame g (D n).potential) (q n) (D n).domain := by
    intro n
    by_cases h : (D n).IsSmooth ∧ StarConvex ℝ (q n) (D n).domain
    · obtain ⟨g, hg⟩ := (Fact.out : RadialGaugeExists) r s (D n).frame (D n).domain (q n) (D n).potential h.1.frame_isSmoothOn h.2 h.1.potential_contDiffOn
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun _ => 1, fun h' => absurd h' h⟩
  choose g hg using hex
  have hJ : ∀ d, ∃ t, ∀ᶠ n in l, ∀ x ∈ (D n).domain, ((D n).applyGaugeTransform P (g n)).FieldJetBound P d x t := by
    intro d
    obtain ⟨t, ht⟩ := hjet d
    refine ⟨t, ?_⟩
    filter_upwards [ht, hgood] with n hn hG x hx
    have hu := (hg n ⟨hG.1, hG.2.1⟩).1
    exact (((hGL (D n) (g n) hG.1 hu).2 x hx).2.1 d t).2 (hn x hx)
  have hA : ∀ k, UniformContDiffBound l (fun n => (D n).domain) k (fun n => ((D n).applyGaugeTransform P (g n)).potential) := by
    refine (Fact.out : RadialGaugeBound) r s ι l (fun n => (D n).domain) q (fun n => (D n).frame)
      (fun n => ((D n).applyGaugeTransform P (g n)).potential) R hF ?_ ?_
    · filter_upwards [hgood] with n hG
      have h2 := hg n ⟨hG.1, hG.2.1⟩
      exact ⟨hG.2.1, hG.2.2, ((hGL (D n) (g n) hG.1 h2.1).1).potential_contDiffOn, h2.2⟩
    · intro k
      obtain ⟨t, ht⟩ := hJ (k + 2)
      refine ⟨(1 + |t|) ^ (k + 2), ?_⟩
      filter_upwards [ht] with n hn I hI i j x hx
      exact ((hn x hx).fieldStrength_jetLe i j I (by omega)).trans (pow_le_one_add_abs_pow t (by omega))
  have hΦ : ∀ k, UniformContDiffBound l (fun n => (D n).domain) (k + 1) (fun n => ((D n).applyGaugeTransform P (g n)).spinor) := by
    intro k
    refine ((Fact.out : CovariantCoordinateBounds) ι V l (fun n => (D n).domain) (fun n => (D n).frame) hF).2.1 k
      (fun n => P.gaugeConnection ((D n).applyGaugeTransform P (g n)).potential) (fun n => ((D n).applyGaugeTransform P (g n)).spinor)
      (uniformContDiffBound_gaugeConnection P l _ _ k (hA k)) ?_
    obtain ⟨t, ht⟩ := hJ (k + 2)
    refine ⟨(1 + |t|) ^ (k + 2), ?_⟩
    filter_upwards [ht, hgood] with n hn hG
    refine ⟨((hGL (D n) (g n) hG.1 (hg n ⟨hG.1, hG.2.1⟩).1).1).spinor_contDiffOn, fun I hI x hx => ?_⟩
    exact ((hn x hx).spinor_jetLe I (by omega)).trans (pow_le_one_add_abs_pow t (by omega))
  refine ⟨g, ?_, fun k => ⟨hA k, uniformContDiffBound_of_succ (hΦ k)⟩⟩
  filter_upwards [hgood] with n hG
  exact (hg n ⟨hG.1, hG.2.1⟩).1

instance instFactStarShapedRadialGauge
    [Fact RadialGaugeExists] [Fact RadialGaugeBound] [Fact GaugeInvarianceProperties] [Fact CovariantCoordinateBounds] [Fact UniformContDiffBoundClosure] :
    Fact StarShapedRadialGauge := ⟨starShapedRadialGauge_holds⟩

end MonopoleEquations
