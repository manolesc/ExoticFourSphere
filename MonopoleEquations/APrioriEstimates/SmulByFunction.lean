import MonopoleEquations.APrioriEstimates.PerturbationAndUnitaryGauge
import MonopoleEquations.ConnectionsAndCurvature.ConformalChangeAndConstantCurvature
import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.ParallelComplexStructureCurrents
import MonopoleEquations.SectionSpacesAndFibreAlgebras.LocalSmoothConvergence
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ConformalDegreeInvariance

section
variable {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι} {U : Set RealFourSpace}

theorem norm_iteratedFDeriv_smul_le_two_pow_mul {φ : RealFourSpace → ℝ} {ψ : RealFourSpace → W} {V : Set RealFourSpace} (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V)
    (hψ : ContDiffOn ℝ ∞ ψ V) {y : RealFourSpace} (hy : y ∈ V) (j : ℕ) {A B : ℝ}
    (hA : ∀ i ≤ j, ‖iteratedFDeriv ℝ i φ y‖ ≤ A) (hB : ∀ i ≤ j, ‖iteratedFDeriv ℝ i ψ y‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun x => φ x • ψ x) y‖ ≤ 2 ^ j * (A * B) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  rw [← iteratedFDerivWithin_of_isOpen j hV hy]
  refine (norm_iteratedFDerivWithin_smul_le hφ hψ hV.uniqueDiffOn hy (by exact_mod_cast le_top)).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [iteratedFDerivWithin_of_isOpen i hV hy, iteratedFDerivWithin_of_isOpen (j - i) hV hy]
        exact mul_le_mul (hA i hi') (hB _ (Nat.sub_le _ _)) (norm_nonneg _) hA0
    _ = 2 ^ j * (A * B) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose j

theorem exists_norm_iteratedFDeriv_le_of_isCompact {g : RealFourSpace → W} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) {K : Set RealFourSpace} (hK : IsCompact K)
    (hKU : K ⊆ U) (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ j ≤ k, ∀ y ∈ K, ‖iteratedFDeriv ℝ j g y‖ ≤ C := by
  have : ∀ j, ∃ C, ∀ y ∈ K, ‖iteratedFDeriv ℝ j g y‖ ≤ C := fun j => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      ((hg.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top) hU.uniqueDiffOn).mono hKU)
    exact ⟨C, fun y hy => by rw [← iteratedFDerivWithin_of_isOpen j hU (hKU hy)]; exact hC y hy⟩
  choose C hC using this
  refine ⟨∑ j ∈ Finset.range (k + 1), |C j|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun j hj y hy => (hC j y hy).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

theorem tendstoSmoothLocally_smul {a : ι → RealFourSpace → ℝ} {b : RealFourSpace → ℝ} {f : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (ha : TendstoSmoothLocally l U a b) (hf : TendstoSmoothLocally l U f g) :
    TendstoSmoothLocally l U (fun n x => a n x • f n x) (fun x => b x • g x) := by
  refine ⟨ha.isOpen, ha.contDiffOn.smul hf.contDiffOn, fun x hx k => ?_⟩
  obtain ⟨ρ₁, hρ₁, hU₁, hc₁⟩ := ThickeningSmoothConvergence.exists_ball_iteratedFDeriv_sub_le ha hx k
  obtain ⟨ρ₂, hρ₂, -, hc₂⟩ := ThickeningSmoothConvergence.exists_ball_iteratedFDeriv_sub_le hf hx k
  have hm := lt_min hρ₁ hρ₂
  have hm1 := min_le_left ρ₁ ρ₂
  have hm2 := min_le_right ρ₁ ρ₂
  set ρ := min ρ₁ ρ₂ / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hK : closedBall x ρ ⊆ U := (closedBall_subset_ball (by linarith : ρ < ρ₁)).trans hU₁
  have hBU : ball x ρ ⊆ U := ball_subset_closedBall.trans hK
  obtain ⟨Cb, hCb0, hCb⟩ := exists_norm_iteratedFDeriv_le_of_isCompact ha.isOpen ha.contDiffOn (isCompact_closedBall x ρ) hK k
  obtain ⟨Cg, hCg0, hCg⟩ := exists_norm_iteratedFDeriv_le_of_isCompact ha.isOpen hf.contDiffOn (isCompact_closedBall x ρ) hK k
  refine ⟨ρ, hρ, fun ε hε => ?_⟩
  set δ := min 1 (ε / (2 ^ k * (Cb + Cg + 1))) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (2 ^ k * (Cb + Cg + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [hc₁ ρ (by linarith) δ hδ, hc₂ ρ (by linarith) δ hδ] with n h1 h2
  refine ⟨h1.1.smul h2.1, fun j hj y hy => ?_⟩
  have hyK : y ∈ closedBall x ρ := ball_subset_closedBall hy
  have sa : ContDiffOn ℝ ∞ (fun x => a n x - b x) (ball x ρ) := h1.1.sub (ha.contDiffOn.mono hBU)
  have sf : ContDiffOn ℝ ∞ (fun x => f n x - g x) (ball x ρ) := h2.1.sub (hf.contDiffOn.mono hBU)
  have sb : ContDiffOn ℝ ∞ b (ball x ρ) := ha.contDiffOn.mono hBU
  have sg : ContDiffOn ℝ ∞ g (ball x ρ) := hf.contDiffOn.mono hBU
  have cd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : RealFourSpace → F} (i : ℕ),
      ContDiffOn ℝ ∞ φ (ball x ρ) → ContDiffAt ℝ i φ y := fun i h => ThickeningSmoothConvergence.contDiffAt_of_contDiffOn_isOpen isOpen_ball h hy i
  have hdec : iteratedFDeriv ℝ j (fun x => a n x • f n x) y - iteratedFDeriv ℝ j (fun x => b x • g x) y =
      iteratedFDeriv ℝ j (fun x => (a n x - b x) • f n x) y +
        iteratedFDeriv ℝ j (fun x => b x • (f n x - g x)) y := by
    have e1 : (fun x => a n x • f n x) = fun x => (a n x - b x) • f n x + b x • f n x :=
      funext fun x => by rw [sub_smul, sub_add_cancel]
    have e2 : (fun x => b x • (f n x - g x)) = fun x => b x • f n x - b x • g x :=
      funext fun x => smul_sub _ _ _
    have c1 : ContDiffAt ℝ j (fun x => (a n x - b x) • f n x) y := cd j (sa.smul h2.1)
    have c2 : ContDiffAt ℝ j (fun x => b x • f n x) y := cd j (sb.smul h2.1)
    have c3 : ContDiffAt ℝ j (fun x => b x • g x) y := cd j (sb.smul sg)
    rw [e1, e2, fun_iteratedFDeriv_add_apply c1 c2, fun_iteratedFDeriv_sub_apply c2 c3]
    abel
  have b1 : ‖iteratedFDeriv ℝ j (fun x => (a n x - b x) • f n x) y‖ ≤ 2 ^ j * (δ * (Cg + 1)) := by
    refine norm_iteratedFDeriv_smul_le_two_pow_mul isOpen_ball sa h2.1 hy j (fun i hi => ?_) (fun i hi => ?_)
    · have c1 : ContDiffAt ℝ i (a n) y := cd i h1.1
      have c2 : ContDiffAt ℝ i b y := cd i sb
      rw [fun_iteratedFDeriv_sub_apply c1 c2]
      exact h1.2 i (hi.trans hj) y hy
    · have := h2.2 i (hi.trans hj) y hy
      have := hCg i (hi.trans hj) y hyK
      have := norm_le_norm_add_norm_sub' (iteratedFDeriv ℝ i (f n) y) (iteratedFDeriv ℝ i g y)
      rw [add_comm Cg]
      linarith [norm_sub_rev (iteratedFDeriv ℝ i (f n) y) (iteratedFDeriv ℝ i g y)]
  have b2 : ‖iteratedFDeriv ℝ j (fun x => b x • (f n x - g x)) y‖ ≤ 2 ^ j * (Cb * δ) := by
    refine norm_iteratedFDeriv_smul_le_two_pow_mul isOpen_ball sb sf hy j (fun i hi => hCb i (hi.trans hj) y hyK) (fun i hi => ?_)
    have c1 : ContDiffAt ℝ i (f n) y := cd i h2.1
    have c2 : ContDiffAt ℝ i g y := cd i sg
    rw [fun_iteratedFDeriv_sub_apply c1 c2]
    exact h2.2 i (hi.trans hj) y hy
  have hjk : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hj
  rw [hdec]
  refine (norm_add_le _ _).trans ?_
  have : 2 ^ j * (δ * (Cg + 1)) + 2 ^ j * (Cb * δ) ≤ δ * (2 ^ k * (Cb + Cg + 1)) := by
    have h0 : 0 ≤ δ * (Cb + Cg + 1) := by positivity
    nlinarith
  linarith

theorem tendstoSmoothLocally_comp_strictMono {f : ℕ → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally atTop U f g) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : TendstoSmoothLocally atTop U (fun n => f (ψ n)) g :=
  ⟨h.isOpen, h.contDiffOn, fun x hx k =>
    let ⟨ρ, hρ, hc⟩ := h.tendsto_iteratedFDeriv x hx k
    ⟨ρ, hρ, fun ε hε => hψ.tendsto_atTop.eventually (hc ε hε)⟩⟩
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

def smulByFunction (u : X → ℝ) (c : Configuration 𝒜 r s V) : Configuration 𝒜 r s V :=
  ⟨fun a y => 𝒜.localize u a y • c.potential a y, fun a y => 𝒜.localize u a y • c.matterField a y⟩

theorem smulByFunction_smulByFunction_of_mul_eq_one {u v : X → ℝ} (huv : ∀ p, u p * v p = 1) (c : Configuration 𝒜 r s V) :
    smulByFunction u (smulByFunction v c) = c := by
  cases c with
  | mk A Φ =>
    simp only [smulByFunction, FiniteAtlas.localize, Function.comp_apply, smul_smul]
    congr 1 <;> funext a y <;> rw [huv, one_smul]

theorem transformedPotential_congr_of_apply_eq {e e' : Frame} {x : RealFourSpace} (h : e x = e' x) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid r s)
    (A' : GaugePotential r s) : transitionPotential e ψ k A' x = transitionPotential e' ψ k A' x := by
  simp only [transitionPotential, gaugeTransform, Frame.directionalDeriv, Frame.basisVector, h]

theorem isConnection_of_eqOnTargets {M₁ M₂ : CompatibleMetric B} (h : 𝒜.EqOnTargets M₁.frame M₂.frame) {A : Fin 𝒜.numCharts → GaugePotential r s}
    (hA : M₁.IsConnection A) : M₂.IsConnection A :=
  ⟨hA.smooth, fun a b x hx => (hA.eq_transitionPotential a b x hx).trans (transformedPotential_congr_of_apply_eq (h a hx.1) _ _ _)⟩

theorem isSmoothConfiguration_of_eqOnTargets {M₁ M₂ : CompatibleMetric B} (h : 𝒜.EqOnTargets M₁.frame M₂.frame) {c : Configuration 𝒜 r s V}
    (hc : M₁.IsSmoothConfiguration c) : M₂.IsSmoothConfiguration c :=
  ⟨isConnection_of_eqOnTargets h hc.isConnection, hc.isSmoothSection⟩

theorem gaugeTransform_smulByFunction {M₁ M₂ : CompatibleMetric B} {u : X → ℝ} (he : ∀ a, M₂.frame a = (M₁.frame a).conformalRescale (𝒜.localize u a))
    (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (c : Configuration 𝒜 r s V) : M₂.applyGauge g (smulByFunction u c) = smulByFunction u (M₁.applyGauge g c) := by
  simp only [CompatibleMetric.applyGauge, smulByFunction, he]
  congr 1
  · funext a y
    ext i : 1
    simp [gaugeTransform, Frame.conformalRescale, Frame.directionalDeriv, Frame.basisVector, map_smul, smul_sub]
  · funext a y
    simp [map_smul]

theorem infinitesimalGaugeAction_conformalRescale (e : Frame) (w : RealFourSpace → ℝ) (A : GaugePotential r s) (Φ : RealFourSpace → V) (ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s)
    (x : RealFourSpace) : P.infinitesimalGaugeAction (e.conformalRescale w) (fun y => w y • A y) (fun y => w y • Φ y) ξ x =
      w x • P.infinitesimalGaugeAction e A Φ ξ x := by
  simp only [QuaternionicRepresentation.infinitesimalGaugeAction, covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, Frame.basisVector, Frame.conformalRescale, adjointConnection]
  refine WithLp.ofLp_injective 2 ?_
  simp only [WithLp.ofLp_smul, Prod.smul_mk]
  refine Prod.ext ?_ ?_
  · ext i
    simp [map_smul, smul_add]
  · simp [map_smul]

theorem isIrreducible_smulByFunction {M₁ M₂ : CompatibleMetric B} {u : X → ℝ} (hpos : ∀ p, 0 < u p)
    (he : ∀ a, M₂.frame a = (M₁.frame a).conformalRescale (𝒜.localize u a)) {c : Configuration 𝒜 r s V} (h : M₁.HasTrivialStabilizer c) :
    M₂.HasTrivialStabilizer (smulByFunction u c) := by
  have hl : ∀ a y, 𝒜.localize u a y ≠ 0 := fun a y => (hpos _).ne'
  refine ⟨fun ξ hξ h0 => h.1 ξ hξ fun a x hx => ?_, fun g hg hA hΦ => ?_⟩
  · have := h0 a x hx
    rw [he a] at this
    erw [infinitesimalGaugeAction_conformalRescale] at this
    exact (smul_eq_zero.1 this).resolve_left (hl a x)
  · rw [gaugeTransform_smulByFunction he] at hA hΦ
    exact h.2 g hg (fun a x hx => smul_right_injective _ (hl a x) (hA a hx))
      (fun a x hx => smul_right_injective _ (hl a x) (hΦ a hx))

theorem isSmoothConfiguration_smulByFunction [Fact ExistsConformalCompatibleMetric] [Fact AtlasPropertiesHold] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) {M₁ M₂ : CompatibleMetric B}
    {u : X → ℝ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) (hpos : ∀ p, 0 < u p)
    (he : ∀ a, M₂.frame a = (M₁.frame a).conformalRescale (𝒜.localize u a)) {c : Configuration 𝒜 r s V} (hc : M₁.IsSmoothConfiguration c) :
    M₂.IsSmoothConfiguration (smulByFunction u c) := by
  obtain ⟨M', he', -, hpot, -⟩ := ((@Fact.out ExistsConformalCompatibleMetric _) M₁ hP).1 u hu hpos
  have hA : M₂.IsConnection (smulByFunction u c).potential :=
    isConnection_of_eqOnTargets (fun a x _ => by rw [he', he]) ((hpot c.potential).1 hc.isConnection)
  refine ⟨hA, fun a => ((((@Fact.out AtlasPropertiesHold _) 𝒜).isSmooth_localize hu) a).smul (hc.isSmoothSection.1 a), fun a b x hx => ?_⟩
  show 𝒜.localize u a x • c.matterField a x = B.positiveActionCocycle a b x (𝒜.localize u b (𝒜.transition a b x) • c.matterField b (𝒜.transition a b x))
  rw [map_smul, ← hc.isSmoothSection.2 a b x hx, ((@Fact.out AtlasPropertiesHold _) 𝒜).isCompatible_localize u a b x hx]
end

end ConformalDegreeInvariance
end MonopoleEquations
