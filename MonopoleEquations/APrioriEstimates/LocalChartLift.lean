import MonopoleEquations.APrioriEstimates.ComplexStructureNormalizer
import MonopoleEquations.ConnectionsAndCurvature.SpinCoverLiftAndCocycles
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.QuasiChartPullback
open MonopoleEquations LeftRightQuaternionMul

theorem isSmoothOn_mono {e : Frame} {U U₁ : Set RealFourSpace} (h : e.IsSmoothOn U) (ho : IsOpen U₁) (hs : U₁ ⊆ U) :
    e.IsSmoothOn U₁ := ⟨ho, h.contDiffOn.mono hs, fun x hx => h.isInvertible x (hs hx)⟩

theorem isLocalIsometry_restrict {e e' : Frame} {U U₁ U' U'' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O O' : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    (h : e.IsLocalIsometry U e' U' ψ O) (ho : IsOpen U₁) (hs : U₁ ⊆ U) (ho'' : IsOpen U'') (hs'' : U'' ⊆ U')
    (hm : MapsTo ψ U₁ U'') (hO : ∀ x ∈ U₁, O' x = O x) : e.IsLocalIsometry U₁ e' U'' ψ O' :=
  ⟨isSmoothOn_mono h.source_smoothOn ho hs, isSmoothOn_mono h.target_smoothOn ho'' hs'', h.contDiffOn.mono hs, hm,
    fun x hx v => by rw [hO x hx]; exact h.norm_frameChange_apply x (hs hx) v,
    fun x hx => by rw [hO x hx]; exact h.fderiv_comp_frame_eq x (hs hx)⟩

theorem isTransition_restrict {r s : ℕ} {e e' : Frame} {U U₁ U' U'' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}
    (h : IsTransition e U e' U' ψ k) (ho : IsOpen U₁) (hs : U₁ ⊆ U) (ho'' : IsOpen U'') (hs'' : U'' ⊆ U')
    (hm : MapsTo ψ U₁ U'') : IsTransition e U₁ e' U'' ψ k :=
  ⟨isLocalIsometry_restrict h.isLocalIsometry ho hs ho'' hs'' hm (fun _ _ => rfl), h.contDiffOn.mono hs, fun x hx => h.mem_unitary x (hs hx)⟩

theorem frameChange_eq_of_isLocalIsometry {e e' : Frame} {U U' : Set RealFourSpace} {ψ ψ' : RealFourSpace → RealFourSpace} {O O' : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    (h : e.IsLocalIsometry U e' U' ψ O) (h' : e.IsLocalIsometry U e' U' ψ' O') (hψ : ∀ x ∈ U, ψ x = ψ' x) {x : RealFourSpace}
    (hx : x ∈ U) : O x = O' x := by
  have hd : fderiv ℝ ψ x = fderiv ℝ ψ' x :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (h.source_smoothOn.isOpen.mem_nhds hx) hψ)
  have e1 := h.fderiv_comp_frame_eq x hx
  rw [hd, h'.fderiv_comp_frame_eq x hx, hψ x hx] at e1
  have inj : Function.Injective (e' (ψ' x)) := by
    obtain ⟨E, hE⟩ := h'.target_smoothOn.isInvertible (ψ' x) (h'.mapsTo hx)
    rw [← hE]; exact E.injective
  ext1 v
  exact inj (by simpa using (congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L v) e1).symm)

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {S : ConformalStructureData B} {Ω : Set X} {p : X}

structure LocalChartLift (Q : IsometricBallChart S.metric.frameGeometry Ω p) where
  chartIndex : Fin 𝒜.numCharts
  domain : Set RealFourSpace
  lift : RealFourSpace → SpinGaugeMonoid 2 2
  isOpen_domain : IsOpen domain
  domain_subset : domain ⊆ ball 0 1 ∩ Q.map ⁻¹' (𝒜.chart chartIndex).source
  isTransition : IsTransition Q.frame domain (S.metric.frame chartIndex) (𝒜.chartTarget chartIndex) (𝒜.chart chartIndex ∘ Q.map) lift
  lift_eq_diagonal : ∀ y ∈ domain, lift y = diagonalGaugeElement (lift y).1 (lift y).2.1

variable {Q : IsometricBallChart S.metric.frameGeometry Ω p}

def LocalChartLift.pulledPotential (L : LocalChartLift Q) (c : Configuration 𝒜 2 2 RepresentationSpace) : GaugePotential 2 2 := transitionPotential Q.frame (𝒜.chart L.chartIndex ∘ Q.map) L.lift (c.potential L.chartIndex)
def LocalChartLift.pulledMatterField (L : LocalChartLift Q) (c : Configuration 𝒜 2 2 RepresentationSpace) (y : RealFourSpace) : RepresentationSpace :=
  bifundamentalDoubletFirstRep.positiveAction (L.lift y) (c.matterField L.chartIndex (𝒜.chart L.chartIndex (Q.map y)))

theorem contDiffOn_diagonalGaugeElement {U : Set RealFourSpace} {f g : RealFourSpace → ℍ} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (fun y => diagonalGaugeElement (f y) (g y)) U := by
  refine hf.prodMk (hg.prodMk (ContDiffOn.prodMk ?_ contDiffOn_const))
  refine contDiffOn_pi.2 fun i => ?_
  fin_cases i <;> simpa using hf

local instance instStarModuleRealQuaternion : StarModule ℝ ℍ := ⟨fun c a => by ext <;> simp⟩

theorem contDiff_star_quaternion : ContDiff ℝ ∞ (star : ℍ → ℍ) := (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff

theorem exists_localChartLift_mem_domain [Fact SpinCoverLiftProperties] [Fact LocalIsometryNaturality] (Q : IsometricBallChart S.metric.frameGeometry Ω p) {x : RealFourSpace}
    (hx : x ∈ ball (0 : RealFourSpace) 1) (b : Fin 𝒜.numCharts) (hb : Q.map x ∈ (𝒜.chart b).source) :
    ∃ L : LocalChartLift Q, L.chartIndex = b ∧ x ∈ L.domain := by
  have hI := Q.isLocalIsometry b
  have hV : IsOpen (ball (0 : RealFourSpace) 1 ∩ Q.map ⁻¹' (𝒜.chart b).source) := hI.source_smoothOn.isOpen
  have hOs := (Fact.out : LocalIsometryNaturality).contDiffOn_frameChange hI
  obtain ⟨N, pp, qq, hN, hall⟩ := (Fact.out : SpinCoverLiftProperties).exists_local_sections
  obtain ⟨j, hj⟩ := (hall (Q.frameChange b x) (hI.norm_frameChange_apply x ⟨hx, hb⟩) (Q.det_frameChange_pos b x ⟨hx, hb⟩)).1
  set W := (ball (0 : RealFourSpace) 1 ∩ Q.map ⁻¹' (𝒜.chart b).source) ∩ Q.frameChange b ⁻¹' N j with hW
  have hWo : IsOpen W := hOs.continuousOn.isOpen_inter_preimage hV (hN j).1
  have hWs : W ⊆ ball (0 : RealFourSpace) 1 ∩ Q.map ⁻¹' (𝒜.chart b).source := inter_subset_left
  have hu : ∀ y ∈ W, ‖pp j (Q.frameChange b y)‖ = 1 ∧ ‖qq j (Q.frameChange b y)‖ = 1 ∧
      leftRightMulCLM (pp j (Q.frameChange b y)) (qq j (Q.frameChange b y)) = Q.frameChange b y := fun y hy =>
    (hall (Q.frameChange b y) (hI.norm_frameChange_apply y hy.1) (Q.det_frameChange_pos b y hy.1)).2 j hy.2
  have hPs : ContDiffOn ℝ ∞ (fun y => star (pp j (Q.frameChange b y))) W :=
    contDiff_star_quaternion.comp_contDiffOn ((hN j).2.1.comp (hOs.mono hWs) fun y hy => hy.2)
  have hQs : ContDiffOn ℝ ∞ (fun y => star (qq j (Q.frameChange b y))) W :=
    contDiff_star_quaternion.comp_contDiffOn ((hN j).2.2.comp (hOs.mono hWs) fun y hy => hy.2)
  refine ⟨⟨b, W, fun y => diagonalGaugeElement (star (pp j (Q.frameChange b y))) (star (qq j (Q.frameChange b y))), hWo, hWs,
    ⟨isLocalIsometry_restrict hI hWo hWs hI.target_smoothOn.isOpen subset_rfl (hI.mapsTo.mono_left hWs) fun y hy => ?_,
      contDiffOn_diagonalGaugeElement hPs hQs, fun y hy => ?_⟩, fun y _ => rfl⟩, rfl, ⟨hx, hb⟩, hj⟩
  · show leftRightMulCLM (star (star (pp j (Q.frameChange b y)))) (star (star (qq j (Q.frameChange b y)))) = Q.frameChange b y
    rw [star_star, star_star, (hu y hy).2.2]
  · exact diagonalGaugeElement_mem_unitary (by rw [norm_star, (hu y hy).1]) (by rw [norm_star, (hu y hy).2.1])

end
end MonopoleEquations.QuasiChartPullback
