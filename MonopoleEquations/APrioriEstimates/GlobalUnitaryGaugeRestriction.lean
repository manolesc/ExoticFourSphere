import MonopoleEquations.APrioriEstimates.GlobalUnitaryGaugeIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace GlobalUnitaryGauge

section
variable {r s : ℕ}

theorem isTransition_restrict {e e' : Frame} {U U' V W : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}
    (h : IsTransition e U e' U' ψ k) (hV : IsOpen V) (hVU : V ⊆ U) (hW : IsOpen W) (hWU : W ⊆ U')
    (hm : MapsTo ψ V W) : IsTransition e V e' W ψ k :=
  ⟨⟨⟨hV, h.isLocalIsometry.source_smoothOn.contDiffOn.mono hVU, fun x hx => h.isLocalIsometry.source_smoothOn.isInvertible x (hVU hx)⟩,
    ⟨hW, h.isLocalIsometry.target_smoothOn.contDiffOn.mono hWU, fun x hx => h.isLocalIsometry.target_smoothOn.isInvertible x (hWU hx)⟩,
    h.isLocalIsometry.contDiffOn.mono hVU, hm, fun x hx => h.isLocalIsometry.norm_frameChange_apply x (hVU hx), fun x hx => h.isLocalIsometry.fderiv_comp_frame_eq x (hVU hx)⟩,
    h.contDiffOn.mono hVU, fun x hx => h.mem_unitary x (hVU hx)⟩

theorem frame_smoothOn_mono {e : Frame} {U V : Set RealFourSpace} (h : e.IsSmoothOn U) (hV : IsOpen V) (hVU : V ⊆ U) :
    e.IsSmoothOn V := ⟨hV, h.contDiffOn.mono hVU, fun x hx => h.isInvertible x (hVU hx)⟩

theorem FrameGaugeCondition.mono {e : Frame} {U V : Set RealFourSpace} {f : RealFourSpace → ℝ} {a : GaugePotential 2 2} {φ : RealFourSpace → RepresentationSpace}
    (h : IsUnitaryGauge e U f a φ) (hV : IsOpen V) (hVU : V ⊆ U) : IsUnitaryGauge e V f a φ :=
  ⟨frame_smoothOn_mono h.frame_isSmoothOn hV hVU, h.contDiffOn_f.mono hVU, h.contDiffOn_potential.mono hVU, h.contDiffOn_spinor.mono hVU,
    fun x hx => h.mem_normalSlice x (hVU hx)⟩

theorem isLocallyGaugeEquivalent_restrict {D : LocalConfiguration 2 2 RepresentationSpace} {A : GaugePotential 2 2} {Ψ : RealFourSpace → RepresentationSpace} (h : D.IsLocallyGaugeEquivalent A Ψ) {V : Set RealFourSpace}
    (hV : IsOpen V) (hVU : V ⊆ D.domain) : (D.restrict V).IsLocallyGaugeEquivalent A Ψ := by
  intro y hy
  obtain ⟨r, hr, g, hb, hg, heq⟩ := h y (hVU hy)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV y hy
  refine ⟨min r ε, lt_min hr hε, g, ?_, ?_, ?_⟩
  · exact (ball_subset_ball (min_le_right _ _)).trans hεV
  · exact ⟨hg.contDiffOn.mono (ball_subset_ball (min_le_left _ _)),
      fun z hz => hg.mem_unitary z (ball_subset_ball (min_le_left _ _) hz)⟩
  · intro z hz
    exact heq z (ball_subset_ball (min_le_left _ _) hz)
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem chart_symm_transition {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    (𝒜.chart b).symm (𝒜.transition a b x) = (𝒜.chart a).symm x := (𝒜.chart b).left_inv hx.2

theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2

theorem transition_mem_chartTargetOver {O : Set X} {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (hO : x ∈ 𝒜.chartTargetOver O a) :
    𝒜.transition a b x ∈ 𝒜.chartTargetOver O b := ⟨transition_mem_chartTarget hx, by
  show (𝒜.chart b).symm (𝒜.transition a b x) ∈ O
  rw [chart_symm_transition hx]; exact hO.2⟩

theorem transition_mem_chartTargetOver_iff {O : Set X} {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    𝒜.transition a b x ∈ 𝒜.chartTargetOver O b ↔ x ∈ 𝒜.chartTargetOver O a := by
  refine ⟨fun h => ⟨hx.1, ?_⟩, transition_mem_chartTargetOver hx⟩
  have := h.2
  simp only [mem_preimage] at this ⊢
  rwa [chart_symm_transition hx] at this

theorem localize_transition {α : Type} (u : X → α) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    𝒜.localize u b (𝒜.transition a b x) = 𝒜.localize u a x := by
  show u ((𝒜.chart b).symm (𝒜.transition a b x)) = u ((𝒜.chart a).symm x)
  rw [chart_symm_transition hx]
end

theorem exists_smooth_bump_eq_one {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] {Ω : Set X} (hΩ : IsOpen Ω) {p : X} (hp : p ∈ Ω) :
    ∃ ζ : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ζ ∧ ζ p = 1 ∧ tsupport ζ ⊆ Ω := by
  obtain ⟨t, ht, htc, htΩ⟩ := exists_mem_nhds_isClosed_subset (hΩ.mem_nhds hp)
  obtain ⟨f, hf, -, hsupp, h1⟩ := exists_contMDiff_support_eq_eq_one_iff (𝓡 4) (n := ⊤)
    isOpen_interior isClosed_singleton (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 ht))
  refine ⟨f, hf, (h1 p).1 rfl, ?_⟩
  unfold tsupport
  rw [hsupp]
  exact (closure_minimal interior_subset htc).trans htΩ

theorem diagonalImagUnit_eq : diagonalImagUnit = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (((![imaginaryUnits 0, imaginaryUnits 0] : Fin 2 → ℍ), (0 : Fin 2 → ℂ)) : GaugeAmbientAlgebra 2 2) := by
  ext (⟨a, k⟩ | b)
  · fin_cases a <;> fin_cases k <;> simp [diagonalImagUnit, InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.basisVector, imCoords, imaginaryUnits]
  · simp [diagonalImagUnit, InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.basisVector]

theorem seedPotential_eq_add (e : Frame) (f : RealFourSpace → ℝ) (y : RealFourSpace) :
    seedPotential e f y = e.selfDualConnectionPotential y + e.reducedPotentialDifference (e.scaledComplexGradient (1 / 4) f) y := by
  ext1 i
  simp only [seedPotential, Frame.selfDualConnectionPotential, Frame.reducedPotentialDifference, PiLp.add_apply, PiLp.toLp_apply, diagonalImagUnit_eq, ← map_add,
    ← map_smul, quarterComplexGradient]
  congr 1
  refine Prod.ext (funext fun m => ?_) (funext fun m => by simp)
  fin_cases m <;> simp [Frame.connectionFormJKPart, Frame.connectionFormICoeff, add_smul] <;> abel

end GlobalUnitaryGauge
end MonopoleEquations
