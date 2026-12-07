import MonopoleEquations.ThickenedFiniteIndexSystems.ActionSaturation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace EquivariantCutoffSection
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G} {z₀ : ℝ × X} {N : Set (ℝ × X)} {ξ : ℝ × X → L} {s : ℝ × X → X}

open Classical in
def equivariantCutoffSection (𝒢 : ParametrizedGaugeSystem X Y L L' G) (z₀ : ℝ × X) (N : Set (ℝ × X)) (b : ℝ × X → ℝ) (y : Y) (t : ℝ) (x : X) :
    Y :=
  if h : ∃ p : G × X, (t, p.2) ∈ N ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (p.2 - z₀.2) = 0 ∧ 𝒢.action t p.1 p.2 = x then
    𝒢.equationAction h.choose.1 (b (t, h.choose.2) • y) else 0

theorem equivariantCutoffSection_action_of_mem_slice (hv : 𝒢.IsAdmissible) (hs : 𝒢.IsLocalSlice z₀ N ξ s) (b : ℝ × X → ℝ) (y : Y) {t : ℝ} {x : X}
    (g : G) (h1 : (t, x) ∈ N) (h2 : 𝒢.gaugeFixing z₀.1 z₀.2 (x - z₀.2) = 0) :
    equivariantCutoffSection 𝒢 z₀ N b y t (𝒢.action t g x) = 𝒢.equationAction g (b (t, x) • y) := by
  have h : ∃ p : G × X, (t, p.2) ∈ N ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (p.2 - z₀.2) = 0 ∧
      𝒢.action t p.1 p.2 = 𝒢.action t g x := ⟨(g, x), h1, h2, rfl⟩
  rw [equivariantCutoffSection, dif_pos h]
  obtain ⟨a1, a2, a3⟩ := h.choose_spec
  generalize h.choose = p at a1 a2 a3
  have e : 𝒢.action t (g⁻¹ * p.1) p.2 = x := by rw [hv.act_mul, a3, action_inv_action hv]
  have tr := hs.triv_of_gaugeFixed_of_act_gaugeFixed t p.2 (g⁻¹ * p.1) a1 (e ▸ h1) a2 (e ▸ h2)
  have e1 : p.2 = x := by rw [← e, tr.1]
  have e2 : 𝒢.equationAction p.1 = 𝒢.equationAction g := by
    have := tr.2.1
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm
  rw [e1, e2]

theorem equivariantCutoffSection_action (hv : 𝒢.IsAdmissible) (hs : 𝒢.IsLocalSlice z₀ N ξ s) (b : ℝ × X → ℝ) (y : Y) (t : ℝ) (x : X)
    (g : G) : equivariantCutoffSection 𝒢 z₀ N b y t (𝒢.action t g x) = 𝒢.equationAction g (equivariantCutoffSection 𝒢 z₀ N b y t x) := by
  by_cases h : ∃ p : G × X, (t, p.2) ∈ N ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (p.2 - z₀.2) = 0 ∧ 𝒢.action t p.1 p.2 = x
  · obtain ⟨p, a1, a2, rfl⟩ := h
    rw [← hv.act_mul, equivariantCutoffSection_action_of_mem_slice hv hs b y _ a1 a2, equivariantCutoffSection_action_of_mem_slice hv hs b y _ a1 a2, map_mul]
    rfl
  · rw [equivariantCutoffSection, equivariantCutoffSection, dif_neg h, dif_neg, map_zero]
    rintro ⟨p, a1, a2, a3⟩
    exact h ⟨(g⁻¹ * p.1, p.2), a1, a2, by rw [hv.act_mul, a3, action_inv_action hv]⟩

theorem mem_saturation_of_equivariantCutoffSection_ne_zero (hv : 𝒢.IsAdmissible) (hs : 𝒢.IsLocalSlice z₀ N ξ s) (b : ℝ × X → ℝ) (y : Y) {z : ℝ × X}
    (hz : equivariantCutoffSection 𝒢 z₀ N b y z.1 z.2 ≠ 0) :
    z ∈ saturation 𝒢 {w | b w ≠ 0 ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (w.2 - z₀.2) = 0} := by
  obtain ⟨t, x⟩ := z
  by_cases h : ∃ p : G × X, (t, p.2) ∈ N ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (p.2 - z₀.2) = 0 ∧ 𝒢.action t p.1 p.2 = x
  · obtain ⟨p, a1, a2, rfl⟩ := h
    simp only at hz
    rw [equivariantCutoffSection_action_of_mem_slice hv hs b y _ a1 a2] at hz
    refine ⟨p.1⁻¹, ?_⟩
    simp only [action_inv_action hv]
    refine ⟨fun h0 => hz ?_, a2⟩
    rw [h0, zero_smul, map_zero]
  · exact absurd (dif_neg h) hz

theorem equivariantCutoffSection_eq_of_action_mem (hv : 𝒢.IsAdmissible) (hs : 𝒢.IsLocalSlice z₀ N ξ s) (b : ℝ × X → ℝ) (y : Y) (g : G) {z : ℝ × X}
    (hz : (z.1, 𝒢.action z.1 g z.2) ∈ N) :
    equivariantCutoffSection 𝒢 z₀ N b y z.1 z.2 = (𝒢.equationAction g⁻¹ : Y →L[ℝ] Y) (b (z.1, s (z.1, 𝒢.action z.1 g z.2)) •
      𝒢.equationAction (𝒢.expMap (ξ (z.1, 𝒢.action z.1 g z.2))) y) := by
  obtain ⟨a1, a2, a3⟩ := hs.slice_decomposition _ hz
  have := equivariantCutoffSection_action_of_mem_slice hv hs b y (g⁻¹ * 𝒢.expMap (ξ (z.1, 𝒢.action z.1 g z.2))) a1 a2
  simp only at this a3
  rw [hv.act_mul, a3, action_inv_action hv] at this
  rw [this, map_mul, ← map_smul]
  rfl

theorem contDiff_equationAction_expMap_apply (hv : 𝒢.IsAdmissible) (y : Y) : ContDiff ℝ ∞ fun η => 𝒢.equationAction (𝒢.expMap η) y :=
  hv.contDiff_equationAction_exp.clm_apply contDiff_const

theorem equivariantCutoffSection_eventuallyEq_of_action_mem (hv : 𝒢.IsAdmissible) (hs : 𝒢.IsLocalSlice z₀ N ξ s) (b : ℝ × X → ℝ) (y : Y) (g : G) {z : ℝ × X}
    (hz : (z.1, 𝒢.action z.1 g z.2) ∈ N) :
    (fun z : ℝ × X => equivariantCutoffSection 𝒢 z₀ N b y z.1 z.2) =ᶠ[𝓝 z] fun z =>
      (𝒢.equationAction g⁻¹ : Y →L[ℝ] Y) (b (z.1, s (z.1, 𝒢.action z.1 g z.2)) •
      𝒢.equationAction (𝒢.expMap (ξ (z.1, 𝒢.action z.1 g z.2))) y) := by
  filter_upwards [(hs.isOpen.preimage (contDiff_prodMk_action hv g).continuous).mem_nhds hz] with w hw
  exact equivariantCutoffSection_eq_of_action_mem hv hs b y g hw

theorem contDiffAt_cutoff_and_slice_comp_action (hv : 𝒢.IsAdmissible) (hs : 𝒢.IsLocalSlice z₀ N ξ s) {b : ℝ × X → ℝ} (hb : ContDiff ℝ ∞ b)
    (g : G) {z : ℝ × X} (hz : (z.1, 𝒢.action z.1 g z.2) ∈ N) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X => b (z.1, s (z.1, 𝒢.action z.1 g z.2))) z ∧
    ContDiffAt ℝ ∞ (fun z : ℝ × X => ξ (z.1, 𝒢.action z.1 g z.2)) z :=
  ⟨hb.contDiffAt.comp z (contDiffAt_fst.prodMk
    ((hs.contDiffOn_slicePoint.contDiffAt (hs.isOpen.mem_nhds hz)).comp z (contDiff_prodMk_action hv g).contDiffAt)),
   (hs.contDiffOn_generator.contDiffAt (hs.isOpen.mem_nhds hz)).comp z (contDiff_prodMk_action hv g).contDiffAt⟩

theorem contDiffAt_equivariantCutoffSection (hv : 𝒢.IsAdmissible) (hs : 𝒢.IsLocalSlice z₀ N ξ s) {b : ℝ × X → ℝ} (hb : ContDiff ℝ ∞ b)
    (y : Y) {z : ℝ × X} (hz : z ∈ saturation 𝒢 N) :
    ContDiffAt ℝ ∞ (fun z : ℝ × X => equivariantCutoffSection 𝒢 z₀ N b y z.1 z.2) z := by
  obtain ⟨g, hg⟩ := hz
  obtain ⟨p1, p2⟩ := contDiffAt_cutoff_and_slice_comp_action hv hs hb g hg
  refine ContDiffAt.congr_of_eventuallyEq ?_ (equivariantCutoffSection_eventuallyEq_of_action_mem hv hs b y g hg)
  exact (𝒢.equationAction g⁻¹ : Y →L[ℝ] Y).contDiff.contDiffAt.comp z
    (p1.smul ((contDiff_equationAction_expMap_apply hv y).contDiffAt.comp z p2))

theorem isFiniteRankLimit_fderiv_smul_comp [Fact ApproximableIsClosedIdeal] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L]
    (A : Y →L[ℝ] Y) {c : X → ℝ} {η : X → L} {Φ : L → Y} {x : X} (hc : DifferentiableAt ℝ c x)
    (hη : DifferentiableAt ℝ η x) (hΦ : DifferentiableAt ℝ Φ (η x)) (hK : IsFiniteRankLimit (fderiv ℝ Φ (η x))) :
    IsFiniteRankLimit (fderiv ℝ (fun x => A (c x • Φ (η x))) x) := by
  have h := A.hasFDerivAt.comp x (hc.hasFDerivAt.smul (hΦ.hasFDerivAt.comp x hη.hasFDerivAt))
  have h' := h.fderiv
  have I : ApproximableIsClosedIdeal := Fact.out
  have e : (fderiv ℝ c x).smulRight (Φ (η x)) =
      (ContinuousLinearMap.toSpanSingleton ℝ (Φ (η x))) ∘L fderiv ℝ c x := by
    ext v; simp
  have k1 : IsFiniteRankLimit ((fderiv ℝ c x).smulRight (Φ (η x))) := by
    rw [e]
    exact (I X ℝ Y).2.2.2.2.2.1 _ _ ((I ℝ Y Y).1 _ ((I ℝ Y Y).2.2.2.2.2.2.2.2 _ (Or.inl inferInstance)))
  have k2 : IsFiniteRankLimit (c x • (fderiv ℝ Φ (η x) ∘L fderiv ℝ η x)) :=
    (I X Y Y).2.2.1 _ _ ((I X L Y).2.2.2.2.2.1 _ _ hK)
  have k3 := (I X Y Y).2.2.2.2.1 _ A ((I X Y Y).2.1 _ _ k2 k1)
  exact (congrArg IsFiniteRankLimit h').mpr k3

theorem isFiniteRankLimit_fderiv_equivariantCutoffSection [Fact ApproximableIsClosedIdeal] [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L]
    (hv : 𝒢.IsAdmissible) (ha : 𝒢.AdmitsCutoffPerturbation) (hs : 𝒢.IsLocalSlice z₀ N ξ s) {b : ℝ × X → ℝ}
    (hb : ContDiff ℝ ∞ b) (y : Y) {t : ℝ} {x : X} (hz : (t, x) ∈ saturation 𝒢 N) :
    IsFiniteRankLimit (fderiv ℝ (equivariantCutoffSection 𝒢 z₀ N b y t) x) := by
  obtain ⟨g, hg⟩ := hz
  obtain ⟨p1, p2⟩ := contDiffAt_cutoff_and_slice_comp_action hv hs hb g hg
  have hi : ContDiff ℝ ∞ fun x : X => ((t, x) : ℝ × X) := contDiff_const.prodMk contDiff_id
  have ev := (equivariantCutoffSection_eventuallyEq_of_action_mem hv hs b y g hg).comp_tendsto (hi.continuous.tendsto x)
  have ev' : equivariantCutoffSection 𝒢 z₀ N b y t =ᶠ[𝓝 x] fun x =>
      (𝒢.equationAction g⁻¹ : Y →L[ℝ] Y) (b (t, s (t, 𝒢.action t g x)) • 𝒢.equationAction (𝒢.expMap (ξ (t, 𝒢.action t g x))) y) := ev
  rw [ev'.fderiv_eq]
  exact isFiniteRankLimit_fderiv_smul_comp (𝒢.equationAction g⁻¹ : Y →L[ℝ] Y) (c := fun x => b (t, s (t, 𝒢.action t g x)))
    (η := fun x => ξ (t, 𝒢.action t g x)) (Φ := fun η => 𝒢.equationAction (𝒢.expMap η) y)
    ((p1.comp x hi.contDiffAt).differentiableAt (by simp))
    ((p2.comp x hi.contDiffAt).differentiableAt (by simp))
    ((contDiff_equationAction_expMap_apply hv y).contDiffAt.differentiableAt (by simp)) (ha.isFiniteRankLimit_fderiv_equationAction _ _)

end EquivariantCutoffSection
open EquivariantCutoffSection

theorem existsEquivariantCutoffPerturbation [Fact HasLocalSlices] [Fact LocallyProperModGauge] [Fact OperationsPreserveAdmissibility] [Fact ApproximableIsClosedIdeal] : ExistsEquivariantCutoffPerturbation := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 hv ha z₀ hz₀ N₀ hN₀ y
  obtain ⟨N, ξ, s, hNN, hs⟩ := (Fact.out : HasLocalSlices) X Y L L' G 𝒢 hv z₀ hz₀.1 N₀ hN₀
  obtain ⟨-, C, -, -, -, -, hC, hCN, -, ⟨ρ, hρ, hρC⟩, hp⟩ := (Fact.out : LocallyProperModGauge) X Y L L' G 𝒢
    ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hv).1 z₀ hz₀.1 N (hs.isOpen.mem_nhds hs.basepoint_mem)
  obtain ⟨b, hb, hb1, hb0⟩ := exists_contDiff_bump_eq_one_support_closedBall ha.hasSmoothBumpFunction z₀ hρ
  set D : Set (ℝ × X) := {w | b w ≠ 0 ∧ 𝒢.gaugeFixing z₀.1 z₀.2 (w.2 - z₀.2) = 0} with hD
  have hDC : D ⊆ C := fun w hw => hρC w (hb0 w hw.1) hw.2
  have hzero : ∀ z, z ∉ closure (saturation 𝒢 D) →
      (fun z : ℝ × X => equivariantCutoffSection 𝒢 z₀ N b y z.1 z.2) =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with w hw
    by_contra h
    exact hw (subset_closure (mem_saturation_of_equivariantCutoffSection_ne_zero hv hs b y h))
  refine ⟨equivariantCutoffSection 𝒢 z₀ N b y, 𝒢.domain ∩ (saturation 𝒢 N ∪ (closure (saturation 𝒢 D))ᶜ),
    ⟨hv.isOpen_domain.inter ((isOpen_saturation hv hs.isOpen).union isClosed_closure.isOpen_compl), ?_⟩,
    inter_subset_left, ?_, ⟨?_, fun t x g _ => equivariantCutoffSection_action hv hs b y t x g, ?_⟩, ?_, ?_⟩
  · rintro t x g ⟨h1, h2 | h2⟩
    · exact ⟨hv.act_mem_domain _ _ _ h1, Or.inl (action_mem_saturation hv g h2)⟩
    · refine ⟨hv.act_mem_domain _ _ _ h1, Or.inr fun h => h2 ?_⟩
      have := action_mem_closure_saturation hv g⁻¹ h
      rwa [action_inv_action hv] at this
  · intro z hz
    refine ⟨hz.1, ?_⟩
    by_cases h : z ∈ closure (saturation 𝒢 D)
    · obtain ⟨g, hg⟩ := mem_saturation_of_mem_closure_saturation hv ha hDC (fun w hw => hb0 w hw.1) hC (fun w hw => (hCN hw).2) hp hz h
      exact Or.inl ⟨g, (hCN hg).1⟩
    · exact Or.inr h
  · rintro z ⟨-, h | h⟩
    · exact (contDiffAt_equivariantCutoffSection hv hs hb y h).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hzero z h)).contDiffWithinAt
  · rintro t x ⟨-, h | h⟩
    · exact isFiniteRankLimit_fderiv_equivariantCutoffSection hv ha hs hb y h
    · have hi : Continuous fun x : X => ((t, x) : ℝ × X) := by fun_prop
      have ev : equivariantCutoffSection 𝒢 z₀ N b y t =ᶠ[𝓝 x] fun _ => 0 := (hzero _ h).comp_tendsto (hi.tendsto x)
      rw [ev.fderiv_eq, fderiv_fun_const]
      have I : ApproximableIsClosedIdeal := Fact.out
      have := (I X ℝ Y).2.2.2.2.2.1 (0 : ℝ →L[ℝ] Y) (0 : X →L[ℝ] ℝ)
        ((I ℝ Y Y).1 _ ((I ℝ Y Y).2.2.2.2.2.2.2.2 _ (Or.inl inferInstance)))
      rw [ContinuousLinearMap.zero_comp] at this
      exact this
  · have := equivariantCutoffSection_action_of_mem_slice hv hs b y (t := z₀.1) (x := z₀.2) 1 hs.basepoint_mem (by simp)
    rw [hv.act_one, hb1, one_smul, map_one] at this
    exact this
  · intro z _ h
    obtain ⟨g, hg⟩ := mem_saturation_of_equivariantCutoffSection_ne_zero hv hs b y h
    exact ⟨g, hNN (hCN (hDC hg)).1⟩

instance instFactExistsEquivariantCutoffPerturbation
    [Fact HasLocalSlices] [Fact LocallyProperModGauge] [Fact OperationsPreserveAdmissibility] [Fact ApproximableIsClosedIdeal] : Fact ExistsEquivariantCutoffPerturbation := ⟨existsEquivariantCutoffPerturbation⟩

end MonopoleEquations
