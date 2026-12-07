import MonopoleEquations.NeckSplicingLimits.AtomResolutionNormalForm
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open BubbleTreeResolution in
theorem exists_bubbleTree [Fact ExistsFiniteForestResolution] [Fact ExistsNormalFormResolvingNode] [Fact RootLimitAtomConvergence] [Fact CoordinatePotentialComparison] [Fact NeckEstimates]
    [Fact EnergyDensityProperties] : BubbleTreeExtractionExists := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p κ ι l z B' z' S g m k hC hz hL
  have hsrc : ∀ q : X, q ∈ (𝒜.chart (𝒜.chartIndex q)).source := fun q => (𝒜.exists_mem_chart_source q).choose_spec
  have hx : ∀ q : X, 𝒜.chart (𝒜.chartIndex q) q ∈ 𝒜.chartTarget (𝒜.chartIndex q) := fun q => (𝒜.chart _).map_source (hsrc q)
  have hRA := (Fact.out : RootLimitAtomConvergence) r s V X P 𝒜 B 𝒟.metric hS.isAdmissible 𝒟.isSmoothFamily_metric ι l (fun _ => ⟨B, hB⟩)
    (fun n => (z n).time) (fun n => (z n).configuration) B' z'.time z'.configuration S g hL.tendstoModGauge
    (hz.mono fun n h => ⟨h.2.1, h.1.isSmoothConfiguration⟩) m hL.energyConcentration
  choose R hR0 hR1 hRU Cc Kc hCK using fun q : S => hC.2 (𝒜.chartIndex q) _ (hx q)
  choose! jf hjf using hCK
  set jj : S → ι → ℕ → RealFourSpace → ℝ := fun q n => jf q ⟨B, hB⟩ (z n) with hjj
  have hLF : ∀ q : S, ControlledFamilyOnBall (l : Filter ι) (Cc q) (Kc q) (frameSeq 𝒟 z (𝒜.chartIndex q)) (potentialSeq z (𝒜.chartIndex q)) (jj q)
      (𝒜.chart (𝒜.chartIndex q) q) (R q) ((𝒟.metric z'.time).frame (𝒜.chartIndex q)) := fun q =>
    ⟨⟨hR0 q, hR1 q⟩, ⟨isOpen_ball, ((𝒟.metric z'.time).frame_isSmoothOn _).contDiffOn.mono (hRU q),
      fun x hx => ((𝒟.metric z'.time).frame_isSmoothOn _).isInvertible x (hRU q hx)⟩,
      smoothConvergenceOn_mono (hRA q q.2 (𝒜.chartIndex q) (hsrc q)).1 isOpen_ball (hRU q),
      hz.mono fun n h => (hjf q _ _ h).1⟩
  obtain ⟨n, par, rt, att, nd, h1, h2, h3, h4⟩ := exists_forest_resolvesAtomInNormalForm P hS.isAdmissible l S Cc Kc (fun q => frameSeq 𝒟 z (𝒜.chartIndex q))
    (fun q => potentialSeq z (𝒜.chartIndex q)) jj (fun q => 𝒜.chart (𝒜.chartIndex q) q) R (fun q => (𝒟.metric z'.time).frame (𝒜.chartIndex q)) hLF
    (fun q => ⟨fun _ => 𝒜.chart (𝒜.chartIndex q) q, fun _ => 1, ∑ f, m q f⟩)
    (fun q => (hRA q q.2 (𝒜.chartIndex q) (hsrc q)).2)
  let T : BubbleTree B p.numWords k :=
    { bundle := B', configuration := z', numVertices := n, parent := par, basePoint := fun v => ((nd v).1 : X), chartIndex := fun v => 𝒜.chartIndex (nd v).1,
      spinFrame := fun v => (nd v).2.rotation,
      attachingPoint := fun v => if par v = none then 𝒜.chart (𝒜.chartIndex (nd v).1) (nd v).1 else att v,
      bubble := fun v => (nd v).2.limitConnection, gaugeIdentification := fun _ => 1, baseComponent := fun _ => 0, bubbleComponent := fun _ _ _ => 0 }
  have hatt : ∀ v u, par v = some u → T.attachingPoint v = att v := fun v u h => by simp [T, h]
  have hkids : ∀ v, T.childAttachPoints v = ↑(nd v).2.bubblePoints := by
    intro v
    ext y
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [hatt c v hc]
      exact (h1 c v hc).2.2.1
    · intro hy
      obtain ⟨c, ⟨hc, hcy⟩, -⟩ := h4 v y hy
      exact ⟨c, hc, (hatt c v hc).trans hcy⟩
  have hAR : ∀ v, ∃ a : EnergyAtom ι, a.scale = (fun n => parentScale par (fun v => (nd v).2.scale) v n) ∧
      ResolvesAtomInNormalForm (l : Filter ι) (frameSeq 𝒟 z (𝒜.chartIndex (nd v).1)) (potentialSeq z (𝒜.chartIndex (nd v).1)) (jj (nd v).1)
        (𝒜.chart (𝒜.chartIndex (nd v).1) (nd v).1) a (nd v).2 := by
    intro v
    cases hp : par v with
    | none =>
      obtain ⟨hq, h⟩ := h2 v hp
      rw [← hq] at h
      exact ⟨_, by funext n; simp [parentScale, hp], h⟩
    | some u =>
      obtain ⟨-, hq, -, h⟩ := h1 v u hp
      rw [← hq] at h
      exact ⟨_, by funext n; simp [parentScale, hp, BubbleNode.childAtom], h⟩
  refine ⟨T, fun v => (nd v).2.center, fun v => (nd v).2.scale, fun v => (nd v).2.gauge, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨hL.tendstoModGauge, hL.energyConcentration, ?_, hz.mono fun n h => ⟨h.2.1, h.1.isSmoothConfiguration⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      constructor
      · intro hx'
        obtain ⟨v, ⟨hv, hrt⟩, -⟩ := h3 ⟨x, hx'⟩
        refine ⟨v, ?_⟩
        show ((nd v).1 : X) = x
        rw [(h2 v hv).1, hrt]
      · rintro ⟨v, rfl⟩
        exact (nd v).1.2
    · intro v u h
      obtain ⟨hlt, hq, -⟩ := h1 v u h
      refine ⟨hlt, ?_, ?_⟩
      · show ((nd v).1 : X) = (nd u).1
        rw [hq]
      · show 𝒜.chartIndex (nd v).1 = 𝒜.chartIndex (nd u).1
        rw [hq]
    · intro v
      exact ⟨hsrc _, fun h => if_pos h⟩
    · intro v w hvw hp
      constructor
      · intro hv hpt
        have hw : par w = none := by rw [← show par v = par w from hp]; exact hv
        apply hvw
        obtain ⟨c, -, hc⟩ := h3 (rt v)
        have hr : rt w = rt v := by
          rw [← (h2 w hw).1, ← (h2 v hv).1]
          exact Subtype.ext hpt.symm
        exact (hc v ⟨hv, rfl⟩).trans (hc w ⟨hw, hr⟩).symm
      · intro hv
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 hv
        have hw : par w = some u := by rw [← show par v = par w from hp]; exact hu
        rw [hatt v u hu, hatt w u hw]
        intro he
        obtain ⟨c, -, hc⟩ := h4 u (att v) (h1 v u hu).2.2.1
        exact hvw ((hc v ⟨hu, rfl⟩).trans (hc w ⟨hw, he.symm⟩).symm)
    · intro v
      obtain ⟨a, -, h⟩ := hAR v
      exact h.2.1.limit_isSmoothAntiSelfDual
    · intro v
      obtain ⟨a, -, h⟩ := hAR v
      exact h.2.1.isBlowUpSequenceAt
    · intro v u h
      obtain ⟨-, hq, -, hA⟩ := h1 v u h
      obtain ⟨au, -, hu⟩ := hAR u
      have hsm : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (potentialSeq z (𝒜.chartIndex (nd u).1) n)
          (ball (𝒜.chart (𝒜.chartIndex (nd u).1) (nd u).1) (R (nd u).1)) :=
        (hLF (nd u).1).eventually_controlled.mono fun n hn => hn.contDiffOn
      have hsh := ((Fact.out : CoordinatePotentialComparison).2 r s V P 0 hS.isAdmissible ι l _ (frameSeq 𝒟 z (𝒜.chartIndex (nd u).1))
        ((𝒟.metric z'.time).frame (𝒜.chartIndex (nd u).1)) (potentialSeq z (𝒜.chartIndex (nd u).1)) (nd u).2.center (nd u).2.scale (nd u).2.rotation _
        (hLF (nd u).1).smoothOn_limitFrame (mem_ball_self (hR0 _)) (hLF (nd u).1).tendstoSmoothLocally_frames hsm hu.2.1.isBlowUpSequenceAt).1
      refine ⟨hA.2.1.tendsto_scale_div_atomScale, ?_⟩
      obtain ⟨y, hy, hy'⟩ := exists_tendsto_eq_affineRescale (nd v).2.center (nd u).2.center (nd u).2.scale _ _ (att v) hsh.tendsto_linearPart hsh.isInvertible_limitLinearPart
        (Eventually.of_forall hu.2.1.isBlowUpSequenceAt.scale_pos) hA.2.1.tendsto_dist_center_div_atomScale
      refine ⟨y, ?_, ?_⟩
      · rw [hatt v u h]
        exact hy
      · show ∀ᶠ n in (l : Filter ι), (nd v).2.center n = rescalingMap ((𝒟.metric (z n).time).frame (𝒜.chartIndex (nd v).1))
          ((nd u).2.center n) ((nd u).2.scale n) (nd u).2.rotation (y n)
        rw [hq]
        exact hy'
    · intro v
      obtain ⟨a, -, h⟩ := hAR v
      show TendstoRescaledPotentialAwayFrom _ _ _ _ _ _ _ (T.childAttachPoints v) _
      rw [hkids]
      exact h.2.1.tendstoRescaledPotential
    · intro v
      obtain ⟨a, ha, h⟩ := hAR v
      have hN := h.2.1.neckPointwiseDecay
      rw [ha] at hN
      have hρ := h.1.eventually_scale_mem_Ioc
      rw [ha] at hρ
      have hp : ∀ᶠ n in (l : Filter ι), 0 < (nd v).2.scale n ∧
          0 < parentScale par (fun v => (nd v).2.scale) v n ∧ parentScale par (fun v => (nd v).2.scale) v n ≤ 1 :=
        hρ.mono fun n hn => ⟨h.2.1.isBlowUpSequenceAt.scale_pos n, hn⟩
      exact neckCondition_of_le _ _ _ _ _ _ (R (nd v).1) (hR0 _) h.2.1.isBlowUpSequenceAt.tendsto_center hp hN
        ((hLF (nd v).1).eventually_controlled.mono fun n hn x hx => norm_fieldStrength_le_sqrt hn x hx)
  · intro v
    obtain ⟨a, ha, h⟩ := hAR v
    refine ⟨Cc (nd v).1, Kc (nd v).1, R (nd v).1, jj (nd v).1, hRU _, hLF _,
      hz.mono fun n hn => (hjf _ _ _ hn).2, ?_, ?_⟩
    · have := h.2.1.neckPointwiseDecay
      rw [ha] at this
      exact this
    · show RescaledWeightedBoundedAwayFrom _ _ _ _ _ _ (T.childAttachPoints v)
      rw [hkids]
      exact h.2.1.rescaledWeightedBounded
  · refine ⟨fun v => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨a, -, h⟩ := hAR v
      exact h.2.2.1
    · obtain ⟨a, -, h⟩ := hAR v
      exact h.2.2.2.1 hv
    · obtain ⟨a, -, h⟩ := hAR v
      obtain ⟨h0, h1'⟩ := h.2.2.2.2 hv
      obtain ⟨c, ⟨hc, hcy⟩, -⟩ := h4 v 0 h0
      obtain ⟨c', ⟨hc', hcy'⟩, -⟩ := h4 v _ h1'
      exact ⟨c, c', hc, hc', (hatt c v hc).trans hcy, (hatt c' v hc').trans hcy'⟩
  · intro v
    obtain ⟨a, -, h⟩ := hAR v
    rcases eight_pi_sq_le_energy_or_eq_zero P hS.isAdmissible _ h.2.1.limit_isSmoothAntiSelfDual h.2.1.exists_energy_eq_nat_mul with h' | ⟨h0, hen⟩
    · exact Or.inl h'
    · obtain ⟨w, hw, w', hw', hne⟩ := h.2.1.exists_ne_mem_of_energy_eq_zero h0
      obtain ⟨c, ⟨hc, hcy⟩, -⟩ := h4 v w hw
      obtain ⟨c', ⟨hc', hcy'⟩, -⟩ := h4 v w' hw'
      refine Or.inr ⟨hen, c, c', ?_, hc, hc'⟩
      rintro rfl
      exact hne (hcy.symm.trans hcy')

instance instFactForestLimit
    [Fact ExistsFiniteForestResolution] [Fact ExistsNormalFormResolvingNode] [Fact RootLimitAtomConvergence] [Fact CoordinatePotentialComparison] [Fact NeckEstimates] [Fact EnergyDensityProperties] :
    Fact BubbleTreeExtractionExists := ⟨exists_bubbleTree⟩

end MonopoleEquations
