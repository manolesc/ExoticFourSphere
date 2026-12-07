import MonopoleEquations.NeckSplicingLimits.BubbleTreeConvergenceData
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledFrameLimits
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem tendstoSmoothLocally_const [Fact TendstoSmoothLocallyClosureProperties] {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (l : Ultrafilter ι) {U : Set RealFourSpace} (hU : IsOpen U) {f : RealFourSpace → W}
    (hf : ContDiffOn ℝ ∞ f U) : TendstoSmoothLocally (l : Filter ι) U (fun _ => f) f :=
  ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace W W W l U).2.1 f hU hf

theorem exists_ball_uniformlyBoundedFrames [Fact ConnectionContinuousDependence] [Fact TendstoSmoothLocallyClosureProperties] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {ι : Type}
    (l : Ultrafilter ι) {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame} (he' : e'.IsSmoothOn U)
    (hc : TendstoSmoothLocally (l : Filter ι) U e e') :
    ∀ x ∈ U, ∃ ρ > 0, ball x ρ ⊆ U ∧ UniformlyBoundedFrames (l : Filter ι) (fun _ => ball x ρ) e :=
  ((Fact.out : ConnectionContinuousDependence) r s V P (fun _ => 0) hP ι l U e e' (fun _ => (0 : GaugePotential r s)) 0 he' hc
    (tendstoSmoothLocally_const l he'.isOpen contDiffOn_const)).2.2.2.2.2

theorem contDiffOn_coordinatePotential [Fact ConnectionContinuousDependence] [Fact TendstoSmoothLocallyClosureProperties] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) {U : Set RealFourSpace}
    {e : Frame} {A : GaugePotential r s} (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (coordinatePotential e A) U :=
  ((Fact.out : ConnectionContinuousDependence) r s V P (fun _ => 0) hP Unit (pure ()) U (fun _ => e) e (fun _ => A) A he
    (tendstoSmoothLocally_const _ he.isOpen he.contDiffOn) (tendstoSmoothLocally_const _ he.isOpen hA)).2.2.2.2.1.contDiffOn

theorem eventually_mapsTo_affineRescale {ι : Type} {l : Filter ι} {z : ι → RealFourSpace} {lam : ι → ℝ} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {z₀ : RealFourSpace}
    {L₀ : RealFourSpace →L[ℝ] RealFourSpace} {U : Set RealFourSpace} (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hz : Tendsto z l (𝓝 z₀))
    (hlam : Tendsto lam l (𝓝 0)) (hL : Tendsto L l (𝓝 L₀)) {K : Set RealFourSpace} (hK : IsCompact K) :
    ∀ᶠ n in l, MapsTo (affineRescale (z n) (lam n) (L n)) K U := by
  have hF : Continuous fun q : (RealFourSpace × ℝ × (RealFourSpace →L[ℝ] RealFourSpace)) × RealFourSpace => q.1.1 + q.1.2.1 • q.1.2.2 q.2 := by
    fun_prop
  have key : ∀ᶠ p in 𝓝 ((z₀, (0 : ℝ), L₀) : RealFourSpace × ℝ × (RealFourSpace →L[ℝ] RealFourSpace)), ∀ y ∈ K,
      p.1 + p.2.1 • p.2.2 y ∈ U := by
    apply hK.eventually_forall_of_forall_eventually
    intro y _
    have h0 : (fun q : (RealFourSpace × ℝ × (RealFourSpace →L[ℝ] RealFourSpace)) × RealFourSpace => q.1.1 + q.1.2.1 • q.1.2.2 q.2)
        ((z₀, 0, L₀), y) ∈ U := by simpa using hz₀
    exact hF.continuousAt.preimage_mem_nhds (hU.mem_nhds h0)
  have ht : Tendsto (fun n => (z n, lam n, L n)) l (𝓝 (z₀, (0 : ℝ), L₀)) :=
    hz.prodMk_nhds (hlam.prodMk_nhds hL)
  filter_upwards [ht.eventually key] with n hn y hy
  exact hn y hy

theorem isSmoothOn_mono {e : Frame} {U U' : Set RealFourSpace} (he : e.IsSmoothOn U) (hO : IsOpen U')
    (h : U' ⊆ U) : e.IsSmoothOn U' :=
  ⟨hO, he.contDiffOn.mono h, fun x hx => he.isInvertible x (h hx)⟩

end RescaledFrameLimits
open RescaledFrameLimits

set_option maxHeartbeats 1600000 in
theorem bubbleTreeNeckConvergence_holds [Fact BubbleTreeCombinatorics] [Fact CoordinatePotentialComparison] [Fact NeckEstimates] [Fact ConnectionContinuousDependence] [Fact TendstoSmoothLocallyClosureProperties]
    [Fact TendstoSmoothLocallyProperties] [Fact AffinePullbackPropertiesHold] : BubbleTreeNeckConvergence := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hset p ι l k z T S g m zv lam gv H v
  have hP : P.IsQuaternionicUnitary := hset.isAdmissible
  obtain ⟨hAT, hfr, hv3, -, -⟩ :=
    (Fact.out : BubbleTreeCombinatorics) r s V X P 𝒜 B hB 𝒟 hset p ι l k z T S g m zv lam gv H
  have hAsm : ∀ᶠ n in (l : Filter ι), ∀ a, ContDiffOn ℝ ∞ ((z n).configuration.potential a) (𝒜.chartTarget a) :=
    H.eventually_time_mem_and_isSmoothConfiguration.mono fun n h a => h.2.isConnection.smooth a
  have hbase : T.chartBasePoint v ∈ 𝒜.chartTarget (T.chartIndex v) := (hv3 v).2.1
  have hUo : IsOpen (𝒜.chartTarget (T.chartIndex v)) := ((𝒟.metric T.configuration.time).frame_isSmoothOn (T.chartIndex v)).isOpen
  have hsm : ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (coordinatePotentialSeq 𝒟 z (T.chartIndex v) n) (𝒜.chartTarget (T.chartIndex v)) :=
    hAsm.mono fun n h => contDiffOn_coordinatePotential P hP ((𝒟.metric (z n).time).frame_isSmoothOn _) (h _)
  have hscl := H.isBlowUpSequenceAt v
  have hVF := (Fact.out : CoordinatePotentialComparison).2 r s V P (fun _ => 0) hP ι l (𝒜.chartTarget (T.chartIndex v)) (frameSeq 𝒟 z (T.chartIndex v))
    ((𝒟.metric T.configuration.time).frame (T.chartIndex v)) (potentialSeq z (T.chartIndex v)) (zv v) (lam v) (T.spinFrame v) (T.chartBasePoint v)
    ((𝒟.metric T.configuration.time).frame_isSmoothOn _) hbase (hfr _) (hAsm.mono fun n h => h _) hscl
  have p1 := (hVF.2.2.2.2 (gv v) (T.childAttachPoints v) (T.bubble v).potential).1 (H.tendstoRescaledPotentialAwayFrom v)
  obtain ⟨τ, hτ, hτU, hUB⟩ := exists_ball_uniformlyBoundedFrames P hP l ((𝒟.metric T.configuration.time).frame_isSmoothOn (T.chartIndex v)) (hfr (T.chartIndex v)) _ hbase
  obtain ⟨K0, hK0⟩ := hUB 0
  obtain ⟨Cv, -, hCv⟩ := (Fact.out : CoordinatePotentialComparison).1 r s K0
  have hpl : ∀ᶠ n in (l : Filter ι), 0 < parentScale T.parent lam v n ∧ parentScale T.parent lam v n ≤ 1 := by
    unfold parentScale
    cases h : T.parent v with
    | none => exact Eventually.of_forall fun n => by simp
    | some u =>
      filter_upwards [(H.isBlowUpSequenceAt u).tendsto_scale_zero (Iic_mem_nhds one_pos)] with n hn
      exact ⟨(H.isBlowUpSequenceAt u).scale_pos n, hn⟩
  have hC1 : (1 : ℝ) ≤ max Cv 1 := le_max_right _ _
  have p2 := ((Fact.out : NeckEstimates) ι l _ (zv v) (lam v) (parentScale T.parent lam v)
    (hpl.mono fun n h => ⟨hscl.scale_pos n, h.1⟩) (H.neckPointwiseDecay_fieldStrength v)).2.2
    (fun n x => ‖fieldStrength Frame.flat (coordinatePotentialSeq 𝒟 z (T.chartIndex v) n) x‖) (zv v) (lam v) (parentScale T.parent lam v) id
    (T.chartBasePoint v) τ 1 (max Cv 1) hτ one_pos (by positivity)
    (fun x _ y _ => ⟨by simp, le_mul_of_one_le_left (norm_nonneg _) hC1⟩) hscl.tendsto_center (by
      filter_upwards [hK0, hpl, hAsm] with n hn hρ hA
      refine ⟨hscl.scale_pos n, hρ.1, le_mul_of_one_le_left (hscl.scale_pos n).le hC1,
        le_mul_of_one_le_left hρ.1.le hC1, hρ.2.trans hC1, by simp only [id, sub_self, norm_zero]; exact mul_nonneg (zero_le_one.trans hC1) (hscl.scale_pos n).le, fun x hx => ?_⟩
      have := ((hCv _ _ _ hn.1 hn.2 ((hA _).mono hτU)).2 x hx).1
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  refine ⟨p1, p2, fun u hu => ?_, fun hu => ?_, fun a => ?_⟩
  · obtain ⟨hb, -, hrat, y, hy, hzv⟩ := hAT.compatible_of_parent v u hu
    exact { isOpen_and_isOpen_and_mem := ⟨hUo, isOpen_univ, mem_univ _⟩
            eventually_contDiffOn := hsm
            eventually_scale_pos := by
              filter_upwards [(hAT.shrinkingAffineChart u).tendsto_scale_zero (Iic_mem_nhds one_pos)] with n hn
              exact ⟨(hAT.shrinkingAffineChart v).scale_pos n, (hAT.shrinkingAffineChart u).scale_pos n, hn⟩
            tendsto_scale_ratio_zero := hrat
            tendsto_linear_isInvertible := ⟨(hAT.shrinkingAffineChart v).tendsto_linearPart, (hAT.shrinkingAffineChart v).isInvertible_limitLinearPart, (hAT.shrinkingAffineChart u).tendsto_linearPart, (hAT.shrinkingAffineChart u).isInvertible_limitLinearPart⟩
            exists_tendsto_center := ⟨y, hy, hzv⟩
            eventually_mapsTo_of_isCompact := fun K _ hK => eventually_mapsTo_affineRescale hUo (hb ▸ hbase) (hAT.shrinkingAffineChart u).tendsto_center (hAT.shrinkingAffineChart u).tendsto_scale_zero
              (hAT.shrinkingAffineChart u).tendsto_linearPart hK }
  · have hatt : T.attachingPoint v = T.chartBasePoint v := (H.basePoint_mem_source v).2 hu
    exact { isOpen_and_isOpen_and_mem := ⟨hUo, hUo, by rw [hatt]; exact hbase⟩
            eventually_contDiffOn := hsm
            eventually_scale_pos := Eventually.of_forall fun n => ⟨(hAT.shrinkingAffineChart v).scale_pos n, one_pos, le_rfl⟩
            tendsto_scale_ratio_zero := by simpa using (hAT.shrinkingAffineChart v).tendsto_scale_zero
            tendsto_linear_isInvertible := ⟨(hAT.shrinkingAffineChart v).tendsto_linearPart, (hAT.shrinkingAffineChart v).isInvertible_limitLinearPart, tendsto_const_nhds,
              ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩
            exists_tendsto_center := ⟨zv v, by rw [hatt]; exact (hAT.shrinkingAffineChart v).tendsto_center,
              Eventually.of_forall fun n => by simp [affineRescale]⟩
            eventually_mapsTo_of_isCompact := fun K hK _ => Eventually.of_forall fun _ y hy => by simpa [affineRescale] using hK hy }
  · have hA' : ContDiffOn ℝ ∞ (T.configuration.configuration.potential a) (𝒜.chartTarget a) := H.tendstoModGaugeOffFinite.limit_isConfiguration.isConnection.smooth a
    refine ⟨contDiffOn_coordinatePotential P hP ((𝒟.metric T.configuration.time).frame_isSmoothOn a) hA', {w | w ∈ 𝒜.chartTarget a ∧ (𝒜.chart a).symm w ∈ S}, ?_,
      fun w => Iff.rfl, ?_⟩
    · refine (S.finite_toSet.image (𝒜.chart a)).subset ?_
      rintro w ⟨hw, hS⟩
      exact ⟨_, hS, (𝒜.chart a).right_inv hw⟩
    · have hUO : 𝒜.chartTarget a \ {w | w ∈ 𝒜.chartTarget a ∧ (𝒜.chart a).symm w ∈ S} = 𝒜.chartTargetOver (↑S)ᶜ a := by
        ext w
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨h1, h⟩⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.2⟩
      rw [hUO]
      refine ⟨H.tendstoModGaugeOffFinite.eventuallyUnitary a, ?_⟩
      have hgA := H.tendstoModGaugeOffFinite.tendsto_potential a
      have hO := hgA.isOpen
      have hsub : 𝒜.chartTargetOver (↑S)ᶜ a ⊆ 𝒜.chartTarget a := inter_subset_left
      have he' := isSmoothOn_mono ((𝒟.metric T.configuration.time).frame_isSmoothOn a) hO hsub
      have hfr' := ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (𝒜.chartTarget a) (frameSeq 𝒟 z a)
        ((𝒟.metric T.configuration.time).frame a)).1 l (hfr a) |>.2.2.2.2 _ hsub hO
      have hcont := (Fact.out : ConnectionContinuousDependence) r s V P (fun _ => 0) hP ι l _ (frameSeq 𝒟 z a) _ _ _ he' hfr' hgA
      refine ((Fact.out : TendstoSmoothLocallyClosureProperties) ι RealFourSpace (CotangentTensor (InfinitesimalGaugeAlgebra r s)) ℝ ℝ l _).1 _ _ _ _ hcont.2.2.2.2.1
        (fun _ _ => rfl) ?_
      intro x hx
      obtain ⟨ρ, hρ, hρU, hub⟩ := hcont.2.2.2.2.2 x hx
      obtain ⟨K1, hK1⟩ := hub 0
      obtain ⟨Cw, -, hW1⟩ := (Fact.out : CoordinatePotentialComparison).1 r s K1
      refine ⟨ρ, hρ, ?_⟩
      filter_upwards [hK1, hAsm] with n hn hA y hy
      rw [((Fact.out : AffinePullbackPropertiesHold) r s (coordinatePotentialSeq 𝒟 z a n) 0 1 (ContinuousLinearMap.id ℝ RealFourSpace)).2.2.2.2.2.1]
      exact (((hW1 _ _ _ hn.1 hn.2 ((hA a).mono (hρU.trans hsub))).2 y hy).2.2.2.2 (g n a)).symm

instance instFactBubbleTreeNeckConvergence
    [Fact BubbleTreeCombinatorics] [Fact CoordinatePotentialComparison] [Fact NeckEstimates] [Fact ConnectionContinuousDependence] [Fact TendstoSmoothLocallyClosureProperties] [Fact TendstoSmoothLocallyProperties]
    [Fact AffinePullbackPropertiesHold] : Fact BubbleTreeNeckConvergence := ⟨bubbleTreeNeckConvergence_holds⟩

end MonopoleEquations
