import MonopoleEquations.ConnectionsAndCurvature.ChartTrivializationTransitions
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace ChartTransitionTrivialization

local instance instStarModuleRealQuaternion : StarModule ℝ ℍ := ⟨fun c a => by ext <;> simp⟩

theorem existsStarChartTrivialization [Fact UnitaryCocycleIsCoboundary] [Fact SpinCoverLiftProperties] [Fact VolumeScalarCurvatureDependOnMetric] [Fact LeftRightMulIsDoubleCover] [Fact LocalIsometryNaturality] :
    ExistsStarChartTrivialization := by
  classical
  intro X _ _ _ _ _ r s V _ _ P 𝒜 𝒜' B M G' b z hP hB hz hip hpos hdet
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have hI : ∀ a, (M.frame a).IsLocalIsometry (𝒜.mapOverlap 𝒜' id Set.univ a b) (G'.frame b) (𝒜'.chartTarget b) (𝒜.mapInCoords 𝒜' id a b)
      (fun x => (G'.frame b).coframe (𝒜.mapInCoords 𝒜' id a b x) ∘L fderiv ℝ (𝒜.mapInCoords 𝒜' id a b) x ∘L M.frame a x) :=
    fun a => ((Fact.out (p := VolumeScalarCurvatureDependOnMetric)) M.frameGeometry G' hip.symm).1 a b
  have hJ : ∀ a, (G'.frame b).IsLocalIsometry (𝒜'.mapOverlap 𝒜 id Set.univ b a) (M.frame a) (𝒜.chartTarget a) (𝒜'.mapInCoords 𝒜 id b a)
      (fun y => (M.frame a).coframe (𝒜'.mapInCoords 𝒜 id b a y) ∘L fderiv ℝ (𝒜'.mapInCoords 𝒜 id b a) y ∘L G'.frame b y) :=
    fun a => ((Fact.out (p := VolumeScalarCurvatureDependOnMetric)) G' M.frameGeometry hip).1 b a
  set W : Fin 𝒜.numCharts → Set RealFourSpace := fun a => 𝒜.mapOverlap 𝒜' id Set.univ a b with hW
  set Vs : Fin 𝒜.numCharts → Set RealFourSpace := fun a => 𝒜'.mapOverlap 𝒜 id Set.univ b a with hVs
  set ψ2 : Fin 𝒜.numCharts → RealFourSpace → RealFourSpace := fun a => 𝒜.mapInCoords 𝒜' id a b with hψ2
  set χ : Fin 𝒜.numCharts → RealFourSpace → RealFourSpace := fun a => 𝒜'.mapInCoords 𝒜 id b a with hχ
  set O : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace) :=
    fun a x => (G'.frame b).coframe (ψ2 a x) ∘L fderiv ℝ (ψ2 a) x ∘L M.frame a x with hO
  have hWo : ∀ a, IsOpen (W a) := fun a => isOpen_mapOverlap 𝒜 𝒜' a b
  have hVo : ∀ a, IsOpen (Vs a) := fun a => isOpen_mapOverlap 𝒜' 𝒜 b a
  have hUo : IsOpen (𝒜'.chartTarget b) := (𝒜'.chart b).open_target
  have hVU : ∀ a, Vs a ⊆ 𝒜'.chartTarget b := fun a y hy => hy.1
  have hback : ∀ a, ∀ x ∈ W a, ψ2 a x ∈ Vs a ∧ χ a (ψ2 a x) = x := fun a x hx => mapInCoords_mem_mapOverlap_and_left_inv 𝒜 𝒜' hx
  have hfwd : ∀ a, ∀ y ∈ Vs a, χ a y ∈ W a ∧ ψ2 a (χ a y) = y := fun a y hy => mapInCoords_mem_mapOverlap_and_left_inv 𝒜' 𝒜 hy
  have hdiff : ∀ {f : RealFourSpace → RealFourSpace} {S : Set RealFourSpace} {x : RealFourSpace}, ContDiffOn ℝ ∞ f S → IsOpen S → x ∈ S →
      DifferentiableAt ℝ f x := fun hf hS hx =>
    (hf.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)
  have hCT : UnitaryCocycleIsCoboundary := no_implicit_lambda% Fact.out
  obtain ⟨h0, h0sm, h0u, h0c⟩ := @hCT (SpinGaugeMonoid r s) _ _ _ _ _ (Fin 𝒜.numCharts) _
    (𝒜'.chartTarget b) z Vs (fun a a' y => B.liftedTransition a a' (χ a y)) hUo hz hVo hVU
    (fun y hy => exists_mem_mapOverlap_of_mem_chartTarget 𝒜 𝒜' b hy)
    (fun a a' => (B.contDiffOn_liftedTransition a a').comp ((hJ a).contDiffOn.mono Set.inter_subset_left)
      fun y hy => (mapInCoords_mem_overlap_and_transition_comp 𝒜 𝒜' hy).1)
    (fun a a' y hy => B.liftedTransition_mem_unitary a a' _ (mapInCoords_mem_overlap_and_transition_comp 𝒜 𝒜' hy).1)
    (fun a a' a'' y hy => by
      obtain ⟨w, hw, e⟩ := hB a a' a'' (χ a y)
        ⟨(mapInCoords_mem_overlap_and_transition_comp 𝒜 𝒜' hy.1).1, (mapInCoords_mem_overlap_and_transition_comp 𝒜 𝒜' ⟨hy.1.1, hy.2⟩).1⟩
      rw [Set.mem_singleton_iff.1 hw, one_mul, (mapInCoords_mem_overlap_and_transition_comp 𝒜 𝒜' hy.1).2] at e
      exact e)
  have hinv : ∀ y ∈ 𝒜'.chartTarget b, (G'.frame b y).IsInvertible := fun y hy => (G'.frame_isSmoothOn b).isInvertible y hy
  have hchain : ∀ a a', ∀ x ∈ 𝒜.overlap a a' ∩ W a,
      fderiv ℝ (ψ2 a) x = fderiv ℝ (ψ2 a') (𝒜.transition a a' x) ∘L fderiv ℝ (𝒜.transition a a') x := by
    intro a a' x hx
    have hm : 𝒜.transition a a' x ∈ W a' ∧ ψ2 a' (𝒜.transition a a' x) = ψ2 a x := transition_mem_mapOverlap_and_mapInCoords_comp 𝒜 𝒜' hx
    have hev : ψ2 a =ᶠ[𝓝 x] ψ2 a' ∘ 𝒜.transition a a' := mapInCoords_eventuallyEq_comp_transition 𝒜 𝒜' b hx.1
    rw [hev.fderiv_eq, fderiv_comp]
    · exact hdiff (hI a').contDiffOn (hWo a') hm.1
    · exact hdiff (M.isTransition a a').isLocalIsometry.contDiffOn (isOpen_overlap 𝒜 a a') hx.1
  have hK1 : ∀ a a', ∀ x ∈ 𝒜.overlap a a' ∩ W a,
      O a x = O a' (𝒜.transition a a' x) ∘L SpinGaugeMonoid.frameChange (B.liftedTransition a a') x := by
    intro a a' x hx
    have hm : 𝒜.transition a a' x ∈ W a' ∧ ψ2 a' (𝒜.transition a a' x) = ψ2 a x := transition_mem_mapOverlap_and_mapInCoords_comp 𝒜 𝒜' hx
    have hy : ψ2 a x ∈ 𝒜'.chartTarget b := (hI a).mapsTo hx.2
    refine eq_of_comp_eq_comp_of_isInvertible (hinv _ hy) ?_
    have e1 : fderiv ℝ (ψ2 a) x ∘L M.frame a x = G'.frame b (ψ2 a x) ∘L O a x := (hI a).fderiv_comp_frame_eq x hx.2
    have e2 : fderiv ℝ (ψ2 a') (𝒜.transition a a' x) ∘L M.frame a' (𝒜.transition a a' x) =
        G'.frame b (ψ2 a' (𝒜.transition a a' x)) ∘L O a' (𝒜.transition a a' x) := (hI a').fderiv_comp_frame_eq _ hm.1
    have e3 : fderiv ℝ (𝒜.transition a a') x ∘L M.frame a x = M.frame a' (𝒜.transition a a' x) ∘L SpinGaugeMonoid.frameChange (B.liftedTransition a a') x :=
      (M.isTransition a a').isLocalIsometry.fderiv_comp_frame_eq x hx.1
    rw [hm.2] at e2
    rw [← e1, ← ContinuousLinearMap.comp_assoc, ← e2, ContinuousLinearMap.comp_assoc, ← e3,
      ← ContinuousLinearMap.comp_assoc, ← hchain a a' x hx]
  have hA := Fact.out (p := LeftRightMulIsDoubleCover)
  let R : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace) := fun a y => O a (χ a y) ∘L leftRightMulCLM (h0 a y).1 (h0 a y).2.1
  have hRw : ∀ a a', ∀ y ∈ Vs a ∩ Vs a', R a y = R a' y := by
    intro a a' y hy
    have hpm : χ a y ∈ 𝒜.overlap a a' ∧ 𝒜.transition a a' (χ a y) = χ a' y := mapInCoords_mem_overlap_and_transition_comp 𝒜 𝒜' hy
    have hk : B.liftedTransition a a' (χ a y) * h0 a' y = h0 a y := h0c a a' y hy
    have hku := B.liftedTransition_mem_unitary a a' _ hpm.1
    have e := hK1 a a' (χ a y) ⟨hpm.1, (hfwd a y hy.1).1⟩
    rw [hpm.2] at e
    have c := (leftRightMulCLM_star_mul_and_mul_star_eq_one hku).1
    simp only [R]
    rw [e, ← hk]
    simp only [SpinGaugeMonoid.frameChange, Prod.fst_mul, Prod.snd_mul, hA.1]
    simp only [← ContinuousLinearMap.mul_def]
    rw [mul_assoc, ← mul_assoc (leftRightMulCLM _ _), c, one_mul]
  let Q : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace) := fun y => if h : ∃ a, y ∈ Vs a then R h.choose y else 0
  have hQ : ∀ a, ∀ y ∈ Vs a, Q y = R a y := by
    intro a y hy
    have h : ∃ a, y ∈ Vs a := ⟨a, hy⟩
    simp only [Q, dif_pos h]
    exact hRw _ _ y ⟨h.choose_spec, hy⟩
  have hRs : ∀ a, ContDiffOn ℝ ∞ (R a) (Vs a) := by
    intro a
    have hO : ContDiffOn ℝ ∞ (O a) (W a) := (Fact.out (p := LocalIsometryNaturality)).contDiffOn_frameChange (hI a)
    have hχs : ContDiffOn ℝ ∞ (χ a) (Vs a) := (hJ a).contDiffOn
    have h1 : ContDiffOn ℝ ∞ (fun y => O a (χ a y)) (Vs a) :=
      hO.comp hχs (fun y hy => (hfwd a y hy).1)
    have h2 : ContDiffOn ℝ ∞ (fun y => ((h0 a y).1, (h0 a y).2.1)) (Vs a) :=
      (contDiff_fst.comp_contDiffOn (h0sm a)).prodMk
        (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn (h0sm a)))
    have h3' := contDiff_leftRightMulCLM.comp_contDiffOn h2
    have h3 : ContDiffOn ℝ ∞ (fun y => leftRightMulCLM (h0 a y).1 (h0 a y).2.1) (Vs a) := h3'
    exact h1.clm_comp h3
  have hQs : ContDiffOn ℝ ∞ Q (𝒜'.chartTarget b) := by
    refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
    obtain ⟨a, ha⟩ := exists_mem_mapOverlap_of_mem_chartTarget 𝒜 𝒜' b hy
    exact ⟨Vs a, hVo a, ha, ((hRs a).mono Set.inter_subset_right).congr fun y' hy' => hQ a y' hy'.2⟩
  have hQo : ∀ y ∈ 𝒜'.chartTarget b, (∀ v, ‖Q y v‖ = ‖v‖) ∧ 0 < (Q y).det := by
    intro y hy
    obtain ⟨a, ha⟩ := exists_mem_mapOverlap_of_mem_chartTarget 𝒜 𝒜' b hy
    have hn := norm_fst_snd_eq_one_of_mem_unitary (h0u a y ha)
    obtain ⟨hAo, hAd, -⟩ := hA.2.2.1 _ _ hn.1 hn.2
    have hx := hfwd a y ha
    rw [hQ a y ha]
    refine ⟨fun v => ?_, ?_⟩
    · simp only [R, ContinuousLinearMap.comp_apply]
      rw [(hI a).norm_frameChange_apply _ hx.1, hAo]
    · simp only [R]
      rw [det_comp, hAd, mul_one]
      have e1 : fderiv ℝ (ψ2 a) (χ a y) ∘L M.frame a (χ a y) =
          G'.frame b (ψ2 a (χ a y)) ∘L O a (χ a y) := (hI a).fderiv_comp_frame_eq _ hx.1
      have h1 : 0 < (fderiv ℝ (ψ2 a) (χ a y) ∘L M.frame a (χ a y)).det := hpos a b _ hx.1
      rw [e1, det_comp, hx.2] at h1
      exact (mul_pos_iff_of_pos_left (hdet y hy)).1 h1
  obtain ⟨p, q, hps, hqs, hpq⟩ := (Fact.out (p := SpinCoverLiftProperties)).exists_lift_of_starConvex hUo hz hQs hQo
  let H : Fin 𝒜.numCharts → RealFourSpace → SpinGaugeMonoid r s := fun a y => h0 a y * ((star (p y), star (q y), 1) : SpinGaugeMonoid r s)
  have hHu : ∀ a, ∀ y ∈ Vs a, H a y ∈ unitary (SpinGaugeMonoid r s) := fun a y hy =>
    Submonoid.mul_mem _ (h0u a y hy) (mk_star_star_one_mem_unitary (hpq y (hVU a hy)).1 (hpq y (hVU a hy)).2.1)
  have hHs : ∀ a, ContDiffOn ℝ ∞ (H a) (Vs a) := by
    intro a
    have hc : ContDiffOn ℝ ∞ (fun y => ((star (p y), star (q y), 1) : SpinGaugeMonoid r s)) (Vs a) :=
      (contDiffOn_star_comp (hps.mono (hVU a))).prodMk
        ((contDiffOn_star_comp (hqs.mono (hVU a))).prodMk contDiffOn_const)
    exact (h0sm a).mul hc
  have hTO : ∀ a, ∀ x ∈ W a, SpinGaugeMonoid.frameChange (fun x => H a (ψ2 a x)) x = O a x := by
    intro a x hx
    obtain ⟨hy, hxy⟩ := hback a x hx
    have hu := h0u a (ψ2 a x) hy
    have hQy : leftRightMulCLM (p (ψ2 a x)) (q (ψ2 a x)) =
        O a x ∘L leftRightMulCLM (h0 a (ψ2 a x)).1 (h0 a (ψ2 a x)).2.1 := by
      rw [(hpq _ (hVU a hy)).2.2, hQ a _ hy]; simp only [R, hxy]
    have c := (leftRightMulCLM_star_mul_and_mul_star_eq_one hu).2
    simp only [SpinGaugeMonoid.frameChange, H, Prod.fst_mul, Prod.snd_mul, star_mul, star_star, hA.1, hQy]
    simp only [← ContinuousLinearMap.mul_def]
    rw [mul_assoc, c, mul_one]
  refine ⟨fun a x => H a (ψ2 a x), fun a => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ⟨(hI a).source_smoothOn, (hI a).target_smoothOn, (hI a).contDiffOn, (hI a).mapsTo,
      fun x hx v => by rw [hTO a x hx]; exact (hI a).norm_frameChange_apply x hx v,
      fun x hx => by rw [hTO a x hx]; exact (hI a).fderiv_comp_frame_eq x hx⟩
  · exact (hHs a).comp (hI a).contDiffOn (fun x hx => (hback a x hx).1)
  · exact fun x hx => hHu a _ (hback a x hx).1
  · intro a a' x hx
    have hm : 𝒜.transition a a' x ∈ W a' ∧ ψ2 a' (𝒜.transition a a' x) = ψ2 a x := transition_mem_mapOverlap_and_mapInCoords_comp 𝒜 𝒜' hx
    obtain ⟨hy, hxy⟩ := hback a x hx.2
    have hy' : ψ2 a x ∈ Vs a' := by have := (hback a' _ hm.1).1; rwa [hm.2] at this
    have hk : B.liftedTransition a a' (χ a (ψ2 a x)) * h0 a' (ψ2 a x) = h0 a (ψ2 a x) := h0c a a' _ ⟨hy, hy'⟩
    rw [hxy] at hk
    show B.liftedTransition a a' x * H a' (ψ2 a' (𝒜.transition a a' x)) = H a (ψ2 a x)
    rw [hm.2]
    simp only [H, ← mul_assoc, hk]

end ChartTransitionTrivialization

end MonopoleEquations
