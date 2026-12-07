import MonopoleEquations.ThinTubeGluing.CurrentBoundsOfResiduals
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace CurrentPairingInequality
open PlanarFieldEquations DeckPeriodicTubeSolutions

theorem equationRhs_add_groupAction {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) (e : Frame) (f lam : RealFourSpace → ℝ) {N' : RealFourSpace → MatterSpace → EquationSpace}
    {U : Set RealFourSpace} (hNeq : ∀ x ∈ U, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ w, N' x (bifundamentalDoubletFirstRep.groupAction g w) = equationSymmetryAction (1, 1, g) (N' x w))
    {x : RealFourSpace} (hx : x ∈ U) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    (equationRhs n e f (fun _ => 1) lam + N') x (bifundamentalDoubletFirstRep.groupAction g v) =
      equationSymmetryAction (1, 1, g) ((equationRhs n e f (fun _ => 1) lam + N') x v) := by
  simp only [Pi.add_apply, map_add, equationRhs_groupAction hT e f _ lam x hg, hNeq x hx g hg]

theorem differentiableAt_of_contDiffOn_isOpen {c : RealFourSpace → FieldSpace} {B : Set RealFourSpace} (hB : IsOpen B) (hc : ContDiffOn ℝ ∞ c B) {x : RealFourSpace} (hx : x ∈ B) :
    DifferentiableAt ℝ c x :=
  (hc.differentiableOn (by simp) x hx).differentiableAt (hB.mem_nhds hx)

theorem differentiable_add {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F G : V → Y} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) :
    Differentiable ℝ (F + G) := hF.add hG

theorem exists_local_matterCurrent_le_neg_divergence (hOp : DeformationOperatorCalculus) (hA : FrameChangeActionProperties) (hGI : OperatorsGaugeEquivariant) (hSB : SeedAndUnitaryGaugeReduction) (hEx : DeformationExpansion)
    {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra} (hT : OrbitTubularNeighborhood δ₀ n) {m K C θ₀ : ℝ} (hm : 0 < m) (hK : 0 < K) (hC : 0 ≤ C)
    (ht : ∀ v w : MatterSpace, ‖bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings v w‖ ≤ C * ‖v‖ * ‖w‖) (hq : ∀ a : CotangentTensor RankTwoGaugeAlgebra, ‖curvatureQuadraticTerm a‖ ≤ C * ‖a‖ * ‖a‖)
    (hg : ∀ a φ, ‖gammaMulPotential a φ‖ ≤ C * ‖a‖ * ‖φ‖) (hd : ∀ a' a, ‖connectionShiftError a' a‖ ≤ C * ‖a'‖ * ‖a‖)
    (hθ : 0 ≤ θ₀) (hθδ : θ₀ < δ₀) (hs : K * (2 * (7 * C + 1) + 1) * θ₀ ≤ m / 2) (hPR : CurrentPairingBound m K)
    {e : Frame} {U : Set RealFourSpace} {f lam : RealFourSpace → ℝ} {N' : RealFourSpace → MatterSpace → EquationSpace} {c₀ z v : RealFourSpace → FieldSpace}
    (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U)
    (hN' : ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N' p.1 p.2) (U ×ˢ univ))
    (hNeq : ∀ x ∈ U, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ w, N' x (bifundamentalDoubletFirstRep.groupAction g w) = equationSymmetryAction (1, 1, g) (N' x w))
    (hc₀ : ContDiffOn ℝ ∞ c₀ U) (hv : ContDiffOn ℝ ∞ v U)
    (hloc : LocalConfiguration.IsLocallyGaugeEquivalent ⟨U, e, potentialPart c₀, spinorPart c₀⟩ (seedPotential e f) (fun _ => firstRepBasePointAtOne))
    (hpt : ∀ x ∈ U, 1 ≤ lam x ∧ ‖quarterComplexGradient e f x‖ + ‖e.connectionFormJKPart x‖ ≤ θ₀ * lam x ∧ (∀ w, ‖fderiv ℝ (N' x) w‖ ≤ θ₀) ∧
      IsSlice (c₀ x).snd ((z x).snd - (c₀ x).snd) ∧ ‖z x - c₀ x‖ ≤ θ₀ ∧ IsSlice (c₀ x).snd (v x).snd)
    (hz : SolvesOn e (equationRhs n e f (fun _ => 1) lam + N') U z)
    (hcase : (SolvesOn e (equationRhs n e f (fun _ => 1) lam + N') U (z + v) ∧
      ∀ x ∈ U, ‖(z x).snd + (v x).snd - (c₀ x).snd‖ ≤ θ₀) ∨
      ∀ x ∈ U, periodicLinearizedEquations e (equationRhs n e f (fun _ => 1) lam + N') z v x = 0)
    (x : RealFourSpace) (hx : x ∈ U) :
    ∃ r > 0, ∃ F : RealFourSpace → RealFourSpace, ball x r ⊆ U ∧ EqOn (fun y => matterCurrent (c₀ y).snd (v y)) F (ball x r) ∧
      ContDiffOn ℝ ∞ F (ball x r) ∧ ‖F x‖ ≤ K * ‖(v x).fst‖ * ‖(v x).snd‖ ∧
      m / 2 * ‖v x‖ ^ 2 ≤ -divergence e (0 : Connection ℝ) F x := by
  obtain ⟨r, hr, g, hsub, hgB, hgeq⟩ := hloc x hx
  have hBo : IsOpen (ball x r) := isOpen_ball
  have hxB : x ∈ ball x r := mem_ball_self hr
  have heB : e.IsSmoothOn (ball x r) := ⟨isOpen_ball, he.contDiffOn.mono hsub, fun y hy => he.isInvertible y (hsub hy)⟩
  have hc₀B := hc₀.mono hsub
  have hzB := hz.1.mono hsub
  have hvB := hv.mono hsub
  have hseed : ∀ y ∈ ball x r, fieldGaugeTransform e g c₀ y = WithLp.toLp 2 (seedPotential e f y, firstRepBasePointAtOne) :=
    fun y hy => withLp_prod_ext (hgeq y hy).1 (hgeq y hy).2
  have hsd : ∀ y ∈ ball x r, bifundamentalDoubletFirstRep.groupAction (g y) (c₀ y).snd = firstRepBasePointAtOne := fun y hy => (hgeq y hy).2
  obtain ⟨-, hc0d⟩ := fieldGaugeTransform_contDiffOn_and_sub hOp heB hc₀B hgB
  obtain ⟨hws, hwd⟩ := fieldGaugeTransform_contDiffOn_and_sub hOp heB hzB hgB
  have hgx : g x ∈ unitary (GaugeAmbientAlgebra 2 2) := hgB.mem_unitary x hxB
  obtain ⟨hl, her, hNb, hslz, hnz, -⟩ := hpt x hx
  have hslc : ∀ y ∈ ball x r, IsSlice (c₀ y).snd (v y).snd := fun y hy => (hpt y (hsub hy)).2.2.2.2.2
  have hdev : fieldGaugeTransform e g z x - WithLp.toLp 2 (seedPotential e f x, firstRepBasePointAtOne) = fieldSymmetryAction (1, 1, g x) (z x - c₀ x) := by
    rw [← hseed x hxB]; exact hc0d x hxB z
  have hnd : ‖fieldGaugeTransform e g z x - WithLp.toLp 2 (seedPotential e f x, firstRepBasePointAtOne)‖ ≤ θ₀ := by
    rw [hdev, norm_fieldSymmetryAction_of_mem_unitary hA hgx]; exact hnz
  have has : ‖(fieldGaugeTransform e g z x).fst - seedPotential e f x‖ ≤ θ₀ := by
    have := (norm_withLp_fst_le _).trans hnd; rwa [WithLp.sub_fst, withLp_toLp_prod_fst] at this
  have hφs : ‖(fieldGaugeTransform e g z x).snd - firstRepBasePointAtOne‖ ≤ θ₀ := by
    have := (norm_withLp_snd_le _).trans hnd; rwa [WithLp.sub_snd, withLp_toLp_prod_snd] at this
  have hss : (fieldGaugeTransform e g z x).snd - firstRepBasePointAtOne ∈ normalSlice := by
    have h1 : (fieldGaugeTransform e g z x).snd - firstRepBasePointAtOne = bifundamentalDoubletFirstRep.groupAction (g x) ((z x).snd - (c₀ x).snd) := by
      have := congrArg WithLp.snd hdev
      rw [WithLp.sub_snd, fieldSymmetryAction_one_one_snd, WithLp.sub_snd] at this
      exact this
    have h2 := isSlice_groupAction hgx _ _ hslz
    rw [hsd x hxB] at h2
    rw [h1]; exact h2
  have hNd : Differentiable ℝ ((equationRhs n e f (fun _ => 1) lam + N') x) :=
    differentiable_add ((contDiff_equationRhs hT e f (fun _ => 1) lam x).differentiable (by simp))
      ((contDiff_apply_of_contDiffOn_prod hN' hx).differentiable (by simp))
  have hN'd : Differentiable ℝ (N' x) := (contDiff_apply_of_contDiffOn_prod hN' hx).differentiable (by simp)
  have hEw : periodicFieldEquations e (fieldGaugeTransform e g z) x = (equationRhs n e f (fun _ => 1) lam + N') x (fieldGaugeTransform e g z x).snd := by
    rw [fieldEquations_fieldGaugeTransform hGI heB hzB hgB hxB, hz.2 x hx, ← equationRhs_add_groupAction hT e f lam hNeq hx hgx]; rfl
  have hθδ' : θ₀ < δ₀ := hθδ
  rcases hcase with ⟨hzv, hsm⟩ | hlin
  · obtain ⟨hzvs, -⟩ := fieldGaugeTransform_contDiffOn_and_sub hOp heB (hzv.1.mono hsub) hgB
    set w := fieldGaugeTransform e g z
    set u : RealFourSpace → FieldSpace := fun y => fieldGaugeTransform e g (z + v) y - w y with hudef
    have hus : ContDiffOn ℝ ∞ u (ball x r) := hzvs.sub hws
    have hu : ∀ y ∈ ball x r, u y = fieldSymmetryAction (1, 1, g y) (v y) := fun y hy => by
      simp only [hudef, w]; rw [hwd y hy (z + v)]; congr 1; simp
    have hwu : w + u = fieldGaugeTransform e g (z + v) := funext fun y => by simp [hudef]
    have hsu : (u x).snd ∈ normalSlice := by
      have h2 := isSlice_groupAction hgx _ _ (hslc x hxB)
      rw [hsd x hxB] at h2
      rw [hu x hxB, fieldSymmetryAction_one_one_snd]; exact h2
    have hEwu : periodicFieldEquations e (w + u) x = (equationRhs n e f (fun _ => 1) lam + N') x ((w x).snd + (u x).snd) := by
      rw [hwu, fieldEquations_fieldGaugeTransform hGI heB (hzv.1.mono hsub) hgB hxB, hzv.2 x hx, ← equationRhs_add_groupAction hT e f lam hNeq hx hgx]
      congr 1
      rw [← WithLp.add_snd, ← Pi.add_apply w u, hwu]; rfl
    have hsm' : ‖(w x).snd + (u x).snd - firstRepBasePointAtOne‖ ≤ θ₀ := by
      have h1 : (fieldGaugeTransform e g (z + v) x).snd - firstRepBasePointAtOne = bifundamentalDoubletFirstRep.groupAction (g x) (((z + v) x).snd - (c₀ x).snd) := by
        have := congrArg WithLp.snd (hc0d x hxB (z + v))
        rw [hseed x hxB, WithLp.sub_snd, fieldSymmetryAction_one_one_snd, WithLp.sub_snd] at this
        exact this
      rw [← WithLp.add_snd, ← Pi.add_apply w u, hwu, h1, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction hgx]
      simpa using hsm x hx
    obtain ⟨h1, h2⟩ := residuals_le_of_fieldEquations_add hSB hEx hT hC hθ hθδ' ht hq hg hd heB (hf.mono hsub)
      (differentiableAt_of_contDiffOn_isOpen hBo hws hxB) (differentiableAt_of_contDiffOn_isOpen hBo hus hxB) hl hN'd hNb has hφs hss hsu hEw hEwu hsm'
    obtain ⟨hE, hcd, hb, hmain⟩ := current_bounds_of_residuals_le hA hm hK hθ hs hPR heB (hf.mono hsub) hgB hsd hslc hus hu hxB
      hl her h1 h2
    exact ⟨r, hr, _, hsub, hE, hcd, hb, hmain⟩
  · set w := fieldGaugeTransform e g z
    set u : RealFourSpace → FieldSpace := fun y => fieldSymmetryAction (1, 1, g y) (v y) with hudef
    have hk : ContDiffOn ℝ ∞ (fun y => ((1 : ℍ), (1 : ℍ), g y)) (ball x r) :=
      contDiffOn_const.prodMk (contDiffOn_const.prodMk hgB.contDiffOn)
    have hus : ContDiffOn ℝ ∞ u (ball x r) :=
      ((hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.comp_contDiffOn hk).clm_apply hvB)
    have hu : ∀ y ∈ ball x r, u y = fieldSymmetryAction (1, 1, g y) (v y) := fun y _ => rfl
    have hsu : (u x).snd ∈ normalSlice := by
      have h2 := isSlice_groupAction hgx _ _ (hslc x hxB)
      rw [hsd x hxB] at h2
      rw [hu x hxB, fieldSymmetryAction_one_one_snd]; exact h2
    have hl0 : periodicLinearizedEquations e 0 z v x = fderiv ℝ ((equationRhs n e f (fun _ => 1) lam + N') x) (z x).snd (v x).snd :=
      sub_eq_zero.1 (by rw [← linearizedEquations_eq_sub_fderiv]; exact hlin x hx)
    have hlin' : periodicLinearizedEquations e 0 w u x = fderiv ℝ ((equationRhs n e f (fun _ => 1) lam + N') x) (w x).snd (u x).snd := by
      rw [linearizedEquations_fieldGaugeTransform hGI heB hzB hvB hgB hxB, hl0,
        ← fderiv_apply_map_of_equivariant hNd (bifundamentalDoubletFirstRep.groupAction (g x)) (equationSymmetryAction (1, 1, g x)) (equationRhs_add_groupAction hT e f lam hNeq hx hgx)]
      rw [fieldSymmetryAction_one_one_snd]; rfl
    obtain ⟨h1, h2⟩ := residuals_le_of_linearizedEquations hSB hT hC hθ hθδ' ht hq hg hd heB (hf.mono hsub) hl hN'd hNb has hφs hss hsu
      hlin'
    obtain ⟨hE, hcd, hb, hmain⟩ := current_bounds_of_residuals_le hA hm hK hθ hs hPR heB (hf.mono hsub) hgB hsd hslc hus hu hxB
      hl her h1 h2
    exact ⟨r, hr, _, hsub, hE, hcd, hb, hmain⟩

end CurrentPairingInequality

open PlanarFieldEquations DeckPeriodicTubeSolutions CurrentPairingInequality in
theorem differencePairingEstimate_holds [Fact ResidualPairingEstimate] [Fact SeedAndUnitaryGaugeReduction] [Fact DeformationOperatorCalculus] [Fact FrameChangeActionProperties] [Fact OperatorsGaugeEquivariant] [Fact DeformationExpansion] :
    DifferencePairingEstimate := by
  intro δ₀ n hT
  obtain ⟨m, hm, K, hK, hPR⟩ := exists_pos_currentPairingBound (Fact.out : ResidualPairingEstimate)
  obtain ⟨C, hC, ht, hq, hg, hd⟩ := exists_bilinear_norm_bounds
  have hδ := hT.radius_pos_and_le.1
  have hKD : 0 < K * (2 * (7 * C + 1) + 1) := by positivity
  set θ₀ := min (δ₀ / 2) (m / (2 * (K * (2 * (7 * C + 1) + 1))))
  have hθpos : 0 < θ₀ := lt_min (by linarith) (by positivity)
  have hθδ : θ₀ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hs : K * (2 * (7 * C + 1) + 1) * θ₀ ≤ m / 2 := by
    calc K * (2 * (7 * C + 1) + 1) * θ₀ ≤ K * (2 * (7 * C + 1) + 1) * (m / (2 * (K * (2 * (7 * C + 1) + 1)))) :=
          by gcongr; exact min_le_right _ _
      _ = m / 2 := by field_simp
  refine ⟨θ₀, hθpos, m / 2, by positivity, K, hK, ?_⟩
  intro e U f lam N' c₀ z v he hf _ hN' hNeq hc₀ hv hloc hpt hz hcase
  have key := fun x hx => exists_local_matterCurrent_le_neg_divergence (Fact.out : DeformationOperatorCalculus) (Fact.out : FrameChangeActionProperties) (Fact.out : OperatorsGaugeEquivariant)
    (Fact.out : SeedAndUnitaryGaugeReduction) (Fact.out : DeformationExpansion) hT hm hK hC ht hq hg hd hθpos.le hθδ hs hPR he hf hN' hNeq hc₀ hv
    hloc hpt hz hcase x hx
  refine ⟨contDiffOn_of_locally_contDiffOn fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr, F, hsub, heq, hF, -⟩ := key x hx
    exact ⟨ball x r, isOpen_ball, mem_ball_self hr,
      (hF.mono inter_subset_right).congr fun y hy => heq hy.2⟩
  · obtain ⟨r, hr, F, hsub, heq, hF, hb, hmain⟩ := key x hx
    have hev : (fun y => matterCurrent (c₀ y).snd (v y)) =ᶠ[𝓝 x] F :=
      Filter.eventuallyEq_of_mem (ball_mem_nhds x hr) heq
    have h0 := heq (mem_ball_self hr)
    dsimp only at h0
    refine ⟨by rw [h0]; exact hb, ?_⟩
    rw [divergence_congr_of_eventuallyEq e 0 hev]; exact hmain

instance instFactSeedPairingBound
    [Fact ResidualPairingEstimate] [Fact SeedAndUnitaryGaugeReduction] [Fact DeformationOperatorCalculus] [Fact FrameChangeActionProperties] [Fact OperatorsGaugeEquivariant] [Fact DeformationExpansion] :
    Fact DifferencePairingEstimate := ⟨differencePairingEstimate_holds⟩

end MonopoleEquations
