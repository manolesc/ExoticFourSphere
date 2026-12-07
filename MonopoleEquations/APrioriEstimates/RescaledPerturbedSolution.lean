import MonopoleEquations.APrioriEstimates.RescaledNonlinearity
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledRegularity

theorem one_le_of_frameBoundedOn {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) {k : ℕ} {K : ℝ}
    (h : FrameBoundedOn e U k K) : 1 ≤ K := by
  have h1 := (h x hx).1
  have h2 : ‖e x‖ ≤ K := by simpa using (h x hx).2 0 (Nat.zero_le _)
  have h3 : e.coframe x ∘L e x = ContinuousLinearMap.id ℝ RealFourSpace := by
    ext1 v; exact he.coframe_apply_frame hx v
  have h4 := ContinuousLinearMap.opNorm_comp_le (e.coframe x) (e x)
  rw [h3, ContinuousLinearMap.norm_id] at h4
  have h5 : ‖e.coframe x‖ * ‖e x‖ ≤ K * K := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  nlinarith [norm_nonneg (e x)]

theorem affineRescale_zero (x₀ : RealFourSpace) (ρ : ℝ) (g : RealFourSpace ≃L[ℝ] RealFourSpace) : affineRescale x₀ ρ g 0 = x₀ := by simp [affineRescale]

theorem pullbackFrame_isSmoothOn {e : Frame} {U U' : Set RealFourSpace} (he : e.IsSmoothOn U) {x₀ : RealFourSpace} {ρ : ℝ}
    {g : RealFourSpace ≃L[ℝ] RealFourSpace} (hU' : IsOpen U') (hm : MapsTo (affineRescale x₀ ρ g) U' U) :
    (pullbackFrame e x₀ ρ g).IsSmoothOn U' := by
  refine ⟨hU', contDiffOn_const.clm_comp (he.contDiffOn.comp (contDiff_affineRescale x₀ ρ g).contDiffOn hm),
    fun y hy => ?_⟩
  obtain ⟨A, hA⟩ := he.isInvertible _ (hm hy)
  exact ⟨A.trans g.symm, by rw [pullbackFrame, ← hA]; rfl⟩

theorem pullbackFrame_frameBoundedOn {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x₀ : RealFourSpace} {ρ K : ℝ}
    {g : RealFourSpace ≃L[ℝ] RealFourSpace} (hg : (g : RealFourSpace →L[ℝ] RealFourSpace) = e x₀) (hb : FrameBoundedOn e U 3 K) (hρ : 0 ≤ ρ)
    (hm : MapsTo (affineRescale x₀ ρ g) (ball 0 1) U) (hρK : ρ * K ^ 3 ≤ 1 / 2) :
    FrameBoundedOn (pullbackFrame e x₀ ρ g) (ball 0 1) 3 2 := by
  have hx : x₀ ∈ U := by simpa [affineRescale_zero] using hm (mem_ball_self one_pos)
  have hK := one_le_of_frameBoundedOn he hx hb
  have hs := pullbackFrame_isSmoothOn he isOpen_ball hm
  have g1 : ‖(g : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ K := by rw [hg]; simpa using (hb _ hx).2 0 (Nat.zero_le _)
  have g2 : ‖(g.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ K := by
    have := (hb _ hx).1
    rwa [Frame.coframe, ← hg, ContinuousLinearMap.inverse_equiv] at this
  let M : RealFourSpace →L[ℝ] RealFourSpace := ρ • (g : RealFourSpace →L[ℝ] RealFourSpace)
  have hM : ‖M‖ ≤ ρ * K := by
    rw [norm_smul, Real.norm_of_nonneg hρ]; exact mul_le_mul_of_nonneg_left g1 hρ
  have hK2 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  have hM1 : ρ * K ≤ 1 := by nlinarith
  let L := ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace RealFourSpace (g.symm : RealFourSpace →L[ℝ] RealFourSpace)
  have hL : ‖L‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun A => ?_
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right g2 (norm_nonneg _))
  have hd : ∀ j, 1 ≤ j → j ≤ 3 → ∀ z ∈ ball (0 : RealFourSpace) 1,
      ‖iteratedFDeriv ℝ j (pullbackFrame e x₀ ρ g) z‖ ≤ 1 / 2 := by
    intro j h1 h3 z hz
    have hf : ContDiffAt ℝ ∞ (fun y => e (x₀ + M y)) z :=
      (he.contDiffOn.comp (contDiff_affineRescale x₀ ρ g).contDiffOn hm).contDiffAt (isOpen_ball.mem_nhds hz)
    have a1 := L.norm_iteratedFDeriv_comp_left hf (n := j) (by exact_mod_cast le_top)
    have a2 := norm_iteratedFDeriv_comp_affine_le M x₀ he.isOpen he.contDiffOn (z := z) (hm hz) j
    have a3 : ‖iteratedFDeriv ℝ j e (x₀ + M z)‖ ≤ K := (hb _ (hm hz)).2 j h3
    have a4 : ‖M‖ ^ j ≤ ρ * K :=
      (pow_le_of_le_one (norm_nonneg _) (hM.trans hM1) (by omega)).trans hM
    calc _ ≤ _ := a1
      _ ≤ K * (K * (ρ * K)) := mul_le_mul hL (a2.trans (mul_le_mul a3 a4 (by positivity) (by linarith)))
          (norm_nonneg _) (by linarith)
      _ = ρ * K ^ 3 := by ring
      _ ≤ _ := hρK
  have h0 : pullbackFrame e x₀ ρ g 0 = ContinuousLinearMap.id ℝ RealFourSpace := by
    rw [pullbackFrame, affineRescale_zero, ← hg]; ext1 v; simp
  have hn : ∀ z ∈ ball (0 : RealFourSpace) 1, ‖pullbackFrame e x₀ ρ g z - ContinuousLinearMap.id ℝ RealFourSpace‖ ≤ 1 / 2 := by
    intro z hz
    have := (convex_ball (0 : RealFourSpace) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (C := 1 / 2)
      (f := pullbackFrame e x₀ ρ g) (fun y hy => hs.differentiableAt hs.contDiffOn hy) (fun y hy => by
        have := hd 1 le_rfl (by norm_num) y hy
        rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at this)
      (mem_ball_self one_pos) hz
    rw [h0, sub_zero] at this
    have h2 := mem_ball_zero_iff.1 hz
    linarith
  intro z hz
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_, fun j hj => ?_⟩
  · have h1 := hs.frame_apply_coframe hz v
    set w := (pullbackFrame e x₀ ρ g).coframe z v
    have h2 := (pullbackFrame e x₀ ρ g z - ContinuousLinearMap.id ℝ RealFourSpace).le_of_opNorm_le (hn z hz) w
    rw [sub_apply, h1, ContinuousLinearMap.id_apply] at h2
    have h3 := norm_sub_norm_le w v
    rw [norm_sub_rev] at h3
    linarith
  · rcases Nat.eq_zero_or_pos j with rfl | h1
    · rw [norm_iteratedFDeriv_zero]
      have h3 := norm_sub_norm_le (pullbackFrame e x₀ ρ g z) (ContinuousLinearMap.id ℝ RealFourSpace)
      rw [ContinuousLinearMap.norm_id] at h3
      linarith [hn z hz]
    · linarith [hd j h1 hj z hz]

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
  {τ : GaugeFactor r s → ℝ}

theorem isPerturbedSolution_restrict {D : LocalConfiguration r s V} {NF ND} {d d' : ℕ} {K : ℝ} (h : D.IsPerturbedSolution P τ NF ND d K)
    {S : Set RealFourSpace} (hS : IsOpen S) (hSU : S ⊆ D.domain) (hd : d' ≤ d) :
    (D.restrict S).IsPerturbedSolution P τ NF ND d' K where
  isSmooth := ⟨h.isSmooth.frame_isSmoothOn.mono hS hSU, h.isSmooth.potential_contDiffOn.mono hSU, h.isSmooth.spinor_contDiffOn.mono hSU⟩
  frameBoundedOn := fun y hy => ⟨(h.frameBoundedOn y (hSU hy)).1, fun j hj => (h.frameBoundedOn y (hSU hy)).2 j (hj.trans hd)⟩
  curvatureNonlinearity_bounded := fun a => ⟨(h.curvatureNonlinearity_bounded a).contDiffOn.mono (prod_mono hSU subset_rfl),
    fun j hj x hx => (h.curvatureNonlinearity_bounded a).norm_iteratedFDeriv_le j (hj.trans hd) x (hSU hx)⟩
  spinorNonlinearity_bounded := ⟨h.spinorNonlinearity_bounded.contDiffOn.mono (prod_mono hSU subset_rfl),
    fun j hj x hx => h.spinorNonlinearity_bounded.norm_iteratedFDeriv_le j (hj.trans hd) x (hSU hx)⟩
  curvatureNonlinearity_equivariant := fun a x hx => h.curvatureNonlinearity_equivariant a x (hSU hx)
  spinorNonlinearity_equivariant := fun x hx => h.spinorNonlinearity_equivariant x (hSU hx)
  norm_spinor_le := fun x hx => h.norm_spinor_le x (hSU hx)
  curvatureResidual_eq := fun a x hx => h.curvatureResidual_eq a x (hSU hx)
  chiralOperator_eq := fun x hx => h.chiralOperator_eq x (hSU hx)

def rescaledLocalConfiguration (D : LocalConfiguration r s V) (x₀ : RealFourSpace) (ρ : ℝ) (g : RealFourSpace ≃L[ℝ] RealFourSpace) (κ : ℝ) : LocalConfiguration r s V :=
  ⟨ball 0 1, pullbackFrame D.frame x₀ ρ g, fun y => ρ • D.potential (affineRescale x₀ ρ g y), fun y => κ • D.spinor (affineRescale x₀ ρ g y)⟩

def quadraticMomentTerm (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (a : Fin 3) (v : V) : InfinitesimalGaugeAlgebra r s := P.scaledMomentMap τ v v a

theorem contDiff_quadraticMomentTerm (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (a : Fin 3) : ContDiff ℝ ∞ (quadraticMomentTerm P τ a) :=
  (InfinitesimalGaugeAlgebra.couplingScale τ).contDiff.comp ((P.polarizedMomentMap a).contDiff.clm_apply contDiff_id)

theorem curvatureResidual_zero_eq_selfDualFieldStrength (D : LocalConfiguration r s V) (a : Fin 3) (y : RealFourSpace) : D.curvatureResidual P 0 a y = selfDualFieldStrength D.frame D.potential y a := by
  have : ∀ ξ : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.couplingScale 0 ξ = 0 := fun ξ => by ext α; simp [InfinitesimalGaugeAlgebra.couplingScale_apply]
  simp [LocalConfiguration.curvatureResidual, QuaternionicRepresentation.curvatureResidual, QuaternionicRepresentation.scaledMomentMap, this]

theorem rescaled_isPerturbedSolution_and_norm_le (hP : P.IsQuaternionicUnitary) {D : LocalConfiguration r s V} {NF ND} {K : ℝ} (h : D.IsPerturbedSolution P τ NF ND 3 K)
    (hΦ : ∀ y ∈ D.domain, 2 * ‖D.spinor y‖ ≤ K) {x₀ : RealFourSpace} {ρ κ C δ : ℝ} {g : RealFourSpace ≃L[ℝ] RealFourSpace}
    (hg : (g : RealFourSpace →L[ℝ] RealFourSpace) = D.frame x₀) (hρ : 0 ≤ ρ) (hm : MapsTo (affineRescale x₀ ρ g) (ball 0 1) D.domain)
    (hρK : ρ * K ^ 3 ≤ 1 / 2) (hκ : 0 < κ) (hκK : κ * K ≤ δ) (hδ : δ ≤ 1) (hC : 0 ≤ C)
    (hCF : ∀ a, ∀ j ≤ 3, ∀ x ∈ D.domain, ∀ v,
      ‖iteratedFDeriv ℝ j (cutoffShiftedNonlinearity K (quadraticMomentTerm P τ a) (NF a)) (x, v)‖ ≤ C)
    (hCD : ∀ j ≤ 3, ∀ x ∈ D.domain, ∀ v, ‖iteratedFDeriv ℝ j (cutoffShiftedNonlinearity K (fun _ => 0) ND) (x, v)‖ ≤ C)
    (hρC : ρ * (C * κ⁻¹ ^ 3) ≤ δ / 2) :
    (∃ NF' ND', (rescaledLocalConfiguration D x₀ ρ g κ).IsPerturbedSolution P 0 NF' ND' 3 2) ∧ ∀ y ∈ ball (0 : RealFourSpace) 1,
      ‖(rescaledLocalConfiguration D x₀ ρ g κ).spinor y‖ ≤ δ ∧ ‖selfDualFieldStrength (rescaledLocalConfiguration D x₀ ρ g κ).frame (rescaledLocalConfiguration D x₀ ρ g κ).potential y‖ ≤ δ := by
  have hx : x₀ ∈ D.domain := by simpa [affineRescale_zero] using hm (mem_ball_self one_pos)
  have hK := one_le_of_frameBoundedOn h.isSmooth.frame_isSmoothOn hx h.frameBoundedOn
  have hK0 : 0 < K := by linarith
  have g1 : ‖(g : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ K := by rw [hg]; simpa using (h.frameBoundedOn _ hx).2 0 (Nat.zero_le _)
  have hK2 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hκ1 : κ ≤ 1 := by nlinarith
  have hgρ : ρ * ‖(g : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ 1 := by nlinarith
  have hX : 0 ≤ C * κ⁻¹ ^ 3 := by positivity
  have b1 := fun a => rescaledNonlinearity_contDiffOn_and_norm_le (c := ρ ^ 2) (δ := δ / 2) h.isSmooth.frame_isSmoothOn.isOpen hm hρ hgρ hκ hκ1 (by positivity)
    (contDiffOn_cutoffShiftedNonlinearity K (contDiff_quadraticMomentTerm P τ a) (h.curvatureNonlinearity_bounded a).contDiffOn) (hCF a)
    (le_trans (mul_le_mul_of_nonneg_right (by nlinarith) hX) hρC)
  have b2 := rescaledNonlinearity_contDiffOn_and_norm_le (c := κ * ρ) (δ := δ / 2) h.isSmooth.frame_isSmoothOn.isOpen hm hρ hgρ hκ hκ1 (by positivity)
    (contDiffOn_cutoffShiftedNonlinearity K contDiff_const h.spinorNonlinearity_bounded.contDiffOn) hCD
    (le_trans (mul_le_mul_of_nonneg_right (by nlinarith) hX) hρC)
  have haf := (contDiff_affineRescale x₀ ρ g).contDiffOn (s := ball 0 1)
  have hΦ' : ∀ y ∈ ball (0 : RealFourSpace) 1, ‖(rescaledLocalConfiguration D x₀ ρ g κ).spinor y‖ ≤ δ := fun y hy => by
    have := hΦ _ (hm hy)
    show ‖κ • D.spinor (affineRescale x₀ ρ g y)‖ ≤ δ
    rw [norm_smul, Real.norm_of_nonneg hκ.le]
    nlinarith [norm_nonneg (D.spinor (affineRescale x₀ ρ g y))]
  have hinv : ∀ v : V, κ⁻¹ • κ • v = v := fun v => by rw [smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
  have hF : ∀ a, ∀ y ∈ ball (0 : RealFourSpace) 1, selfDualFieldStrength (rescaledLocalConfiguration D x₀ ρ g κ).frame (rescaledLocalConfiguration D x₀ ρ g κ).potential y a =
      rescaledNonlinearity x₀ ρ g κ (ρ ^ 2) (cutoffShiftedNonlinearity K (quadraticMomentTerm P τ a) (NF a)) (y, (rescaledLocalConfiguration D x₀ ρ g κ).spinor y) := by
    intro a y hy
    have e1 := fieldStrength_pullbackFrame (e := D.frame) (x₀ := x₀) (ρ := ρ) (g := g) (B' := (rescaledLocalConfiguration D x₀ ρ g κ).potential) (B := D.potential)
      (fun _ => rfl) y
    have e2 := h.curvatureResidual_eq a _ (hm hy)
    show selfDualComponents _ (fieldStrength (pullbackFrame D.frame x₀ ρ g) _ y) a = _
    rw [e1, map_smul]
    simp only [rescaledNonlinearity, cutoffShiftedNonlinearity, rescaledLocalConfiguration, hinv, fibreCutoff_eq_one hK0 (hΦ _ (hm hy)), one_smul, ← e2]
    simp [LocalConfiguration.curvatureResidual, QuaternionicRepresentation.curvatureResidual, quadraticMomentTerm, selfDualFieldStrength]
  have hbeta : ∀ u ∈ unitary (GaugeAmbientAlgebra r s), ∀ v, fibreCutoff K (P.groupAction u v) = fibreCutoff K v := fun u hu v => by
    simp only [fibreCutoff, hP.norm_groupAction hu]
  refine ⟨⟨fun a => rescaledNonlinearity x₀ ρ g κ (ρ ^ 2) (cutoffShiftedNonlinearity K (quadraticMomentTerm P τ a) (NF a)),
    rescaledNonlinearity x₀ ρ g κ (κ * ρ) (cutoffShiftedNonlinearity K (fun _ => 0) ND),
    ⟨pullbackFrame_isSmoothOn h.isSmooth.frame_isSmoothOn isOpen_ball hm, (h.isSmooth.potential_contDiffOn.comp haf hm).const_smul ρ,
      (h.isSmooth.spinor_contDiffOn.comp haf hm).const_smul κ⟩, pullbackFrame_frameBoundedOn h.isSmooth.frame_isSmoothOn hg h.frameBoundedOn hρ hm hρK,
    fun a => ⟨(b1 a).1, fun j hj x hx v _ => ((b1 a).2 j hj x hx v).trans (by linarith)⟩,
    ⟨b2.1, fun j hj x hx v _ => (b2.2 j hj x hx v).trans (by linarith)⟩, ?_, ?_,
    fun y hy => (hΦ' y hy).trans (by linarith), fun a y hy => by rw [curvatureResidual_zero_eq_selfDualFieldStrength, hF a y hy], ?_⟩,
    fun y hy => ⟨hΦ' y hy, ?_⟩⟩
  · intro a y hy u hu v
    have : quadraticMomentTerm P τ a (P.groupAction u (κ⁻¹ • v)) = InfinitesimalGaugeAlgebra.adjointAction u (quadraticMomentTerm P τ a (κ⁻¹ • v)) := by
      simp only [quadraticMomentTerm, QuaternionicRepresentation.scaledMomentMap, PiLp.toLp_apply, hP.polarizedMomentMap_groupAction hu, InfinitesimalGaugeAlgebra.couplingScale_adjointAction]
    simp only [rescaledNonlinearity, cutoffShiftedNonlinearity]
    rw [← map_smul (P.groupAction u), hbeta u hu, h.curvatureNonlinearity_equivariant a _ (hm hy) u hu, this]
    simp only [map_smul, map_add]
  · intro y hy u hu v
    simp only [rescaledNonlinearity, cutoffShiftedNonlinearity, add_zero]
    rw [← map_smul (P.groupAction u), hbeta u hu, h.spinorNonlinearity_equivariant _ (hm hy) u hu]
    simp only [map_smul]
  · intro y hy
    have e1 := firstOrderOperator_pullbackFrame (e := D.frame) (x₀ := x₀) (ρ := ρ) (g := g) (Γ := P.positiveSpinorConnection D.frame D.potential)
      (Γ' := P.positiveSpinorConnection (pullbackFrame D.frame x₀ ρ g) (rescaledLocalConfiguration D x₀ ρ g κ).potential) (u' := (rescaledLocalConfiguration D x₀ ρ g κ).spinor) (u := D.spinor)
      (positiveSpinorConnection_pullbackFrame (B' := (rescaledLocalConfiguration D x₀ ρ g κ).potential) (B := D.potential) P (fun _ => rfl)) κ P.symbol (fun _ => rfl) y
    refine e1.trans ?_
    simp only [rescaledNonlinearity, cutoffShiftedNonlinearity, rescaledLocalConfiguration, hinv, fibreCutoff_eq_one hK0 (hΦ _ (hm hy)), one_smul, add_zero,
      ← h.chiralOperator_eq _ (hm hy)]
    rfl
  · have hδ0 : 0 ≤ δ := by nlinarith
    have hc : ∀ a, ‖selfDualFieldStrength (rescaledLocalConfiguration D x₀ ρ g κ).frame (rescaledLocalConfiguration D x₀ ρ g κ).potential y a‖ ^ 2 ≤ (δ / 2) ^ 2 := fun a => by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [hF a y hy]
      simpa using (b1 a).2 0 (Nat.zero_le _) y hy _
    refine (sq_le_sq₀ (norm_nonneg _) hδ0).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    nlinarith [hc 0, hc 1, hc 2]

end RescaledRegularity
end MonopoleEquations
