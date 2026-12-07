import MonopoleEquations.NeckSplicingLimits.AffinePullbackNeckGauges
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.AffineRescaleGaugeConvergence
variable {r s : ℕ} {ι : Type}

def IsBoundedInvertible (M : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) : Prop := L.IsInvertible ∧ ‖L‖ ≤ M ∧ ‖L.inverse‖ ≤ M

theorem exists_eventually_isBoundedInvertible_of_tendsto {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (h : Tendsto L l (𝓝 L₀))
    (h0 : L₀.IsInvertible) : ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ᶠ n in l, IsBoundedInvertible M (L n) := by
  refine ⟨max (‖L₀‖ + 1) (‖L₀.inverse‖ + 1), fun M hM => ?_⟩
  have h1 : ∀ᶠ n in l, (L n).IsInvertible :=
    h.eventually ((ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := RealFourSpace) (F := RealFourSpace)).mem_nhds h0)
  have h2 : Tendsto (fun n => (L n).inverse) l (𝓝 L₀.inverse) :=
    (h0.contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp h
  filter_upwards [h1, h.norm.eventually (gt_mem_nhds (lt_add_one _)),
    h2.norm.eventually (gt_mem_nhds (lt_add_one _))] with n a b c
  exact ⟨a, b.le.trans ((le_max_left _ _).trans hM), c.le.trans ((le_max_right _ _).trans hM)⟩

def affineInverse (z : RealFourSpace) (lam : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace) (x : RealFourSpace) : RealFourSpace := lam⁻¹ • L.inverse (x - z)

section
variable {z : RealFourSpace} {lam M : ℝ} {L : RealFourSpace →L[ℝ] RealFourSpace}

theorem affineInverse_affineRescale (hl : 0 < lam) (hL : L.IsInvertible) (y : RealFourSpace) : affineInverse z lam L (affineRescale z lam L y) = y := by
  obtain ⟨e, rfl⟩ := hL
  simp [affineInverse, affineRescale, smul_smul, hl.ne']

theorem affineRescale_affineInverse (hl : 0 < lam) (hL : L.IsInvertible) (x : RealFourSpace) : affineRescale z lam L (affineInverse z lam L x) = x := by
  obtain ⟨e, rfl⟩ := hL
  simp [affineInverse, affineRescale, smul_smul, hl.ne']

theorem contDiff_affineInverse : ContDiff ℝ ∞ (affineInverse z lam L) := by
  unfold affineInverse
  exact (L.inverse.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul _

theorem contDiff_affineRescale : ContDiff ℝ ∞ (affineRescale z lam L) := by
  unfold affineRescale
  exact contDiff_const.add (L.contDiff.const_smul _)

theorem affineRescale_sub_affineRescale (y y' : RealFourSpace) : affineRescale z lam L y - affineRescale z lam L y' = lam • L (y - y') := by
  simp [affineRescale, smul_sub]

theorem norm_affineRescale_sub_le (hl : 0 < lam) (hL : IsBoundedInvertible M L) (y y' : RealFourSpace) :
    ‖affineRescale z lam L y - affineRescale z lam L y'‖ ≤ lam * (M * ‖y - y'‖) := by
  rw [affineRescale_sub_affineRescale, norm_smul, Real.norm_of_nonneg hl.le]
  gcongr
  exact (L.le_opNorm _).trans (by gcongr; exact hL.2.1)

theorem mul_norm_sub_le_norm_affineRescale_sub (hl : 0 < lam) (hL : IsBoundedInvertible M L) (y y' : RealFourSpace) :
    lam * ‖y - y'‖ ≤ M * ‖affineRescale z lam L y - affineRescale z lam L y'‖ := by
  rw [affineRescale_sub_affineRescale, norm_smul, Real.norm_of_nonneg hl.le, mul_left_comm]
  gcongr
  obtain ⟨⟨e, rfl⟩, -, h⟩ := hL
  calc ‖y - y'‖ = ‖(e : RealFourSpace →L[ℝ] RealFourSpace).inverse ((e : RealFourSpace →L[ℝ] RealFourSpace) (y - y'))‖ := by simp
    _ ≤ _ := (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
end

theorem flat_isSmoothOn {U : Set RealFourSpace} (hU : IsOpen U) : Frame.flat.IsSmoothOn U :=
  ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩

theorem isOpen_annulus (p : RealFourSpace) (a b : ℝ) : IsOpen (annulus p a b) := isOpen_ball.sdiff isClosed_closedBall

theorem mem_annulus {p x : RealFourSpace} {a b : ℝ} : x ∈ annulus p a b ↔ a < ‖x - p‖ ∧ ‖x - p‖ < b := by
  simp [annulus, dist_eq_norm, and_comm]

theorem isSmoothUnitaryOn_mono {g : RealFourSpace → GaugeAmbientAlgebra r s} {U U' : Set RealFourSpace} (h : IsSmoothUnitaryOn g U) (hU : U' ⊆ U) : IsSmoothUnitaryOn g U' :=
  ⟨h.1.mono hU, fun x hx => h.2 x (hU hx)⟩

theorem isSmoothUnitaryOn_mul {g h : RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (hg : IsSmoothUnitaryOn g U) (hh : IsSmoothUnitaryOn h U) :
    IsSmoothUnitaryOn (fun x => g x * h x) U :=
  ⟨hg.1.mul hh.1, fun x hx => mul_mem (hg.2 x hx) (hh.2 x hx)⟩

def starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c g => by
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }

theorem isSmoothUnitaryOn_star {g : RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (hg : IsSmoothUnitaryOn g U) : IsSmoothUnitaryOn (fun x => star (g x)) U :=
  ⟨(starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s).contDiff.comp_contDiffOn hg.1, fun x hx => Unitary.star_mem (hg.2 x hx)⟩

theorem eventually_isSmoothUnitaryOn_of_isCompact {l : Filter ι} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {U Q : Set RealFourSpace} (h : EventuallyUnitaryLocally l g U)
    (hQ : IsCompact Q) (hU : Q ⊆ U) : ∀ᶠ n in l, IsSmoothUnitaryOn (g n) Q := by
  have : ∀ᶠ n in l, ∀ x ∈ Q, ContDiffAt ℝ ∞ (g n) x ∧ g n x ∈ unitary (GaugeAmbientAlgebra r s) := by
    refine hQ.induction_on (p := fun Q => ∀ᶠ n in l, ∀ x ∈ Q,
      ContDiffAt ℝ ∞ (g n) x ∧ g n x ∈ unitary (GaugeAmbientAlgebra r s)) (by simp) ?_ ?_ ?_
    · exact fun a b hab h => h.mono fun n hn x hx => hn x (hab hx)
    · intro a b ha hb
      filter_upwards [ha, hb] with n h1 h2 x hx using hx.elim (h1 x) (h2 x)
    · intro x hx
      obtain ⟨ρ, hρ, h⟩ := h x (hU hx)
      exact ⟨ball x ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ), h.mono fun n hn y hy =>
        ⟨hn.1.contDiffAt (isOpen_ball.mem_nhds hy), hn.2 y hy⟩⟩
  exact this.mono fun n hn => ⟨fun x hx => (hn x hx).1.contDiffWithinAt, fun x hx => (hn x hx).2⟩

theorem gaugeTransform_congr {g g' : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {x : RealFourSpace} (h : g =ᶠ[𝓝 x] g')
    (hA : A x = A' x) : gaugeTransform Frame.flat g A x = gaugeTransform Frame.flat g' A' x := by
  simp only [gaugeTransform, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds, hA]

theorem norm_adjointAction_of_mem_unitary [Fact CurvatureGaugeCovariant] {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (ξ : InfinitesimalGaugeAlgebra r s) :
    ‖InfinitesimalGaugeAlgebra.adjointAction u ξ‖ = ‖ξ‖ :=
  ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat univ 0 (fun _ => u) (flat_isSmoothOn isOpen_univ) contDiffOn_const
    ⟨contDiffOn_const, fun _ _ => hu⟩).2.2.2.2.2.1 0 trivial ξ

theorem norm_gaugeTransform_sub_gaugeTransform [Fact CurvatureGaugeCovariant] {g : RealFourSpace → GaugeAmbientAlgebra r s} {A B : GaugePotential r s} {x : RealFourSpace}
    (hu : g x ∈ unitary (GaugeAmbientAlgebra r s)) :
    ‖gaugeTransform Frame.flat g A x - gaugeTransform Frame.flat g B x‖ = ‖A x - B x‖ := by
  simp only [PiLp.norm_eq_of_L2, gaugeTransform, PiLp.sub_apply, sub_sub_sub_cancel_right, ← map_sub,
    norm_adjointAction_of_mem_unitary hu]

theorem norm_gaugeTransform_const [Fact CurvatureGaugeCovariant] {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (A : GaugePotential r s) (x : RealFourSpace) :
    ‖gaugeTransform Frame.flat (fun _ => u) A x‖ = ‖A x‖ := by
  simp [PiLp.norm_eq_of_L2, gaugeTransform, Frame.directionalDeriv, norm_adjointAction_of_mem_unitary hu]

theorem norm_gaugeTransform_const_mul [Fact CurvatureGaugeCovariant] {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) {A : GaugePotential r s}
    {g : RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U)
    {x : RealFourSpace} (hx : x ∈ U) :
    ‖gaugeTransform Frame.flat (fun y => u * g y) A x‖ = ‖gaugeTransform Frame.flat g A x‖ := by
  rw [← ((Fact.out : CurvatureGaugeCovariant) r s Frame.flat U A g (flat_isSmoothOn hU) hA hg).2.2.2.1 (fun _ => u)
    ⟨contDiffOn_const, fun _ _ => hu⟩ hx, norm_gaugeTransform_const hu]

theorem exists_unitary_near_transition_on_annulus [Fact CurvatureGaugeCovariant] [Fact AnnulusTransitionOscillationBound] [Fact AffinePullbackPropertiesHold] (r s : ℕ) (Λ : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (A : GaugePotential r s) (σ G : RealFourSpace → GaugeAmbientAlgebra r s) (p z : RealFourSpace) (a lam M B ε : ℝ) (L : RealFourSpace →L[ℝ] RealFourSpace), 0 < a →
    0 < lam → IsBoundedInvertible M L → ContDiffOn ℝ ∞ A (annulus p a (Λ * a)) → IsSmoothUnitaryOn σ (annulus p a (Λ * a)) →
    IsSmoothUnitaryOn G (affineRescale z lam L ⁻¹' annulus p a (Λ * a)) →
    (∀ x ∈ annulus p a (Λ * a), ‖gaugeTransform Frame.flat σ A x‖ ≤ ε / a) →
    (∀ y ∈ affineRescale z lam L ⁻¹' annulus p a (Λ * a), ‖gaugeTransform Frame.flat G (affinePullback A z lam L) y‖ ≤ B) →
    4 * M * B * a ≤ ε * lam → ∃ c ∈ unitary (GaugeAmbientAlgebra r s), ∀ y ∈ affineRescale z lam L ⁻¹' annulus p a (Λ * a),
      ‖G y * star (σ (affineRescale z lam L y)) - c‖ ≤ C * ε := by
  obtain ⟨C, hC, H⟩ := (Fact.out : AnnulusTransitionOscillationBound) r s Λ
  refine ⟨C, hC, fun A σ G p z a lam M B ε L ha hl hL hA hσ hG bσ bG hB => ?_⟩
  have hS := isOpen_annulus p a (Λ * a)
  set S := annulus p a (Λ * a) with hSd
  have hm : MapsTo (affineInverse z lam L) S (affineRescale z lam L ⁻¹' S) := fun x hx => by
    simpa [affineRescale_affineInverse hl hL.1] using hx
  have hGx : IsSmoothUnitaryOn (G ∘ affineInverse z lam L) S :=
    ⟨hG.1.comp contDiff_affineInverse.contDiffOn hm, fun x hx => hG.2 _ (hm hx)⟩
  have hh := isSmoothUnitaryOn_mul hGx (isSmoothUnitaryOn_star hσ)
  have gc := (Fact.out : CurvatureGaugeCovariant) r s Frame.flat S A σ (flat_isSmoothOn hS) hA hσ
  have key := H (gaugeTransform Frame.flat σ A) _ p a ε ha gc.1 hh fun x hx => ⟨bσ x hx, by
    rw [gc.2.2.2.1 _ hh hx, gaugeTransform_congr (g' := G ∘ affineInverse z lam L) (A' := A) ?_ rfl]
    · have h3 := ((Fact.out : AffinePullbackPropertiesHold) r s (gaugeTransform Frame.flat (G ∘ affineInverse z lam L) A) z lam L).2.2.1
        hL.1 (affineInverse z lam L x)
      have e : (G ∘ affineInverse z lam L) ∘ affineRescale z lam L = G := by
        funext y; simp [affineInverse_affineRescale hl hL.1]
      rw [((Fact.out : AffinePullbackPropertiesHold) r s A z lam L).2.2.2.1 _ _ (by
        rw [affineRescale_affineInverse hl hL.1]
        exact (hGx.1.contDiffAt (hS.mem_nhds hx)).differentiableAt (by simp)), e,
        affineRescale_affineInverse hl hL.1, abs_of_pos hl] at h3
      have hM : 0 ≤ M := (norm_nonneg _).trans hL.2.1
      have h4 : 4 * ‖L.inverse‖ * ‖gaugeTransform Frame.flat G (affinePullback A z lam L) (affineInverse z lam L x)‖ ≤
          4 * M * B := by
        gcongr
        exacts [hL.2.2, bG _ (hm hx)]
      rw [le_div_iff₀ ha]
      refine le_of_mul_le_mul_left ?_ hl
      nlinarith [mul_le_mul_of_nonneg_right (h3.trans h4) ha.le]
    · filter_upwards [hS.mem_nhds hx] with w hw
      rw [mul_assoc, (hσ.2 w hw).1, mul_one]⟩
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨_, hh.2 x₀ hx₀, fun y hy => ?_⟩
    simpa [affineInverse_affineRescale hl hL.1] using key _ hy x₀ hx₀
  · exact ⟨1, one_mem _, fun y hy => (hne ⟨_, hy⟩).elim⟩

end MonopoleEquations.AffineRescaleGaugeConvergence
