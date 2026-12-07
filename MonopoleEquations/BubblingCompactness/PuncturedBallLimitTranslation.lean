import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace TranslationInvariance

section
variable {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

theorem mapsTo_add_ball (c x : E) (ρ : ℝ) :
    MapsTo (fun y => y + c) (ball x ρ) (ball (x + c) ρ) := by
  intro y hy
  simpa [mem_ball, dist_eq_norm] using hy

theorem contDiffOn_add_const (c : E) (S : Set E) : ContDiffOn ℝ ∞ (fun y : E => y + c) S :=
  (contDiff_id.add contDiff_const).contDiffOn

theorem tendstoSmoothLocally_comp_add_const {l : Filter ι} {U : Set E} {f : ι → E → W} {g : E → W} (c : E)
    (h : TendstoSmoothLocally l U f g) :
    TendstoSmoothLocally l ((fun x => x + c) ⁻¹' U) (fun n x => f n (x + c)) (fun x => g (x + c)) := by
  refine ⟨h.isOpen.preimage (continuous_add_const c), ?_, ?_⟩
  · exact h.contDiffOn.comp (contDiffOn_add_const c _) (fun x hx => hx)
  · intro x hx k
    obtain ⟨ρ, hρ, H⟩ := h.tendsto_iteratedFDeriv _ hx k
    refine ⟨ρ, hρ, fun ε hε => ?_⟩
    filter_upwards [H ε hε] with n hn
    refine ⟨hn.1.comp (contDiffOn_add_const c _) (mapsTo_add_ball c x ρ), fun j hj y hy => ?_⟩
    rw [iteratedFDeriv_comp_add_right, iteratedFDeriv_comp_add_right]
    exact hn.2 j hj _ (mapsTo_add_ball c x ρ hy)

theorem tendstoSmoothLocally_mono {l : Filter ι} {U U' : Set E} {f : ι → E → W} {g : E → W}
    (h : TendstoSmoothLocally l U f g) (hU : U' ⊆ U) (ho : IsOpen U') : TendstoSmoothLocally l U' f g :=
  ⟨ho, h.contDiffOn.mono hU, fun x hx k => h.tendsto_iteratedFDeriv x (hU hx) k⟩

theorem preimage_ball_translate (c a : E) (ρ : ℝ) :
    (fun y => y + c) ⁻¹' ball a ρ = ball (a - c) ρ := by
  ext y
  simp [mem_ball, dist_eq_norm]

theorem preimage_add_ball_diff_singleton (z : E) (R : ℝ) :
    (fun y => y + z) ⁻¹' (ball z R \ {z}) = ball 0 R \ {0} := by
  ext y
  simp only [mem_preimage, Set.mem_sdiff, mem_singleton_iff, mem_ball, dist_eq_norm]
  simp

theorem preimage_add_neg_ball_zero_diff_singleton (z : E) (R : ℝ) :
    (fun y => y + -z) ⁻¹' (ball 0 R \ {0}) = ball z R \ {z} := by
  ext y
  simp only [mem_preimage, Set.mem_sdiff, mem_singleton_iff, mem_ball, dist_eq_norm]
  simp [sub_eq_add_neg, add_eq_zero_iff_eq_neg]
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem rescale_one_frame (D : LocalConfiguration r s V) (z : RealFourSpace) : (D.rescale z 1).frame = fun y => D.frame (y + z) := by
  funext y; simp [LocalConfiguration.rescale, add_comm]
theorem rescale_one_potential (D : LocalConfiguration r s V) (z : RealFourSpace) : (D.rescale z 1).potential = fun y => D.potential (y + z) := by
  funext y; simp [LocalConfiguration.rescale, add_comm]
theorem rescale_one_spinor (D : LocalConfiguration r s V) (z : RealFourSpace) : (D.rescale z 1).spinor = fun y => D.spinor (y + z) := by
  funext y; simp [LocalConfiguration.rescale, add_comm]

theorem restrict_rescale_one (D : LocalConfiguration r s V) (z x : RealFourSpace) (ρ : ℝ) :
    (D.rescale z 1).restrict (ball x ρ) = (D.restrict (ball (x + z) ρ)).rescale z 1 := by
  have h : (fun y : RealFourSpace => z + (1 : ℝ) • y) ⁻¹' ball (x + z) ρ = ball x ρ := by
    have : (fun y : RealFourSpace => z + (1 : ℝ) • y) = fun y => y + z := by
      funext y; simp [add_comm]
    rw [this, preimage_ball_translate]; simp
  simp only [LocalConfiguration.restrict, LocalConfiguration.rescale, h]

theorem gaugeTransform_rescale_one_potential_apply (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (z : RealFourSpace) (g : RealFourSpace → GaugeAmbientAlgebra r s) (x : RealFourSpace) :
    ((D.rescale z 1).applyGaugeTransform P g).potential (x + -z) = (D.applyGaugeTransform P fun y => g (y + -z)).potential x := by
  have hx : x + -z + z = x := by abel
  simp only [LocalConfiguration.applyGaugeTransform, rescale_one_frame, rescale_one_potential, gaugeTransform, Frame.directionalDeriv, Frame.basisVector, hx,
    fderiv_comp_add_right]

theorem gaugeTransform_rescale_one_spinor_apply (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (z : RealFourSpace) (g : RealFourSpace → GaugeAmbientAlgebra r s) (x : RealFourSpace) :
    ((D.rescale z 1).applyGaugeTransform P g).spinor (x + -z) = (D.applyGaugeTransform P fun y => g (y + -z)).spinor x := by
  have hx : x + -z + z = x := by abel
  simp only [LocalConfiguration.applyGaugeTransform, rescale_one_spinor, hx]

end TranslationInvariance
open TranslationInvariance

theorem puncturedBallLimitEverywhere_holds [Fact PuncturedBallLimitAtZero] [Fact RescalingProperties] : PuncturedBallLimitEverywhere := by
  intro z r s V _ _ _ P τ hP ι l D e' R hR he hok hs hj hjt
  have hres := (Fact.out : RescalingProperties) r s V P τ hP
  have hmem : ∀ {x : RealFourSpace}, x ∈ ball (0 : RealFourSpace) R \ {0} → x + z ∈ ball z R \ {z} := by
    intro x hx
    rw [← preimage_add_ball_diff_singleton z R] at hx
    exact hx
  have hback : ∀ (d : ℕ) (t : ℝ) (n : ι) (y : RealFourSpace), (D n).FieldJetBound P d (y + z) t →
      ((D n).rescale z 1).FieldJetBound P d y t := by
    intro d t n y h
    have := ((hres (D n) z 1 one_pos).2.2.1 d y t).2 (by simpa [add_comm] using h)
    simpa using this
  have he2 : Frame.IsSmoothOn (fun y => e' (y + z)) (ball 0 R) := by
    have hm : MapsTo (fun y : RealFourSpace => y + z) (ball 0 R) (ball z R) := by
      intro y hy
      simpa using mapsTo_add_ball z 0 R hy
    exact ⟨isOpen_ball, he.contDiffOn.comp (contDiffOn_add_const z _) hm, fun x hx => he.isInvertible _ (hm hx)⟩
  have hok2 : EventuallySmoothLocally (l : Filter ι) (fun n => (D n).rescale z 1) (ball 0 R \ {0}) := by
    intro x hx
    obtain ⟨ρ, hρ, H⟩ := hok _ (hmem hx)
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [H] with n hn
    rw [restrict_rescale_one]
    exact (hres _ z 1 one_pos).1 hn
  have hs2 : TendstoSmoothLocally (l : Filter ι) (ball 0 R \ {0}) (fun n => ((D n).rescale z 1).frame)
      (fun y => e' (y + z)) := by
    have := tendstoSmoothLocally_comp_add_const z hs
    rw [preimage_add_ball_diff_singleton] at this
    simpa only [rescale_one_frame] using this
  have hj2 : EventuallyJetBoundedLocally P (l : Filter ι) (fun n => (D n).rescale z 1) (ball 0 R \ {0}) := by
    intro x hx
    obtain ⟨ρ, hρ, H⟩ := hj _ (hmem hx)
    refine ⟨ρ, hρ, fun d => ?_⟩
    obtain ⟨t, ht⟩ := H d
    refine ⟨t, ?_⟩
    filter_upwards [ht] with n hn y hy
    exact hback d t n y (hn _ (mapsTo_add_ball z x ρ hy))
  have hjt2 : ∀ d, ∃ t, ∀ y ∈ ball (0 : RealFourSpace) R \ {0}, ∀ᶠ n in (l : Filter ι),
      ((D n).rescale z 1).FieldJetBound P d y t := by
    intro d
    obtain ⟨t, ht⟩ := hjt d
    refine ⟨t, fun y hy => ?_⟩
    filter_upwards [ht _ (hmem hy)] with n hn
    exact hback d t n y hn
  obtain ⟨g, A', Φ', hA, hΦ, hG⟩ := (Fact.out : PuncturedBallLimitAtZero) r s V P τ hP ι l
    (fun n => (D n).rescale z 1) (fun y => e' (y + z)) R hR he2 hok2 hs2 hj2 hjt2
  have hsub : ball z (R / 2) \ {z} ⊆ ball z R \ {z} :=
    sdiff_subset_sdiff_left (ball_subset_ball (by linarith))
  have hopen : IsOpen (ball z (R / 2) \ {z}) := isOpen_ball.sdiff isClosed_singleton
  have hm0 : MapsTo (fun y : RealFourSpace => y + -z) (ball z (R / 2)) (ball 0 (R / 2)) := by
    intro y hy
    simpa using mapsTo_add_ball (-z) z (R / 2) hy
  refine ⟨fun n y => g n (y + -z), fun y => A' (y + -z), fun y => Φ' (y + -z),
    hA.comp (contDiffOn_add_const (-z) _) hm0, hΦ.comp (contDiffOn_add_const (-z) _) hm0, ?_⟩
  refine ⟨⟨hopen, he.contDiffOn.mono (hsub.trans sdiff_subset), fun x hx => he.isInvertible x (hsub hx).1⟩,
    fun x hx => hok x (hsub hx), ?_, tendstoSmoothLocally_mono hs hsub hopen, ?_, ?_⟩
  · intro x hx
    have hx' : x + -z ∈ ball (0 : RealFourSpace) (R / 2) \ {0} := by
      change x ∈ ball z (R / 2) \ {z} at hx
      rw [← preimage_add_neg_ball_zero_diff_singleton z (R / 2)] at hx
      exact hx
    obtain ⟨ρ, hρ, H⟩ := hG.eventuallyUnitaryLocally _ hx'
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [H] with n hn
    exact ⟨hn.contDiffOn.comp (contDiffOn_add_const (-z) _) (mapsTo_add_ball (-z) x ρ),
      fun y hy => hn.mem_unitary _ (mapsTo_add_ball (-z) x ρ hy)⟩
  · have := tendstoSmoothLocally_comp_add_const (-z) hG.tendsto_potential
    change TendstoSmoothLocally _ ((fun y => y + -z) ⁻¹' (ball 0 (R / 2) \ {0})) _ _ at this
    rw [preimage_add_neg_ball_zero_diff_singleton] at this
    simpa only [gaugeTransform_rescale_one_potential_apply] using this
  · have := tendstoSmoothLocally_comp_add_const (-z) hG.tendsto_spinor
    change TendstoSmoothLocally _ ((fun y => y + -z) ⁻¹' (ball 0 (R / 2) \ {0})) _ _ at this
    rw [preimage_add_neg_ball_zero_diff_singleton] at this
    simpa only [gaugeTransform_rescale_one_spinor_apply] using this

instance instFactPuncturedBallLimitEverywhere [Fact PuncturedBallLimitAtZero] [Fact RescalingProperties] :
    Fact PuncturedBallLimitEverywhere := ⟨puncturedBallLimitEverywhere_holds⟩

end MonopoleEquations
