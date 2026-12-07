import MonopoleEquations.NeckSplicingLimits.FirstOrderOperatorL2Bounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FirstOrderOperatorLimit
variable {ι W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem integrableOn_and_integral_le_of_forall_isCompact (V : Set RealFourSpace) (hV : IsOpen V) (g : RealFourSpace → ℝ) (hg0 : ∀ x ∈ V, 0 ≤ g x)
    (hgc : ContinuousOn g V) (E : ℝ) (hE : ∀ Q ⊆ V, IsCompact Q → (∫ y in Q, g y) ≤ E) :
    IntegrableOn g V ∧ (∫ y in V, g y) ≤ E := by
  have := hV.locallyCompactSpace
  let K := CompactExhaustion.choice V
  let φ : ℕ → Set RealFourSpace := fun n => Subtype.val '' K n
  have hφc : ∀ n, IsCompact (φ n) := fun n => (K.isCompact n).image continuous_subtype_val
  have hφV : ∀ n, φ n ⊆ V := fun n => Subtype.coe_image_subset _ _
  have hφm : ∀ n, MeasurableSet (φ n) := fun n => (hφc n).isClosed.measurableSet
  have hres : ∀ n, (volume.restrict V).restrict (φ n) = volume.restrict (φ n) := fun n => by
    rw [Measure.restrict_restrict (hφm n), inter_eq_left.2 (hφV n)]
  have hcov : AECover (volume.restrict V) atTop φ := by
    refine ⟨?_, hφm⟩
    filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
    obtain ⟨n, hn⟩ := K.exists_mem ⟨x, hx⟩
    exact eventually_atTop.2 ⟨n, fun m hm => ⟨_, K.subset hm hn, rfl⟩⟩
  have hint : ∀ n, IntegrableOn g (φ n) (volume.restrict V) := fun n => by
    rw [IntegrableOn, hres]; exact (hgc.mono (hφV n)).integrableOn_compact (μ := volume) (hφc n)
  have hI : Integrable g (volume.restrict V) := by
    refine hcov.integrable_of_integral_norm_bounded E hint (Eventually.of_forall fun n => ?_)
    rw [hres]
    calc (∫ x in φ n, ‖g x‖) = ∫ x in φ n, g x :=
          setIntegral_congr_fun (hφm n) fun x hx => by
            simp [Real.norm_eq_abs, abs_of_nonneg (hg0 x (hφV n hx))]
      _ ≤ E := hE _ (hφV n) (hφc n)
  refine ⟨hI, ?_⟩
  have ht := hcov.integral_tendsto_of_countably_generated hI
  refine le_of_tendsto' ht fun n => ?_
  rw [hres]; exact hE _ (hφV n) (hφc n)

theorem firstOrderOperator_congr_of_eventuallyEq (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W') {f g : RealFourSpace → W} {x : RealFourSpace}
    (h : f =ᶠ[𝓝 x] g) : firstOrderOperatorWithPotential e γ b f x = firstOrderOperatorWithPotential e γ b g x := by
  simp only [firstOrderOperatorWithPotential, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem continuousOn_firstOrderOperator (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W') (f : RealFourSpace → W) (O : Set RealFourSpace)
    (hO : IsOpen O) (he : ContinuousOn e O) (hb : ContinuousOn b O) (hf : ContDiffOn ℝ ∞ f O) :
    ContinuousOn (firstOrderOperatorWithPotential e γ b f) O := by
  unfold firstOrderOperatorWithPotential Frame.directionalDeriv Frame.basisVector
  have hdf := hf.continuousOn_fderiv_of_isOpen hO (by simp)
  refine (continuousOn_finsetSum _ fun i _ => ?_).add (hb.clm_apply hf.continuousOn)
  exact (γ i).continuous.comp_continuousOn (hdf.clm_apply (he.clm_apply continuousOn_const))

theorem firstOrderOperator_eq_of_tendstoSmoothLocally [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] [Fact TendstoSmoothLocallyProperties]
    (l : Filter ι) [l.NeBot] (V : Set RealFourSpace) (γ : Fin 4 → W →L[ℝ] W')
    (e : ι → Frame) (e' : Frame) (b : ι → RealFourSpace → W →L[ℝ] W') (b' : RealFourSpace → W →L[ℝ] W')
    (u : ι → RealFourSpace → W) (u0 : RealFourSpace → W) (h' : RealFourSpace → W')
    (hce : TendstoSmoothLocally l V e e') (hcb : TendstoSmoothLocally l V b b') (hcu : TendstoSmoothLocally l V u u0)
    (hch : TendstoSmoothLocally l V (fun n => firstOrderOperatorWithPotential (e n) γ (b n) (u n)) h') :
    ∀ x ∈ V, firstOrderOperatorWithPotential e' γ b' u0 x = h' x := by
  intro x hx
  have SC := (Fact.out : TendstoSmoothLocallyProperties)
  have t1 := ((SC ι RealFourSpace W' V _ h').1 l hch).2.2.1 x hx
  have te := ((SC ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) V e e').1 l hce).2.2.1 x hx
  have tb := ((SC ι RealFourSpace (W →L[ℝ] W') V b b').1 l hcb).2.2.1 x hx
  have hu := (SC ι RealFourSpace W V u u0).1 l hcu
  have tu := hu.2.2.1 x hx
  have tdu := ((SC ι RealFourSpace (RealFourSpace →L[ℝ] W) V _ _).1 l hu.2.1).2.2.1 x hx
  have : Tendsto (fun n => firstOrderOperatorWithPotential (e n) γ (b n) (u n) x) l (𝓝 (firstOrderOperatorWithPotential e' γ b' u0 x)) := by
    unfold firstOrderOperatorWithPotential Frame.directionalDeriv Frame.basisVector
    refine (tendsto_finsetSum _ fun i _ => ?_).add (tendsto_continuousLinearMap_apply tb tu)
    exact ((γ i).continuous.tendsto _).comp (tendsto_continuousLinearMap_apply tdu (tendsto_continuousLinearMap_apply te tendsto_const_nhds))
  exact tendsto_nhds_unique this t1

theorem exists_closedBall_subset_and_punctured_ball_subset_diff (U S : Set RealFourSpace) (hU : IsOpen U) (hS : S.Finite) (z : RealFourSpace) (hz : z ∈ U) :
    ∃ R > 0, closedBall z R ⊆ U ∧ ball z R \ {z} ⊆ U \ S := by
  have h2 : (S \ {z})ᶜ ∈ 𝓝 z := (hS.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hz) h2)
  refine ⟨ε / 2, by positivity, fun y hy => (hb ?_).1, fun y hy => ⟨(hb ?_).1, fun hyS => ?_⟩⟩
  · exact closedBall_subset_ball (by linarith) hy
  · exact ball_subset_ball (by linarith) hy.1
  · exact (hb (ball_subset_ball (by linarith) hy.1)).2 ⟨hyS, hy.2⟩

theorem integrableOn_norm_sq_ball_of_integrableOn_weighted (U V : Set RealFourSpace) (u0 : RealFourSpace → W) (μ : RealFourSpace → ℝ) (hμc : ContinuousOn μ U)
    (hμp : ∀ x ∈ U, 0 < μ x) (hu0 : ContinuousOn u0 V)
    (hint : IntegrableOn (fun y => ‖u0 y‖ ^ 2 * μ y) V) (z : RealFourSpace) (R : ℝ) (hR : 0 < R)
    (hRU : closedBall z R ⊆ U) (hP : ball z R \ {z} ⊆ V) :
    IntegrableOn (fun y => ‖u0 y‖ ^ 2) (ball z R) := by
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_closedBall z R).exists_isMinOn
    (nonempty_closedBall.2 hR.le) (hμc.mono hRU)
  have hm : 0 < μ x0 := hμp x0 (hRU hx0)
  have hmeas : MeasurableSet (ball z R \ {z}) := measurableSet_ball.diff (measurableSet_singleton z)
  have hi : IntegrableOn (fun y => ‖u0 y‖ ^ 2 * μ y / μ x0) (ball z R \ {z}) :=
    (hint.mono_set hP).div_const _
  have h1 : IntegrableOn (fun y => ‖u0 y‖ ^ 2) (ball z R \ {z}) := by
    refine hi.mono' (((hu0.mono hP).norm.pow 2).aestronglyMeasurable hmeas) ?_
    filter_upwards [ae_restrict_mem hmeas] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), le_div_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (hmin (ball_subset_closedBall hy.1)) (sq_nonneg _)
  have h2 : IntegrableOn (fun y => ‖u0 y‖ ^ 2) {z} := by
    rw [integrableOn_singleton_iff]; right; simp
  exact (h1.union h2).mono_set (by rw [sdiff_union_self]; exact subset_union_left)

end FirstOrderOperatorLimit
end MonopoleEquations
