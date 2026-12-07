import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickeningSmoothConvergence

section
variable {ι W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  {l : Filter ι} {U : Set RealFourSpace}

theorem iteratedFDeriv_congr_of_eqOn_isOpen {f f' : RealFourSpace → W} {V : Set RealFourSpace} (hV : IsOpen V) (h : EqOn f f' V) {y : RealFourSpace}
    (hy : y ∈ V) (j : ℕ) : iteratedFDeriv ℝ j f y = iteratedFDeriv ℝ j f' y := by
  have : f =ᶠ[𝓝 y] f' := Filter.eventuallyEq_of_mem (hV.mem_nhds hy) h
  exact (this.iteratedFDeriv ℝ j).eq_of_nhds

theorem exists_ball_iteratedFDeriv_sub_le {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally l U f g) {x : RealFourSpace} (hx : x ∈ U) (k : ℕ) :
    ∃ ρ > 0, ball x ρ ⊆ U ∧ ∀ ρ' ≤ ρ, ∀ ε > 0, ∀ᶠ n in l, ContDiffOn ℝ ∞ (f n) (ball x ρ') ∧
      ∀ j ≤ k, ∀ y ∈ ball x ρ', ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ ε := by
  obtain ⟨ρ, hρ, hc⟩ := h.tendsto_iteratedFDeriv x hx k
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 h.isOpen x hx
  refine ⟨min ρ r, lt_min hρ hr, (ball_subset_ball (min_le_right _ _)).trans hrV, fun ρ' h' ε hε => ?_⟩
  have hs : ball x ρ' ⊆ ball x ρ := ball_subset_ball (h'.trans (min_le_left _ _))
  exact (hc ε hε).mono fun n hn => ⟨hn.1.mono hs, fun j hj y hy => hn.2 j hj y (hs hy)⟩

theorem tendstoSmoothLocally_congr {f f' : ι → RealFourSpace → W} {g g' : RealFourSpace → W} (hs : TendstoSmoothLocally l U f g)
    (hev : ∀ᶠ n in l, EqOn (f' n) (f n) U) (hg : EqOn g' g U) : TendstoSmoothLocally l U f' g' := by
  refine ⟨hs.isOpen, hs.contDiffOn.congr hg, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hU, hc⟩ := exists_ball_iteratedFDeriv_sub_le hs hx k
  refine ⟨ρ, hρ, fun ε hε => ((hc ρ le_rfl ε hε).and hev).mono fun n hn => ?_⟩
  refine ⟨hn.1.1.congr fun y hy => hn.2 (hU hy), fun j hj y hy => ?_⟩
  rw [iteratedFDeriv_congr_of_eqOn_isOpen hs.isOpen hn.2 (hU hy) j, iteratedFDeriv_congr_of_eqOn_isOpen hs.isOpen hg (hU hy) j]
  exact hn.1.2 j hj y hy

theorem tendstoSmoothLocally_const {f : RealFourSpace → W} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    TendstoSmoothLocally l U (fun _ => f) f := by
  refine ⟨hU, hf, fun x hx k => ?_⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  exact ⟨r, hr, fun ε hε => Eventually.of_forall fun n =>
    ⟨hf.mono hrU, fun j _ y _ => by simp [hε.le]⟩⟩

theorem contDiffAt_of_contDiffOn_isOpen {f : RealFourSpace → W} {V : Set RealFourSpace} (hV : IsOpen V) (h : ContDiffOn ℝ ∞ f V) {y : RealFourSpace} (hy : y ∈ V) (j : ℕ) :
    ContDiffAt ℝ j f y := (h.contDiffAt (hV.mem_nhds hy)).of_le (by exact_mod_cast le_top)

theorem tendstoSmoothLocally_add {f f' : ι → RealFourSpace → W} {g g' : RealFourSpace → W} (hf : TendstoSmoothLocally l U f g) (hg : TendstoSmoothLocally l U f' g') :
    TendstoSmoothLocally l U (fun n x => f n x + f' n x) (fun x => g x + g' x) := by
  refine ⟨hf.isOpen, hf.contDiffOn.add hg.contDiffOn, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hU, hc⟩ := exists_ball_iteratedFDeriv_sub_le hf hx k
  obtain ⟨ρ', hρ', -, hc'⟩ := exists_ball_iteratedFDeriv_sub_le hg hx k
  refine ⟨min ρ ρ', lt_min hρ hρ', fun ε hε => ?_⟩
  filter_upwards [hc _ (min_le_left ρ ρ') (ε / 2) (by positivity),
    hc' _ (min_le_right ρ ρ') (ε / 2) (by positivity)] with n h1 h2
  refine ⟨h1.1.add h2.1, fun j hj y hy => ?_⟩
  have hyU : y ∈ U := hU (ball_subset_ball (min_le_left _ _) hy)
  rw [fun_iteratedFDeriv_add_apply (contDiffAt_of_contDiffOn_isOpen isOpen_ball h1.1 hy j) (contDiffAt_of_contDiffOn_isOpen isOpen_ball h2.1 hy j),
    fun_iteratedFDeriv_add_apply (contDiffAt_of_contDiffOn_isOpen hf.isOpen hf.contDiffOn hyU j) (contDiffAt_of_contDiffOn_isOpen hf.isOpen hg.contDiffOn hyU j),
    add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith [h1.2 j hj y hy, h2.2 j hj y hy])

theorem tendstoSmoothLocally_clm_comp (L : W →L[ℝ] W') {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hf : TendstoSmoothLocally l U f g) :
    TendstoSmoothLocally l U (fun n x => L (f n x)) (fun x => L (g x)) := by
  refine ⟨hf.isOpen, L.contDiff.comp_contDiffOn hf.contDiffOn, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hU, hc⟩ := exists_ball_iteratedFDeriv_sub_le hf hx k
  refine ⟨ρ, hρ, fun ε hε => ?_⟩
  filter_upwards [hc _ le_rfl (ε / (‖L‖ + 1)) (by positivity)] with n h1
  refine ⟨L.contDiff.comp_contDiffOn h1.1, fun j hj y hy => ?_⟩
  have e1 := L.iteratedFDeriv_comp_left (contDiffAt_of_contDiffOn_isOpen isOpen_ball h1.1 hy j) (i := j) le_rfl
  have e2 := L.iteratedFDeriv_comp_left (contDiffAt_of_contDiffOn_isOpen hf.isOpen hf.contDiffOn (hU hy) j) (i := j) le_rfl
  change ‖iteratedFDeriv ℝ j (L ∘ f n) y - iteratedFDeriv ℝ j (L ∘ g) y‖ ≤ ε
  rw [e1, e2]
  have e3 : L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (f n) y) -
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j g y) =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y) := by
    ext v; simp
  rw [e3]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  calc _ ≤ (‖L‖ + 1) * (ε / (‖L‖ + 1)) :=
        mul_le_mul (by linarith) (h1.2 j hj y hy) (norm_nonneg _) (by positivity)
    _ = ε := by field_simp

theorem tendstoSmoothLocally_sub {f f' : ι → RealFourSpace → W} {g g' : RealFourSpace → W} (hf : TendstoSmoothLocally l U f g) (hg : TendstoSmoothLocally l U f' g') :
    TendstoSmoothLocally l U (fun n x => f n x - f' n x) (fun x => g x - g' x) :=
  tendstoSmoothLocally_congr (tendstoSmoothLocally_add hf (tendstoSmoothLocally_clm_comp (-ContinuousLinearMap.id ℝ W) hg))
    (.of_forall fun n x _ => by simp [sub_eq_add_neg]) fun x _ => by simp [sub_eq_add_neg]

theorem contDiffOn_iteratedFDeriv_param (hU : IsOpen U) {F : ℝ → RealFourSpace → W}
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => F z.1 z.2) (univ ×ˢ U)) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => iteratedFDeriv ℝ j (F z.1) z.2) (univ ×ˢ U) := by
  induction j with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ RealFourSpace W).symm.contDiff.comp_contDiffOn hF
  | succ j ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    refine (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => RealFourSpace) W).symm.contDiff.comp_contDiffOn ?_
    intro z hz
    have h1 := ih.contDiffAt ((isOpen_univ.prod hU).mem_nhds hz)
    have h2 : ContDiffAt ℝ ∞ (Function.uncurry fun (w : ℝ × RealFourSpace) (y : RealFourSpace) => iteratedFDeriv ℝ j (F w.1) y)
        (z, z.2) :=
      ContDiffAt.comp (g := fun z : ℝ × RealFourSpace => iteratedFDeriv ℝ j (F z.1) z.2)
        (f := fun w : (ℝ × RealFourSpace) × RealFourSpace => (w.1.1, w.2)) (z, z.2) h1 (by fun_prop)
    exact (ContDiffAt.fderiv (m := ∞) h2 contDiffAt_snd (by simp)).contDiffWithinAt

theorem tendstoSmoothLocally_comp_tendsto (hU : IsOpen U) {F : ℝ → RealFourSpace → W}
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => F z.1 z.2) (univ ×ˢ U)) {t : ι → ℝ} {t₀ : ℝ}
    (ht : Tendsto t l (𝓝 t₀)) : TendstoSmoothLocally l U (fun n => F (t n)) (F t₀) := by
  have hs : ∀ τ, ContDiffOn ℝ ∞ (F τ) U := fun τ =>
    hF.comp (f := fun x : RealFourSpace => (τ, x)) (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩
  refine ⟨hU, hs _, fun x hx k => ?_⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x hx
  have hK : closedBall x (δ / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hδU
  refine ⟨δ / 2, by linarith, fun ε hε => ?_⟩
  have : ∀ j : ℕ, ∀ᶠ n in l, ∀ y ∈ ball x (δ / 2),
      ‖iteratedFDeriv ℝ j (F (t n)) y - iteratedFDeriv ℝ j (F t₀) y‖ ≤ ε := by
    intro j
    obtain ⟨v, hv, H⟩ := (isCompact_closedBall x (δ / 2)).mem_uniformity_of_prod
      (f := fun τ y => iteratedFDeriv ℝ j (F τ) y) (s := univ) (q := t₀)
      ((contDiffOn_iteratedFDeriv_param hU hF j).continuousOn.mono (prod_mono subset_rfl hK)) (mem_univ _)
      (dist_mem_uniformity hε)
    rw [nhdsWithin_univ] at hv
    filter_upwards [ht hv] with n hn y hy
    have := H _ hn y (ball_subset_closedBall hy)
    simp only [mem_ofPred_eq, dist_eq_norm] at this
    exact this.le
  have h2 : ∀ᶠ n in l, ∀ j ∈ Iic k, ∀ y ∈ ball x (δ / 2),
      ‖iteratedFDeriv ℝ j (F (t n)) y - iteratedFDeriv ℝ j (F t₀) y‖ ≤ ε :=
    (eventually_all_finite (finite_Iic k)).2 fun j _ => this j
  filter_upwards [h2] with n hn
  exact ⟨(hs _).mono (ball_subset_closedBall.trans hK), fun j hj => hn j hj⟩

theorem tendsto_apply_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] [FiniteDimensional ℝ W] {f : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (h : TendstoSmoothLocally l U f g) : ∀ x ∈ U, Tendsto (fun n => f n x) l (𝓝 (g x)) :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l h).2.2.1
end

section
variable {ι W W' W'' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [NormedSpace ℝ W''] [FiniteDimensional ℝ W'']
  {l : Ultrafilter ι} {U : Set RealFourSpace} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure]

theorem tendstoSmoothLocally_bilin (B : W →L[ℝ] W' →L[ℝ] W'') {f : ι → RealFourSpace → W} {g : RealFourSpace → W} {f' : ι → RealFourSpace → W'}
    {g' : RealFourSpace → W'} (hf : TendstoSmoothLocally (l : Filter ι) U f g) (hg : TendstoSmoothLocally (l : Filter ι) U f' g') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => B (f n x) (f' n x)) (fun x => B (g x) (g' x)) := by
  refine ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W'' U _ _).2.2 l hf.isOpen (fun x hx k => ?_) (fun x hx =>
    (B.continuous₂.tendsto (g x, g' x)).comp ((tendsto_apply_of_tendstoSmoothLocally hf x hx).prodMk_nhds (tendsto_apply_of_tendstoSmoothLocally hg x hx)))
  obtain ⟨ρ₁, h₁, u₁⟩ := (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l hf).1 x hx k
  obtain ⟨ρ₂, h₂, u₂⟩ := (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W' U f' g').1 l hg).1 x hx k
  refine ⟨min ρ₁ ρ₂, lt_min h₁ h₂,
    ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W' W'' (l : Filter ι) _).2.2.2.2.1 k B f f' ?_ ?_⟩
  · exact ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W (l : Filter ι) _).2.1 k k _ f u₁ le_rfl
      (.of_forall fun _ => ⟨isOpen_ball, ball_subset_ball (min_le_left _ _)⟩)
  · exact ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W' W' W' (l : Filter ι) _).2.1 k k _ f' u₂ le_rfl
      (.of_forall fun _ => ⟨isOpen_ball, ball_subset_ball (min_le_right _ _)⟩)
end

section
variable {ι W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {l : Filter ι} {U : Set RealFourSpace}
theorem tendstoSmoothLocally_cotangentTensor_of_forall {f : ι → RealFourSpace → CotangentTensor W} {g : RealFourSpace → CotangentTensor W}
    (h : ∀ a, TendstoSmoothLocally l U (fun n x => f n x a) (fun x => g x a)) : TendstoSmoothLocally l U f g := by
  let I : Fin 4 → W →L[ℝ] CotangentTensor W := fun a => piLpCLM fun j => if j = a then ContinuousLinearMap.id ℝ W else 0
  have hI : ∀ w : CotangentTensor W, w = I 0 (w 0) + I 1 (w 1) + I 2 (w 2) + I 3 (w 3) := fun w => by
    ext1 j; fin_cases j <;> simp [I]
  exact tendstoSmoothLocally_congr (tendstoSmoothLocally_add (tendstoSmoothLocally_add (tendstoSmoothLocally_add (tendstoSmoothLocally_clm_comp (I 0) (h 0)) (tendstoSmoothLocally_clm_comp (I 1) (h 1))) (tendstoSmoothLocally_clm_comp (I 2) (h 2)))
    (tendstoSmoothLocally_clm_comp (I 3) (h 3))) (.of_forall fun n x _ => hI _) fun x _ => hI _
end

variable {r s : ℕ}
theorem adjointAction_eq_mul_mul_star (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := by
  simp [InfinitesimalGaugeAlgebra.adjointAction, InfinitesimalGaugeAlgebra.mulLeftRight]
theorem ofAmbient_toAmbient (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · fin_cases k <;> simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra, imCoords, imaginaryQuaternion]
  · simp [InfinitesimalGaugeAlgebra.ofGaugeAlgebra, InfinitesimalGaugeAlgebra.toGaugeAlgebra]
theorem gaugeTransform_one (e : Frame) (A : GaugePotential r s) : gaugeTransform e (fun _ => (1 : GaugeAmbientAlgebra r s)) A = A := by
  funext x
  ext i : 1
  simp [gaugeTransform, Frame.directionalDeriv, adjointAction_eq_mul_mul_star, ofAmbient_toAmbient]

theorem tendstoSmoothLocally_gaugeTransform {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure]
    {e : ι → Frame} {e' : Frame} {h : RealFourSpace → GaugeAmbientAlgebra r s} {B : ι → GaugePotential r s} {B' : GaugePotential r s}
    (he : TendstoSmoothLocally (l : Filter ι) U e e') (hh : ContDiffOn ℝ ∞ h U) (hs : ContDiffOn ℝ ∞ (fun x => star (h x)) U)
    (hB : TendstoSmoothLocally (l : Filter ι) U B B') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => gaugeTransform (e n) h (B n)) (gaugeTransform e' h B') := by
  have hU := he.isOpen
  refine tendstoSmoothLocally_cotangentTensor_of_forall fun i => ?_
  have hBi : TendstoSmoothLocally (l : Filter ι) U (fun n x => InfinitesimalGaugeAlgebra.toGaugeAlgebra (B n x i)) (fun x => InfinitesimalGaugeAlgebra.toGaugeAlgebra (B' x i)) :=
    tendstoSmoothLocally_clm_comp (InfinitesimalGaugeAlgebra.toGaugeAlgebra ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i) hB
  have h1 := tendstoSmoothLocally_clm_comp InfinitesimalGaugeAlgebra.ofGaugeAlgebra (tendstoSmoothLocally_bilin (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s))
    (tendstoSmoothLocally_bilin (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) (tendstoSmoothLocally_const hU hh) hBi) (tendstoSmoothLocally_const hU hs))
  have hv : TendstoSmoothLocally (l : Filter ι) U (fun n x => (e n).basisVector i x) (fun x => e'.basisVector i x) :=
    tendstoSmoothLocally_clm_comp (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i (1 : ℝ))) he
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ h) U := hh.fderiv_of_isOpen hU (by simp)
  have hd := tendstoSmoothLocally_bilin (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] GaugeAmbientAlgebra r s)) (tendstoSmoothLocally_const hU hf) hv
  have h2 := tendstoSmoothLocally_clm_comp InfinitesimalGaugeAlgebra.ofGaugeAlgebra (tendstoSmoothLocally_bilin (ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra r s)) hd (tendstoSmoothLocally_const hU hs))
  exact tendstoSmoothLocally_congr (tendstoSmoothLocally_sub h1 h2) (.of_forall fun n x _ => by simp [gaugeTransform, adjointAction_eq_mul_mul_star, Frame.directionalDeriv])
    (fun x _ => by simp [gaugeTransform, adjointAction_eq_mul_mul_star, Frame.directionalDeriv])

end ThickeningSmoothConvergence
end MonopoleEquations
