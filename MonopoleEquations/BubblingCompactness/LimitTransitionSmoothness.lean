import MonopoleEquations.BubblingCompactness.LimitBundleStatements
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitConfigurationConvergence

section
variable {ι W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] {l : Ultrafilter ι}

theorem tendstoSmoothLocally_mono {U U' : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g) (hU' : IsOpen U') (hs : U' ⊆ U) :
    TendstoSmoothLocally (l : Filter ι) U' f g :=
  ⟨hU', h.contDiffOn.mono hs, fun x hx => h.tendsto_iteratedFDeriv x (hs hx)⟩

theorem tendstoSmoothLocally_const {U : Set RealFourSpace} {g : RealFourSpace → W} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    TendstoSmoothLocally (l : Filter ι) U (fun _ => g) g := by
  refine ⟨hU, hg, fun x hx k => ?_⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hU x hx
  exact ⟨ρ, hρ, fun ε hε => Eventually.of_forall fun _ =>
    ⟨hg.mono hb, fun j _ y _ => by rw [sub_self, norm_zero]; exact hε.le⟩⟩

theorem tendstoSmoothLocally_of_locally_eventuallyEq {U : Set RealFourSpace} {f f' : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g)
    (he : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), EqOn (f' n) (f n) (ball x ρ)) :
    TendstoSmoothLocally (l : Filter ι) U f' g := by
  refine ⟨h.isOpen, h.contDiffOn, fun x hx k => ?_⟩
  obtain ⟨ρ₁, h₁, hc⟩ := h.tendsto_iteratedFDeriv x hx k
  obtain ⟨ρ₂, h₂, hq⟩ := he x hx
  refine ⟨min ρ₁ ρ₂, lt_min h₁ h₂, fun ε hε => ((hc ε hε).and hq).mono fun n hn => ?_⟩
  have hs1 : ball x (min ρ₁ ρ₂) ⊆ ball x ρ₁ := ball_subset_ball (min_le_left _ _)
  have hs2 : ball x (min ρ₁ ρ₂) ⊆ ball x ρ₂ := ball_subset_ball (min_le_right _ _)
  refine ⟨(hn.1.1.mono hs1).congr fun y hy => hn.2 (hs2 hy), fun j hj y hy => ?_⟩
  have hev : f' n =ᶠ[𝓝 y] f n :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz => hn.2 (hs2 hz)
  rw [(hev.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
  exact hn.1.2 j hj y (hs1 hy)

theorem tendstoSmoothLocally_congr_limit {U : Set RealFourSpace} {f : ι → RealFourSpace → W} {g g' : RealFourSpace → W}
    (h : TendstoSmoothLocally (l : Filter ι) U f g) (he : EqOn g' g U) : TendstoSmoothLocally (l : Filter ι) U f g' := by
  refine ⟨h.isOpen, h.contDiffOn.congr he, fun x hx k => ?_⟩
  obtain ⟨ρ₁, h₁, hc⟩ := h.tendsto_iteratedFDeriv x hx k
  obtain ⟨ρ₂, h₂, hb⟩ := Metric.isOpen_iff.1 h.isOpen x hx
  refine ⟨min ρ₁ ρ₂, lt_min h₁ h₂, fun ε hε => (hc ε hε).mono fun n hn => ?_⟩
  have hs1 : ball x (min ρ₁ ρ₂) ⊆ ball x ρ₁ := ball_subset_ball (min_le_left _ _)
  have hs2 : ball x (min ρ₁ ρ₂) ⊆ ball x ρ₂ := ball_subset_ball (min_le_right _ _)
  refine ⟨hn.1.mono hs1, fun j hj y hy => ?_⟩
  have hev : g' =ᶠ[𝓝 y] g :=
    Filter.eventually_of_mem (h.isOpen.mem_nhds (hb (hs2 hy))) fun z hz => he hz
  rw [(hev.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
  exact hn.2 j hj y (hs1 hy)

theorem tendstoSmoothLocally_comp [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundComp] {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {F : ι → RealFourSpace → W} {F' : RealFourSpace → W} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hm : MapsTo ψ U U') (h : TendstoSmoothLocally (l : Filter ι) U' F F') :
    TendstoSmoothLocally (l : Filter ι) U (fun n y => F n (ψ y)) (fun y => F' (ψ y)) := by
  refine SmoothLocalConvergenceGaugeFields.tendstoSmoothLocally_of_tendsto hU (fun x hx k => ?_) (fun y hy => SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally h (ψ y) (hm hy))
  obtain ⟨ρ', hρ', hub⟩ := SmoothLocalConvergenceGaugeFields.locallyUniformContDiffBounded_of_tendstoSmoothLocally h (ψ x) (hm hx) (k + 1)
  have hc : ContinuousAt ψ x := hψ.continuousOn.continuousAt (hU.mem_nhds hx)
  obtain ⟨δ, hδ, hδψ⟩ := Metric.continuousAt_iff.1 hc ρ' hρ'
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  have hρ : 0 < min δ (ε / 2) := lt_min hδ (by linarith)
  have hK : closedBall x (min δ (ε / 2)) ⊆ U :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by linarith))).trans hεU
  have hB : ball x (min δ (ε / 2)) ⊆ U := ball_subset_closedBall.trans hK
  have hd : UniformContDiffBound (l : Filter ι) (fun _ => ball x (min δ (ε / 2))) k (fun _ => fderiv ℝ ψ) :=
    ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) (l : Filter ι) (fun _ => ball x (min δ (ε / 2))) k
      (fun _ => ψ)).2.2 U (closedBall x (min δ (ε / 2))) (fderiv ℝ ψ) hU (isCompact_closedBall _ _) hK
      (hψ.fderiv_of_isOpen hU (by simp))
      (Eventually.of_forall fun _ => ⟨isOpen_ball, ball_subset_closedBall⟩)
  have h1 := ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace RealFourSpace W (l : Filter ι) (fun _ => ball x (min δ (ε / 2))) k
      (fun _ => ψ)).1 (fun _ => ball (ψ x) ρ') F hd
      (Eventually.of_forall fun _ => ⟨hψ.mono hB, fun y hy =>
        mem_ball.2 (hδψ (lt_of_lt_of_le (mem_ball.1 hy) (min_le_left _ _)))⟩) hub
  exact ⟨_, hρ, UniformContDiffBound.mono h1 (Nat.le_succ k) (Eventually.of_forall fun _ => ⟨isOpen_ball, subset_rfl⟩)⟩

theorem tendstoSmoothLocally_clm_apply_comp [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {L : RealFourSpace → (W →L[ℝ] W')} {F : ι → RealFourSpace → W} {F' : RealFourSpace → W} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ ∞ ψ U) (hm : MapsTo ψ U U') (hL : ContDiffOn ℝ ∞ L U)
    (h : TendstoSmoothLocally (l : Filter ι) U' F F') :
    TendstoSmoothLocally (l : Filter ι) U (fun n y => L y (F n (ψ y))) (fun y => L y (F' (ψ y))) :=
  ((tendstoSmoothLocally_const hU hL).bilinear (ContinuousLinearMap.id ℝ (W →L[ℝ] W'))
    (tendstoSmoothLocally_comp hU hψ hm h)).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)
end

section
variable {r s : ℕ}

theorem mem_unitary_spinGaugeMonoid_iff {k : SpinGaugeMonoid r s} : k ∈ unitary (SpinGaugeMonoid r s) ↔
    k.1 ∈ unitary ℍ ∧ k.2.1 ∈ unitary ℍ ∧ k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  simp only [Unitary.mem_iff, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_star,
    Prod.snd_star, Prod.fst_one, Prod.snd_one]
  tauto

theorem isIneffectiveCentral_mul_comm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {z : SpinGaugeMonoid r s} (hz : P.IsIneffectiveCentral z) (g : GaugeAmbientAlgebra r s) : z.2.2 * g = g * z.2.2 := by
  have := congrArg (fun t : SpinGaugeMonoid r s => t.2.2) (hz.2.1 (1, 1, g))
  simpa using this

theorem mul_mul_star_mul_eq_of_central {R : Type} [Monoid R] [StarMul R] {z k1 k2 k3 a b c : R}
    (hz : ∀ a, z * a = a * z) (hb : b ∈ unitary R) (hk : k1 * k2 = z * k3) :
    a * k1 * star b * (b * k2 * c) = z * (a * k3 * c) := by
  calc a * k1 * star b * (b * k2 * c) = a * (k1 * (star b * b) * k2) * c := by
        simp only [mul_assoc]
    _ = a * z * k3 * c := by rw [Unitary.star_mul_self_of_mem hb, mul_one, hk, ← mul_assoc a]
    _ = z * (a * k3 * c) := by rw [← hz a]; simp only [mul_assoc]

theorem gaugeTransform_congr {e : Frame} {g g' : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {V : Set RealFourSpace}
    (hV : IsOpen V) (h : EqOn g g' V) (hA : EqOn A A' V) :
    EqOn (gaugeTransform e g A) (gaugeTransform e g' A') V := by
  intro y hy
  have hf : fderiv ℝ g y = fderiv ℝ g' y :=
    (Filter.eventuallyEq_of_mem (hV.mem_nhds hy) h).fderiv_eq
  simp only [gaugeTransform, Frame.directionalDeriv, hf, h hy, hA hy]
end

section
variable {A W : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
  {κ : Type} [Fintype κ]

theorem contDiffOn_piLpCLM {f : E → κ → (A →L[ℝ] W)} (hf : ∀ j, ContDiffOn ℝ ∞ (fun y => f y j) U) :
    ContDiffOn ℝ ∞ (fun y => piLpCLM (f y)) U := by
  classical
  have : (fun y => piLpCLM (f y)) = fun y => ∑ j, ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : κ => W)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℝ (fun _ : κ => W) j) ∘L f y j := by
    funext y; ext a k
    simp [piLpCLM, Pi.single_apply]
  rw [this]
  exact ContDiffOn.sum fun j _ => contDiffOn_const.clm_comp (hf j)
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {U : Set RealFourSpace}

theorem contDiffOn_cotangentTensorMap {O : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace} {κ : RealFourSpace → W →L[ℝ] W'}
    (hO : ContDiffOn ℝ ∞ O U) (hκ : ContDiffOn ℝ ∞ κ U) :
    ContDiffOn ℝ ∞ (fun x => pullbackTensorMap (O x) (κ x)) U := by
  unfold pullbackTensorMap
  apply contDiffOn_piLpCLM
  intro i
  refine ContDiffOn.sum fun j _ => ?_
  exact ContDiffOn.smul ((contDiffOn_piLp 2).mp (hO.clm_apply contDiffOn_const) j)
    (hκ.clm_comp contDiffOn_const)

theorem quaternion_inner_eq_sum_mul (a b : ℍ) : ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [Quaternion.inner_def]; simp [Quaternion.re_mul]

theorem quaternionCoords_eq_inner (x : ℍ) (m : Fin 4) : quaternionCoords x m = ⟪quaternionBasis m, x⟫ := by
  rw [quaternion_inner_eq_sum_mul]; fin_cases m <;> simp [quaternionCoords, quaternionBasis, quaternionMk]

def quaternionStarCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c x => by ext <;> simp }

theorem contDiff_leftRightMulCLM : ContDiff ℝ ∞ (fun pq : ℍ × ℍ => leftRightMulCLM pq.1 pq.2) := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_piLp]
  intro m
  have e : (fun pq : ℍ × ℍ => leftRightMulCLM pq.1 pq.2 v m) =
      fun pq => ∑ n, ⟪quaternionBasis m, pq.1 * quaternionBasis n * star pq.2⟫ * v n := by
    funext pq
    simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords_eq_inner]
  rw [e]
  refine ContDiff.sum fun n _ => ContDiff.mul ?_ contDiff_const
  refine (innerSL ℝ (quaternionBasis m)).contDiff.comp ?_
  exact (contDiff_fst.mul contDiff_const).mul (quaternionStarCLM.contDiff.comp contDiff_snd)

theorem contDiffOn_frameChange {r s : ℕ} {k : RealFourSpace → SpinGaugeMonoid r s} (hk : ContDiffOn ℝ ∞ k U) :
    ContDiffOn ℝ ∞ (SpinGaugeMonoid.frameChange k) U := by
  have a1 : ContDiffOn ℝ ∞ (fun x => (k x).1) U := hk.fst
  have a2 : ContDiffOn ℝ ∞ (fun x => (k x).2.1) U := hk.snd.fst
  have h1 : ContDiffOn ℝ ∞ (fun x => ((quaternionStarCLM (k x).1, quaternionStarCLM (k x).2.1) : ℍ × ℍ)) U :=
    (quaternionStarCLM.contDiff.comp_contDiffOn a1).prodMk (quaternionStarCLM.contDiff.comp_contDiffOn a2)
  have h2 := contDiff_leftRightMulCLM.comp_contDiffOn h1
  exact h2

theorem contDiffOn_gaugePart {r s : ℕ} {k : RealFourSpace → SpinGaugeMonoid r s} (hk : ContDiffOn ℝ ∞ k U) :
    ContDiffOn ℝ ∞ (SpinGaugeMonoid.gaugePart k) U := hk.snd.snd
end

def gaugeAlgebraStarCLM (r s : ℕ) : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change star (c • a.1 i) = c • star (a.1 i)
        ext <;> simp
      · change star (c • a.2 i) = c • star (a.2 i)
        apply Complex.ext <;> simp }

theorem contDiffOn_star {r s : ℕ} {U : Set RealFourSpace} {f : RealFourSpace → GaugeAmbientAlgebra r s} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun x => star (f x)) U := (gaugeAlgebraStarCLM r s).contDiff.comp_contDiffOn hf

theorem isSmoothOn_mono {e : Frame} {U V : Set RealFourSpace} (h : e.IsSmoothOn U) (hV : IsOpen V) (hs : V ⊆ U) :
    e.IsSmoothOn V := ⟨hV, h.contDiffOn.mono hs, fun x hx => h.isInvertible x (hs hx)⟩

theorem eqOn_of_eqOn_diff_finite {W : Type} [TopologicalSpace W] [T2Space W] {U Z : Set RealFourSpace} {f f' : RealFourSpace → W}
    (hU : IsOpen U) (hZ : Z.Finite) (hf : ContinuousOn f U) (hf' : ContinuousOn f' U)
    (h : EqOn f f' (U \ Z)) : EqOn f f' U := by
  have hd : Dense Zᶜ := hZ.countable.dense_compl ℝ
  have hcl : U ⊆ closure (U ∩ Zᶜ) := hd.open_subset_closure_inter hU
  exact h.of_subset_closure hf hf' diff_subset (by simpa [diff_eq_compl_inter, inter_comm] using hcl)

end LimitConfigurationConvergence
end MonopoleEquations
