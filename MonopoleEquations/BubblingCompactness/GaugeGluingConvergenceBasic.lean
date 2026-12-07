import MonopoleEquations.BubblingCompactness.ConcentrationCompactnessStatements
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeGluingOnRefinement
open SmoothLocalConvergenceGaugeFields

section
variable {ι W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
  {l : Ultrafilter ι} [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem exists_closedBall_subset_of_isOpen {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) :
    ∃ ε > 0, closedBall x ε ⊆ U := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hU x hx
  exact ⟨ε / 2, by positivity, (closedBall_subset_ball (by linarith)).trans h⟩

theorem uniformContDiffBound_const {U : Set RealFourSpace} (hU : IsOpen U) {φ : RealFourSpace → W} (hφ : ContDiffOn ℝ ∞ φ U) {x : RealFourSpace} {ε : ℝ}
    (hε : closedBall x ε ⊆ U) (k : ℕ) : UniformContDiffBound (l : Filter ι) (fun _ => ball x ε) k (fun _ => φ) :=
  ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace W W (l : Filter ι) (fun _ => ball x ε) k (fun _ _ => (0 : W))).2.2 U
    (closedBall x ε) φ hU (isCompact_closedBall _ _) hε hφ
    (Eventually.of_forall fun _ => ⟨isOpen_ball, ball_subset_closedBall⟩)

theorem tendstoSmoothLocally_const {U : Set RealFourSpace} (hU : IsOpen U) {φ : RealFourSpace → W} (hφ : ContDiffOn ℝ ∞ φ U) :
    TendstoSmoothLocally (l : Filter ι) U (fun _ => φ) φ := by
  refine tendstoSmoothLocally_of_tendsto hU (fun x hx k => ?_) (fun _ _ => tendsto_const_nhds)
  obtain ⟨ε, hε, h⟩ := exists_closedBall_subset_of_isOpen hU hx
  exact ⟨ε, hε, uniformContDiffBound_const hU hφ h k⟩

theorem tendstoSmoothLocally_mono_of_isOpen {U U' : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally (l : Filter ι) U f g)
    (hU' : U' ⊆ U) (ho : IsOpen U') : TendstoSmoothLocally (l : Filter ι) U' f g :=
  ((((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l h).2.2.2.2) U' hU' ho

theorem tendstoSmoothLocally_comp {U U' : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U' f g)
    (hU : IsOpen U) {ψ : RealFourSpace → RealFourSpace} (hψ : ContDiffOn ℝ ∞ ψ U) (hm : MapsTo ψ U U') :
    TendstoSmoothLocally (l : Filter ι) U (fun n x => f n (ψ x)) (fun x => g (ψ x)) := by
  refine tendstoSmoothLocally_of_tendsto hU (fun x hx k => ?_) (fun x hx => tendsto_of_tendstoSmoothLocally hf (ψ x) (hm hx))
  obtain ⟨ε, hε, hεU⟩ := exists_closedBall_subset_of_isOpen hU hx
  have hK : IsCompact (ψ '' closedBall x ε) :=
    (isCompact_closedBall x ε).image_of_continuousOn (hψ.continuousOn.mono hεU)
  have hKU : ψ '' closedBall x ε ⊆ U' := by
    rintro _ ⟨y, hy, rfl⟩; exact hm (hεU hy)
  obtain ⟨O, hO, hKO, hub⟩ := ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U' f g).2.1 l (locallyUniformContDiffBounded_of_tendstoSmoothLocally hf) _ hKU hK (k + 1)
  have hdψ : ContDiffOn ℝ ∞ (fderiv ℝ ψ) U := hψ.fderiv_of_isOpen hU (by simp)
  have h1 : UniformContDiffBound (l : Filter ι) (fun _ => ball x ε) k (fun _ => fderiv ℝ ψ) := uniformContDiffBound_const hU hdψ hεU k
  have h2 := ((Fact.out : UniformContDiffBoundComp) ι RealFourSpace RealFourSpace W (l : Filter ι) (fun _ => ball x ε) k (fun _ => ψ)).1
    (fun _ => O) (fun n => f n) h1
    (Eventually.of_forall fun _ => ⟨hψ.mono (ball_subset_closedBall.trans hεU),
      fun y hy => hKO ⟨y, ball_subset_closedBall hy, rfl⟩⟩) hub
  exact ⟨ε, hε, ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W (l : Filter ι) (fun _ => ball x ε)).2.1 (k + 1) k _ _ h2
    (Nat.le_succ k) (Eventually.of_forall fun _ => ⟨isOpen_ball, subset_rfl⟩)⟩

theorem tendstoSmoothLocally_congr_eventually {U : Set RealFourSpace} {f f' : ι → RealFourSpace → W} {g : RealFourSpace → W} (hf : TendstoSmoothLocally (l : Filter ι) U f g)
    (he : ∀ᶠ n in (l : Filter ι), EqOn (f' n) (f n) U) : TendstoSmoothLocally (l : Filter ι) U f' g := by
  refine tendstoSmoothLocally_of_tendsto hf.isOpen (fun x hx k => ?_) (fun x hx =>
    (tendsto_of_tendstoSmoothLocally hf x hx).congr' (he.mono fun n hn => (hn hx).symm))
  obtain ⟨ρ, hρ, hu⟩ := locallyUniformContDiffBounded_of_tendstoSmoothLocally hf x hx k
  obtain ⟨ε, hε, hεU⟩ := exists_closedBall_subset_of_isOpen hf.isOpen hx
  have hu' := uniformContDiffBound_ball_mono_fin_four hu (min_le_left ρ ε)
  refine ⟨min ρ ε, lt_min hρ hε, ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W (l : Filter ι) _).1 k f f' hu'
    (he.mono fun n hn y hy => hn (hεU (ball_subset_closedBall
      (ball_subset_ball (min_le_right ρ ε) hy))))⟩

theorem locallyUniformContDiffBounded_of_forall_tendstoSmoothLocally {U : Set RealFourSpace} {f : ι → RealFourSpace → W}
    (h : ∀ x ∈ U, ∃ U₀ : Set RealFourSpace, x ∈ U₀ ∧ ∃ g, TendstoSmoothLocally (l : Filter ι) U₀ f g) :
    LocallyUniformContDiffBounded (l : Filter ι) U f := by
  intro x hx k
  obtain ⟨U₀, hx0, g, hg⟩ := h x hx
  exact locallyUniformContDiffBounded_of_tendstoSmoothLocally hg x hx0 k
end

section
variable {R : Type} [Monoid R] [StarMul R]

theorem star_mul_mul_cancel_of_mem_unitary {K : R} (h : K ∈ unitary R) (x : R) : star K * (K * x) = x := by
  rw [← mul_assoc, Unitary.star_mul_self_of_mem h, one_mul]
theorem mul_mul_star_cancel_of_mem_unitary {K : R} (h : K ∈ unitary R) (x : R) : x * K * star K = x := by
  rw [mul_assoc, Unitary.mul_star_self_of_mem h, mul_one]
theorem mul_star_mul_cancel_of_mem_unitary {K : R} (h : K ∈ unitary R) (x : R) : x * star K * K = x := by
  rw [mul_assoc, Unitary.star_mul_self_of_mem h, mul_one]

theorem star_mul_comm_of_central {z : R} (hz : ∀ y, z * y = y * z) (y : R) : star z * y = y * star z := by
  have := congrArg star (hz (star y))
  simpa [star_mul] using this.symm

theorem unitary_conj_mul_eq_mul_conj {Ka Kb Kab Kaj L v v' z1 z2 : R} (hKa : Ka ∈ unitary R) (hKb : Kb ∈ unitary R)
    (hz2 : z2 ∈ unitary R) (hz1c : ∀ y, z1 * y = y * z1) (hz2c : ∀ y, z2 * y = y * z2)
    (c1 : Kab * Kb = z1 * Kaj) (c2 : Ka * L = z2 * Kaj) (cv : v * L = L * v') :
    Ka * v * star Ka * Kab = Kab * (Kb * v' * star Kb) := by
  set c := z1 * star z2 with hc
  have hcc : ∀ y, c * y = y * c := fun y => by
    rw [hc, mul_assoc, star_mul_comm_of_central hz2c, ← mul_assoc, hz1c, mul_assoc]
  have hKaj : Kaj = star z2 * (Ka * L) := by rw [c2, star_mul_mul_cancel_of_mem_unitary hz2]
  have hKab : Kab = c * (Ka * L * star Kb) := by
    calc Kab = Kab * Kb * star Kb := (mul_mul_star_cancel_of_mem_unitary hKb _).symm
      _ = c * (Ka * L * star Kb) := by rw [c1, hKaj, hc]; simp only [mul_assoc]
  have hL : Ka * v * star Ka * (c * (Ka * L * star Kb)) = c * (Ka * (L * v') * star Kb) := by
    rw [← mul_assoc, ← hcc, mul_assoc c]; congr 1
    simp only [mul_assoc, star_mul_mul_cancel_of_mem_unitary hKa]; rw [← mul_assoc v, cv]; simp only [mul_assoc]
  rw [hKab, hL]; simp only [mul_assoc, star_mul_mul_cancel_of_mem_unitary hKb]
end

end GaugeGluingOnRefinement
end MonopoleEquations
