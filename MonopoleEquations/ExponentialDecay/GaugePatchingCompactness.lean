import MonopoleEquations.ExponentialDecay.GaugePatchingRadialCutoff
open scoped Quaternion Topology ContDiff
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusGaugePatching
open PlanarFieldEquations

def closedAnnulus (R : ℝ) : Set ℂ := {z | R + 1 / 2 ≤ ‖z‖} ∩ {z | ‖z‖ ≤ R + 3 / 2}

theorem isCompact_closedAnnulus (R : ℝ) : IsCompact (closedAnnulus R) :=
  (isCompact_closedBall (0 : ℂ) (R + 3 / 2)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun z hz => by simpa using hz.2)

theorem exists_infinite_pairwise_close_on_closedAnnulus [Fact SmoothLocalCompactness] [Fact TendstoSmoothLocallyProperties] (R : ℝ) (h : ℕ → ℂ → GaugeAmbientAlgebra 2 2) (K : ℕ → ℝ)
    (hsm : ∀ n, ContDiffOn ℝ ∞ (h n) (closedExterior (R + 1 / 4) ∩ ball 0 (R + 7 / 4)))
    (hb : ∀ n j, IteratedFDerivBoundedOn j (K j) (h n) (closedExterior (R + 1 / 4) ∩ ball 0 (R + 7 / 4))) :
    ∃ S : Set ℕ, S.Infinite ∧ ∀ n ∈ S, ∀ m ∈ S, ∀ z ∈ closedAnnulus R, ‖h n z - h m z‖ < 1 / 4 := by
  set U : Set ℂ := {z | R + 1 / 4 < ‖z‖} ∩ ball 0 (R + 7 / 4) with hUdef
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter isOpen_ball
  have hUs : U ⊆ closedExterior (R + 1 / 4) ∩ ball 0 (R + 7 / 4) := fun z hz => ⟨show R + 1 / 4 ≤ ‖z‖ from le_of_lt hz.1, hz.2⟩
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hL : LocallyUniformContDiffBounded (l : Filter ℕ) U h := by
    intro x hx k
    obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU x hx
    refine ⟨ρ, hρ, K k, Filter.Eventually.of_forall fun n => ⟨isOpen_ball, (hsm n).mono (hρU.trans hUs),
      fun j hj y hy => hb n k j hj y (hUs (hρU hy))⟩⟩
  obtain ⟨g, hg⟩ := (Fact.out : SmoothLocalCompactness) ℕ ℂ (GaugeAmbientAlgebra 2 2) l U h hU hL
  have hKU : closedAnnulus R ⊆ U := fun z hz => ⟨show R + 1 / 4 < ‖z‖ by linarith [hz.1.out], by
    have := hz.2.out; simp only [mem_ball, dist_zero_right]; linarith⟩
  have hT := (((Fact.out : TendstoSmoothLocallyProperties) ℕ ℂ (GaugeAmbientAlgebra 2 2) U h g).1 l hg).2.2.2.1 (closedAnnulus R) hKU (isCompact_closedAnnulus R) |>.1
  rw [Metric.tendstoUniformlyOn_iff] at hT
  have hE := hT (1 / 8) (by norm_num)
  refine ⟨{n | ∀ z ∈ closedAnnulus R, dist (g z) (h n z) < 1 / 8}, ?_, ?_⟩
  · intro hfin
    exact notMem_hyperfilter_of_finite hfin hE
  · intro n hn m hm z hz
    have h1 := hn z hz
    have h2 := hm z hz
    rw [← dist_eq_norm]
    calc dist (h n z) (h m z) ≤ dist (h n z) (g z) + dist (g z) (h m z) := dist_triangle _ _ _
      _ < 1 / 8 + 1 / 8 := by rw [dist_comm] at h1; exact add_lt_add h1 h2
      _ = 1 / 4 := by norm_num

end AnnulusGaugePatching
end MonopoleEquations
