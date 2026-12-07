import MonopoleEquations.BubblingCompactness.ConcentrationCompactnessStatements
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

namespace LocalBoundsRestriction
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}

theorem eventuallySmoothLocally_mono {l : Filter ι} {D : ι → LocalConfiguration r s V} {U U' : Set RealFourSpace} (h : EventuallySmoothLocally l D U)
    (hs : U' ⊆ U) : EventuallySmoothLocally l D U' := fun x hx => h x (hs hx)

theorem eventuallyJetBoundedLocally_mono {P : QuaternionicRepresentation r s V} {l : Filter ι} {D : ι → LocalConfiguration r s V} {U U' : Set RealFourSpace}
    (h : EventuallyJetBoundedLocally P l D U) (hs : U' ⊆ U) : EventuallyJetBoundedLocally P l D U' := fun x hx => h x (hs hx)

theorem frame_isSmoothOn_ball {e : Frame} {U : Set RealFourSpace} (h : e.IsSmoothOn U) {x : RealFourSpace} {ρ : ℝ}
    (hs : ball x ρ ⊆ U) : e.IsSmoothOn (ball x ρ) :=
  ⟨isOpen_ball, h.contDiffOn.mono hs, fun y hy => h.isInvertible y (hs hy)⟩

end LocalBoundsRestriction

open LocalBoundsRestriction

theorem jetNormSqLimitExists [Fact StarConvexGaugeLimitExists] [Fact GaugeInvariantsConverge] [Fact SmoothLocalCompactness] [Fact TendstoSmoothLocallyProperties] :
    JetNormSqLimitExists := by
  intro r s V _ _ _ P τ hP ι l D U e' he' hok hse hjet
  have hUo : IsOpen U := hse.isOpen
  have hbd : ∀ k, LocallyUniformContDiffBounded (l : Filter ι) U (fun n => (D n).jetNormSq P k) := by
    intro k x hx m
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hUo x hx
    have hs1 : TendstoSmoothLocally (l : Filter ι) (ball x ρ) (fun n => (D n).frame) e' :=
      (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace (RealFourSpace →L[ℝ] RealFourSpace) U (fun n => (D n).frame) e').1 l hse).2.2.2.2 _ hsub
        isOpen_ball
    obtain ⟨g, A', Φ', hG, -⟩ := (Fact.out : StarConvexGaugeLimitExists) r s V P τ hP ι l D (ball x ρ) x e'
      (frame_isSmoothOn_ball he' hsub) ((convex_ball x ρ).starConvex (mem_ball_self hρ))
      (eventuallySmoothLocally_mono hok hsub) hs1 (eventuallyJetBoundedLocally_mono hjet hsub)
    have hc := ((Fact.out : GaugeInvariantsConverge) r s V P τ hP ι l D g _ hG).2.2.2.2.1 k
    exact (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace ℝ (ball x ρ) _ _).1 l hc).1 x (mem_ball_self hρ) m
  choose j' hj' using fun k =>
    (Fact.out : SmoothLocalCompactness) ι RealFourSpace ℝ l U (fun n => (D n).jetNormSq P k) hUo (hbd k)
  exact ⟨j', hj'⟩

instance instFactJetNormSqLimitExists
    [Fact StarConvexGaugeLimitExists] [Fact GaugeInvariantsConverge] [Fact SmoothLocalCompactness] [Fact TendstoSmoothLocallyProperties] : Fact JetNormSqLimitExists :=
  ⟨jetNormSqLimitExists⟩

end MonopoleEquations
