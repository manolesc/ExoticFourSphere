import MonopoleEquations.NeckSplicingLimits.ResolutionEnergyNeckBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeResolution
variable {r s : ℕ} {ι : Type}

def ResolvesAtomInNormalForm (l : Filter ι) (e : ι → Frame) (A : ι → GaugePotential r s) (j : ι → ℕ → RealFourSpace → ℝ) (x₀ : RealFourSpace) (a : EnergyAtom ι)
    (v : BubbleNode ι r s) : Prop :=
  IsConcentratingEnergyAtomAt l e A x₀ a ∧ ResolvesAtom l e A j x₀ a v ∧ v.rotation.2 = 1 ∧ (0 < v.limitConnection.energy → v.limitConnection.IsCentred) ∧
    (v.limitConnection.energy = 0 → 0 ∈ v.bubblePoints ∧ EuclideanSpace.single 0 1 ∈ v.bubblePoints)

theorem exists_forest_resolvesAtomInNormalForm [Fact ExistsFiniteForestResolution] [Fact ExistsNormalFormResolvingNode] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary)
    (l : Ultrafilter ι) (Q : Type) [Fintype Q]
    (C : Q → ℕ → ℝ → ℝ) (K : Q → ℕ → ℝ) (e : Q → ι → Frame) (A : Q → ι → GaugePotential r s)
    (j : Q → ι → ℕ → RealFourSpace → ℝ) (x₀ : Q → RealFourSpace) (R : Q → ℝ) (e' : Q → Frame)
    (hL : ∀ q, ControlledFamilyOnBall (l : Filter ι) (C q) (K q) (e q) (A q) (j q) (x₀ q) (R q) (e' q))
    (a₀ : Q → EnergyAtom ι) (h0 : ∀ q, IsConcentratingEnergyAtomAt (l : Filter ι) (e q) (A q) (x₀ q) (a₀ q)) :
    ∃ (n : ℕ) (par : Fin n → Option (Fin n)) (rt : Fin n → Q) (att : Fin n → RealFourSpace)
      (nd : Fin n → Q × BubbleNode ι r s),
      (∀ v u, par v = some u → u < v ∧ (nd v).1 = (nd u).1 ∧ att v ∈ (nd u).2.bubblePoints ∧
        ResolvesAtomInNormalForm (l : Filter ι) (e (nd u).1) (A (nd u).1) (j (nd u).1) (x₀ (nd u).1)
          ((nd u).2.childAtom (e (nd u).1) (att v)) (nd v).2) ∧
      (∀ v, par v = none → (nd v).1 = rt v ∧
        ResolvesAtomInNormalForm (l : Filter ι) (e (rt v)) (A (rt v)) (j (rt v)) (x₀ (rt v)) (a₀ (rt v)) (nd v).2) ∧
      (∀ q, ∃! v, par v = none ∧ rt v = q) ∧
      ∀ u, ∀ y ∈ (nd u).2.bubblePoints, ∃! v, par v = some u ∧ att v = y := by
  have hres : ∀ q a, IsConcentratingEnergyAtomAt (l : Filter ι) (e q) (A q) (x₀ q) a → ∃ v : BubbleNode ι r s,
      ResolvesAtomInNormalForm (l : Filter ι) (e q) (A q) (j q) (x₀ q) a v ∧
      ∀ w ∈ v.bubblePoints, IsConcentratingEnergyAtomAt (l : Filter ι) (e q) (A q) (x₀ q) (v.childAtom (e q) w) := by
    intro q a ha
    obtain ⟨v, h1, h2, h3, h4, h5⟩ := (Fact.out : ExistsNormalFormResolvingNode) r s V P 0 hP ι l (C q) (K q) (e q) (A q)
      (j q) (x₀ q) (R q) (e' q) (hL q) a ha
    exact ⟨v, ⟨ha, h1, h2, h3, h4⟩, h5⟩
  obtain ⟨n, par, rt, att, nd, h1, h2, h3, h4⟩ := (Fact.out : ExistsFiniteForestResolution) (Q × EnergyAtom ι) (Q × BubbleNode ι r s)
    (fun a => a.2.charge) (fun a => IsConcentratingEnergyAtomAt (l : Filter ι) (e a.1) (A a.1) (x₀ a.1) a.2) (fun v => v.2.bubblePoints)
    (fun v w => (v.1, v.2.childAtom (e v.1) w))
    (fun a v => v.1 = a.1 ∧ ResolvesAtomInNormalForm (l : Filter ι) (e a.1) (A a.1) (j a.1) (x₀ a.1) a.2 v.2)
    (by
      rintro ⟨q, a⟩ ha
      obtain ⟨v, hv, hw⟩ := hres q a ha
      exact ⟨(q, v), ⟨rfl, hv⟩, fun w hw' => ⟨hw w hw', (hv.2.1.charge_pos_and_lt w hw').2⟩⟩)
    Q (fun q => (q, a₀ q)) h0
  refine ⟨n, par, rt, att, nd, fun v u h => ?_, fun v h => h2 v h, h3, h4⟩
  obtain ⟨a, b, c, d1, d2⟩ := h1 v u h
  exact ⟨a, d1, c, d2⟩

end BubbleTreeResolution
end MonopoleEquations
