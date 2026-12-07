import FourManifoldQuotient.CellHolonomy.FiveTupleWords

open Set unitInterval

namespace FourManifoldQuotient

def pantsTube (ρ : ℂ → ℝ) : Set (ℂ × Circle × ℝ) :=
  {p | p.1 ≠ 1 ∧ p.1 ≠ -1 ∧ 0 < p.2.2 ∧ p.2.2 < ρ p.1}

variable {G : Type} [Group G]

noncomputable def lowerIntervalCorrection (α β : G) (w : ℂ) : G :=
  if w.im < 0 then 1 else if w.re < -1 then α⁻¹ else if w.re < 1 then 1 else β

noncomputable def angleTurns (θ : C(I, ℝ)) : ℤ := ⌊θ 1 / (2 * Real.pi)⌋ - ⌊θ 0 / (2 * Real.pi)⌋

structure IsPantsTable {ρ : ℂ → ℝ} (K : Holonomy ↥(pantsTube ρ) G) (α β μ : G) : Prop where
  commute_angleLoop_loopMinusOne : Commute μ α
  commute_angleLoop_loopOne : Commute μ β
  holonomy_eq_of_upperHalfPlane : ∀ ⦃p q : ↥(pantsTube ρ)⦄ (γ : Path p q) (θ : C(I, ℝ)),
    (∀ t, Circle.exp (θ t) = (γ t).1.2.1) → (∀ t, 0 ≤ (γ t).1.1.im) → K.toFun γ = μ ^ angleTurns θ
  holonomy_eq_of_lowerHalfPlane : ∀ ⦃p q : ↥(pantsTube ρ)⦄ (γ : Path p q) (θ : C(I, ℝ)),
    (∀ t, Circle.exp (θ t) = (γ t).1.2.1) → (∀ t, (γ t).1.1.im ≤ 0) →
    K.toFun γ = (lowerIntervalCorrection α β p.1.1)⁻¹ * lowerIntervalCorrection α β q.1.1 * μ ^ angleTurns θ
  holonomy_mem_closure : ∀ ⦃p q : ↥(pantsTube ρ)⦄ (γ : Path p q), K.toFun γ ∈ Subgroup.closure {α, β, μ}

def HasPantsTableGauge : Prop :=
  ∀ (ρ : ℂ → ℝ), ContinuousOn ρ {w | w ≠ 1 ∧ w ≠ -1} → (∀ w, w ≠ 1 → w ≠ -1 → 0 < ρ w) →
    ∀ (G : Type) [Group G] (K : Holonomy ↥(pantsTube ρ) G) (p₀ : ↥(pantsTube ρ)),
      ∃ (g : ↥(pantsTube ρ) → G) (α β μ : G), g p₀ = 1 ∧ IsPantsTable (K.gaugeTransform g) α β μ ∧
        ∀ S : Subgroup G, (∀ ⦃p q⦄ (γ : Path p q), K.toFun γ ∈ S) → ∀ p, g p ∈ S

noncomputable def verticalTubeRadius (w : ℂ) : ℝ := 1 / (‖w‖ + 1)
noncomputable def horizontalTubeRadius (w : ℂ) : ℝ := min 1 (min ‖w - 1‖ ‖w + 1‖)

def HasFacePantsTable (ρ : ℂ → ℝ) (F : ℂ × Circle × ℝ → ℂ × ℂ) (α β μ : List ℤ) : Prop :=
  ∃ f : C(↥(pantsTube ρ), ↥arrangementComplement), (∀ p, (f p).1 = F p.1) ∧
    ∀ (G : Type) [Group G] (H : Holonomy ↥arrangementComplement G) (v : FiveTuple G), IsStandardGauge H v →
      ∃ g : ↥(pantsTube ρ) → G, (∀ p, g p ∈ v.vertexSubgroup) ∧
        IsPantsTable ((H.comap f).gaugeTransform g) (v.evalWord α) (v.evalWord β) (v.evalWord μ)

def PantsTableFaceOneFive : Prop :=
  HasFacePantsTable verticalTubeRadius (fun p => (p.2.2 * p.2.1, 1 + p.2.2 * p.2.1 * p.1)) [2] [-2, 3, -1, -4, -3] [3]

def PantsTableFaceTwoFive : Prop :=
  HasFacePantsTable verticalTubeRadius (fun p => (p.2.2 * p.2.1, -1 + p.2.2 * p.2.1 * p.1))
    [4, 5, 2, 4, -2, -5, -4, -1, -4, -3, -2, -5, -4] [4, 5, 2] [4]

def PantsTableFaceFourFive : Prop :=
  HasFacePantsTable verticalTubeRadius (fun p => (p.2.1 / p.2.2, p.1 - p.2.1 / p.2.2)) [-1, -5, -4, -3, -2] [2] [3, 4, 5]

def PantsTableFaceThreeFive : Prop :=
  HasFacePantsTable verticalTubeRadius (fun p => (p.2.1 / p.2.2, p.1 + p.2.1 / p.2.2)) [4, 5, 2] [-2, -5, -4, 5, -1] [-5]

def PantsTableFaceOneFour : Prop :=
  HasFacePantsTable horizontalTubeRadius (fun p => ((p.1 + 1) / 2, -1 + (p.1 + 1) / 2 + p.2.2 * p.2.1))
    [4, -2, -5, -4] [5, 2, -5] [4, 5, 2]

def PantsTableFaceTwoFour : Prop :=
  HasFacePantsTable horizontalTubeRadius (fun p => ((p.1 - 1) / 2, 1 + (p.1 - 1) / 2 + p.2.2 * p.2.1))
    [-1, -2, -5, -4, -3] [2, 1, 3, 4] [-1, -4, -2]

end FourManifoldQuotient
