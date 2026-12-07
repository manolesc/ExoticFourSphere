import FourManifoldQuotient.CellHolonomy.Holonomy
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Set

namespace FourManifoldQuotient

def arrangementForm (i : Fin 5) (p : ℂ × ℂ) : ℂ :=
  ![p.1, p.2 + 1 + p.1, p.2 + 1 - p.1, p.2 - 1 + p.1, p.2 - 1 - p.1] i

def arrangementComplement : Set (ℂ × ℂ) := {p | ∀ i, arrangementForm i p ≠ 0}

def chamberSignVector : Fin 12 → Fin 5 → ℤ :=
  ![![1,1,1,1,1], ![1,1,1,1,-1], ![1,1,1,-1,-1], ![1,1,-1,1,-1], ![1,1,-1,-1,-1],
    ![1,-1,-1,-1,-1], ![-1,1,1,1,1], ![-1,1,1,-1,1], ![-1,1,1,-1,-1], ![-1,-1,1,-1,1],
    ![-1,-1,1,-1,-1], ![-1,-1,-1,-1,-1]]

def doubledChamberPoint : Fin 12 → ℤ × ℤ :=
  ![(1,4), (1,2), (1,0), (3,0), (1,-2), (1,-4), (-1,4), (-2,1), (-1,0), (-3,0), (-2,-1), (-1,-4)]

def imaginaryDirectionSign : Fin 6 → Fin 5 → ℤ :=
  ![![1,1,-1,1,-1], ![1,1,1,1,1], ![-1,1,1,1,1], ![-1,-1,1,-1,1], ![-1,-1,-1,-1,-1],
    ![1,-1,-1,-1,-1]]

def imaginaryDirectionVector : Fin 6 → ℤ × ℤ := ![(1,0), (1,2), (-1,2), (-1,0), (-1,-2), (1,-2)]

def chamberSlitSet (C : Fin 12) : Set ↥arrangementComplement := {p | ∀ i, (chamberSignVector C i : ℂ) * arrangementForm i p.1 ∈ Complex.slitPlane}

def imaginaryDirectionTube (D : Fin 6) : Set ↥arrangementComplement := {p | ∀ i, 0 < (imaginaryDirectionSign D i : ℝ) * (arrangementForm i p.1).im}

def SatisfiesChamberDirectionRelations {G : Type} [Group G] (e : Fin 12 → Fin 6 → G) : Prop :=
  ∀ C C' D D', (∀ i, chamberSignVector C i ≠ chamberSignVector C' i → imaginaryDirectionSign D i = imaginaryDirectionSign D' i) →
    (e C D)⁻¹ * e C D' = (e C' D)⁻¹ * e C' D'

def HasChamberDirectionHolonomyGauge : Prop :=
  PathConnectedSpace ↥arrangementComplement ∧ ∀ (G : Type) [Group G] (H : Holonomy ↥arrangementComplement G),
    ∃ (g : ↥arrangementComplement → G) (k : Fin 12 → Fin 6 → G), SatisfiesChamberDirectionRelations k ∧ (∀ D, k 0 D = 1) ∧ (∀ C, k C 1 = 1) ∧
      (∀ C D D', ∀ ⦃p q : ↥arrangementComplement⦄ (γ : Path p q), p ∈ imaginaryDirectionTube D → q ∈ imaginaryDirectionTube D' → (∀ t, γ t ∈ chamberSlitSet C) →
          (H.gaugeTransform g).toFun γ = (k C D)⁻¹ * k C D') ∧
      ∀ ⦃p q : ↥arrangementComplement⦄ (γ : Path p q),
        (H.gaugeTransform g).toFun γ ∈ Subgroup.closure (range fun CD : Fin 12 × Fin 6 => k CD.1 CD.2)

end FourManifoldQuotient
