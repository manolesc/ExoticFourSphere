import MonopoleEquations.ThickenedFiniteIndexSystems.ScaledGaugeSystem
import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
noncomputable section
namespace MonopoleEquations.ThickenedKernelDimension
open InnerProductScale

theorem index_eq_of_path (hI : IndexStability) {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
    (σ : InnerProductScale S) (σ' : InnerProductScale S') (D : ℝ → S →ₗ[ℝ] S') (hp : σ.IsSmoothFirstOrderPath σ' D)
    (hh : ∀ t, InnerProductScale.HasEllipticRegularity σ σ' 1 (D t)) (t t' : ℝ) : InnerProductScale.algebraicIndex (D t') = InnerProductScale.algebraicIndex (D t) := by
  let R : ℝ → σ.CompletedLevel (0 + 1) →L[ℝ] σ'.CompletedLevel 0 := fun s => σ.continuousExtension σ' (0 + 1) 0 (D (t + s * (t' - t)))
  have hc : Continuous R := (hp 0).2.continuous.comp (by fun_prop)
  have hF : ∀ s, IsFiniteIndex (R s) := fun s => ((hh _).isFiniteIndex_and_index_eq 0).1
  have h := (hI (σ.CompletedLevel (0 + 1)) (σ'.CompletedLevel 0) (R 0) (hF 0)).2.2 R hc.continuousOn (fun s _ => hF s)
  have h1 : R 1 = σ.continuousExtension σ' (0 + 1) 0 (D t') := by simp only [R]; congr 2; ring
  have h0 : R 0 = σ.continuousExtension σ' (0 + 1) 0 (D t) := by simp only [R]; congr 2; ring
  rw [h1, h0, ((hh t').isFiniteIndex_and_index_eq 0).2, ((hh t).isFiniteIndex_and_index_eq 0).2] at h
  exact h

end MonopoleEquations.ThickenedKernelDimension
