import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.IntersectionNumber
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

noncomputable section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

universe u v w

variable {r s n : ℕ}

section

variable {P : Type u} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin r)) P]
  {Q : Type v} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin s)) Q]
  {V : Type w} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]

theorem eventually_eq_of_transverse_coincidence {φ : P → V} {ψ : Q → V} (hn : r + s = n)
    (hφ : ContMDiff (𝓡 r) (𝓡 n) ∞ φ) (hψ : ContMDiff (𝓡 s) (𝓡 n) ∞ ψ) {p : P} {q : Q} (hpq : φ p = ψ q)
    (htop : LinearMap.range (mfderiv (𝓡 r) (𝓡 n) φ p).toLinearMap ⊔
      LinearMap.range (mfderiv (𝓡 s) (𝓡 n) ψ q).toLinearMap = ⊤) :
    ∀ᶠ c in 𝓝 (p, q), φ c.1 = ψ c.2 → c = (p, q) := by
  let f : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin n) :=
    extChartAt (𝓡 n) (φ p) ∘ φ ∘ (extChartAt (𝓡 r) p).symm
  let g : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n) :=
    extChartAt (𝓡 n) (φ p) ∘ ψ ∘ (extChartAt (𝓡 s) q).symm
  have hg_def : g = writtenInExtChartAt (𝓡 s) (𝓡 n) q ψ := by
    simp only [g, writtenInExtChartAt, hpq]
  have hfC : ContDiffAt ℝ ∞ f (extChartAt (𝓡 r) p p) := by
    have h := (contMDiffAt_iff.1 (hφ p)).2
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
    exact h
  have hgC : ContDiffAt ℝ ∞ g (extChartAt (𝓡 s) q q) := by
    have h := (contMDiffAt_iff.1 (hψ q)).2
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
    rw [hg_def]; exact h
  have hA : mfderiv (𝓡 r) (𝓡 n) φ p = fderiv ℝ f (extChartAt (𝓡 r) p p) := by
    rw [((hφ p).mdifferentiableAt (by simp)).mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]; rfl
  have hB : mfderiv (𝓡 s) (𝓡 n) ψ q = fderiv ℝ g (extChartAt (𝓡 s) q q) := by
    rw [((hψ q).mdifferentiableAt (by simp)).mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ, hg_def]
  let z₀ : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) := (extChartAt (𝓡 r) p p, extChartAt (𝓡 s) q q)
  let G : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin n) := fun z => f z.1 - g z.2
  let A := fderiv ℝ f (extChartAt (𝓡 r) p p)
  let B := fderiv ℝ g (extChartAt (𝓡 s) q q)
  let L : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.comp (ContinuousLinearMap.fst ℝ _ _) - B.comp (ContinuousLinearMap.snd ℝ _ _)
  have hG : HasStrictFDerivAt G L z₀ := by
    have h1 : HasStrictFDerivAt f A z₀.1 := hfC.hasStrictFDerivAt (by simp)
    have h2 : HasStrictFDerivAt g B z₀.2 := hgC.hasStrictFDerivAt (by simp)
    exact (h1.comp z₀ hasStrictFDerivAt_fst).sub (h2.comp z₀ hasStrictFDerivAt_snd)
  have hrange : LinearMap.range L.toLinearMap = ⊤ := by
    have hL : L.toLinearMap = A.toLinearMap.coprod (-B.toLinearMap) := by
      apply LinearMap.ext; intro z
      simp [L, sub_eq_add_neg]
    rw [hL, LinearMap.range_coprod, LinearMap.range_neg]
    change LinearMap.range (fderiv ℝ f (extChartAt (𝓡 r) p p)).toLinearMap ⊔
      LinearMap.range (fderiv ℝ g (extChartAt (𝓡 s) q q)).toLinearMap = ⊤
    rw [← hA, ← hB]
    exact htop
  have hLsurj : Function.Surjective L := LinearMap.range_eq_top.1 hrange
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simp [hn]
  have hLinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hLsurj
  let L' : (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hLinj, hLsurj⟩).toContinuousLinearEquiv
  have hLL : (L' : _ →L[ℝ] _) = L := ContinuousLinearMap.ext fun z => rfl
  have hG' : HasStrictFDerivAt G (L' : _ →L[ℝ] _) z₀ := by rw [hLL]; exact hG
  have hinv := hG'.eventually_left_inverse
  have hinv₀ := hG'.localInverse_apply_image
  have hc : ContinuousAt (fun c : P × Q => ((extChartAt (𝓡 r) p c.1, extChartAt (𝓡 s) q c.2) :
      EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s))) (p, q) := by
    have h1 : ContinuousAt (fun c : P × Q => extChartAt (𝓡 r) p c.1) (p, q) :=
      ContinuousAt.comp_of_eq (continuousAt_extChartAt (I := 𝓡 r) p) continuousAt_fst rfl
    have h2 : ContinuousAt (fun c : P × Q => extChartAt (𝓡 s) q c.2) (p, q) :=
      ContinuousAt.comp_of_eq (continuousAt_extChartAt (I := 𝓡 s) q) continuousAt_snd rfl
    exact h1.prodMk h2
  have hPQ := hc.eventually hinv
  have hsP : ∀ᶠ c in 𝓝 (p, q), c.1 ∈ (extChartAt (𝓡 r) p).source :=
    continuousAt_fst.preimage_mem_nhds (extChartAt_source_mem_nhds p)
  have hsQ : ∀ᶠ c in 𝓝 (p, q), c.2 ∈ (extChartAt (𝓡 s) q).source :=
    continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds q)
  filter_upwards [hPQ, hsP, hsQ] with c hcinv hcP' hcQ' hcoin
  have hG0 : G z₀ = 0 := by
    simp [G, f, g, z₀, hpq]
  have hGc : G (extChartAt (𝓡 r) p c.1, extChartAt (𝓡 s) q c.2) = 0 := by
    simp only [G, f, g, Function.comp_apply, (extChartAt (𝓡 r) p).left_inv hcP',
      (extChartAt (𝓡 s) q).left_inv hcQ', hcoin, sub_self]
  have hEq : (extChartAt (𝓡 r) p c.1, extChartAt (𝓡 s) q c.2) = z₀ := by
    rw [← hcinv, hGc, ← hG0, hinv₀]
  have h1 : c.1 = p :=
    (extChartAt (𝓡 r) p).injOn hcP' (mem_extChartAt_source p) (congrArg Prod.fst hEq)
  have h2 : c.2 = q :=
    (extChartAt (𝓡 s) q).injOn hcQ' (mem_extChartAt_source q) (congrArg Prod.snd hEq)
  exact Prod.ext h1 h2

end

theorem finiteCoincidencesOfTransverse (r s n : ℕ) : FiniteCoincidencesOfTransverse.{u, v, w} r s n := by
  intro P _ _ _ _ _ Q _ _ _ _ _ V _ _ _ _ φ ψ hn hφ hψ htr
  set X : Set (P × Q) := {c | φ c.1 = ψ c.2}
  have hXc : IsClosed X := isClosed_eq (hφ.continuous.comp continuous_fst) (hψ.continuous.comp continuous_snd)
  have hXK : IsCompact X := hXc.isCompact
  have hiso : ∀ c ∈ X, ∃ U ∈ 𝓝 c, U ∩ X ⊆ {c} := by
    rintro ⟨p, q⟩ hpq
    have h := eventually_eq_of_transverse_coincidence (φ := φ) (ψ := ψ) hn hφ hψ hpq (htr p q hpq)
    exact ⟨_, h, fun c hc => hc.1 hc.2⟩
  choose! U hU hU1 using hiso
  obtain ⟨t, htX, hcover⟩ := hXK.elim_nhds_subcover U hU
  refine (t.finite_toSet).subset fun c hc => ?_
  obtain ⟨c', hc't, hcU⟩ := Set.mem_iUnion₂.1 (hcover hc)
  have : c ∈ ({c'} : Set (P × Q)) := hU1 c' (htX c' hc't) ⟨hcU, hc⟩
  rw [Set.mem_singleton_iff.1 this]
  exact hc't

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
