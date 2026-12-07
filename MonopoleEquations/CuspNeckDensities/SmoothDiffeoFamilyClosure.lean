import MonopoleEquations.CuspNeckDensities.NeckRescalingAndLattice
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeTransplant
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses

theorem smoothDiffeoFamilyClosure : SmoothDiffeoFamilyClosure := by
  intro E E' A _ _ _ _ _ _ W f g f' g'
  refine ⟨fun h h' => ?_, fun h => ⟨h.contDiffOn_inv, h.contDiffOn_map, h.right_inv, h.left_inv⟩, fun W' c hc hmap h => ?_,
    fun hW h p hp => ?_⟩
  · refine ⟨?_, ?_, fun p hp x => ?_, fun p hp x => ?_⟩
    · exact ContDiffOn.comp (g := fun q : E × A => f' q.1 q.2) (f := fun q : E × A => (q.1, f q.1 q.2))
        h'.contDiffOn_map (contDiffOn_fst.prodMk h.contDiffOn_map) (fun q hq => ⟨hq.1, trivial⟩)
    · exact ContDiffOn.comp (g := fun q : E × A => g q.1 q.2) (f := fun q : E × A => (q.1, g' q.1 q.2))
        h.contDiffOn_inv (contDiffOn_fst.prodMk h'.contDiffOn_inv) (fun q hq => ⟨hq.1, trivial⟩)
    · simp only [Function.comp_apply, h'.left_inv p hp, h.left_inv p hp]
    · simp only [Function.comp_apply, h.right_inv p hp, h'.right_inv p hp]
  · have hc' : ContDiffOn ℝ ∞ (fun q : E' × A => (c q.1, q.2)) (W' ×ˢ univ) :=
      (hc.comp contDiffOn_fst (fun q hq => hq.1)).prodMk contDiffOn_snd
    refine ⟨?_, ?_, fun p hp x => h.left_inv (c p) (hmap hp) x, fun p hp x => h.right_inv (c p) (hmap hp) x⟩
    · exact ContDiffOn.comp (g := fun q : E × A => f q.1 q.2) h.contDiffOn_map hc' (fun q hq => ⟨hmap hq.1, trivial⟩)
    · exact ContDiffOn.comp (g := fun q : E × A => g q.1 q.2) h.contDiffOn_inv hc' (fun q hq => ⟨hmap hq.1, trivial⟩)
  · have hN : ∀ x, W ×ˢ (univ : Set A) ∈ 𝓝 (p, x) := fun x =>
      (hW.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩
    have hfp : ∀ x, ContDiffAt ℝ ∞ (f p) x := fun x =>
      ContDiffAt.comp (g := fun q : E × A => f q.1 q.2) (f := fun y => (p, y)) x
        (h.contDiffOn_map.contDiffAt (hN x)) (contDiffAt_const.prodMk contDiffAt_id)
    have hgp : ∀ x, ContDiffAt ℝ ∞ (g p) x := fun x =>
      ContDiffAt.comp (g := fun q : E × A => g q.1 q.2) (f := fun y => (p, y)) x
        (h.contDiffOn_inv.contDiffAt (hN x)) (contDiffAt_const.prodMk contDiffAt_id)
    have hinj : Function.Injective (f p) := fun a b e => by
      rw [← h.left_inv p hp a, e, h.left_inv p hp b]
    have hgf : g p ∘ f p = id := funext fun x => h.left_inv p hp x
    have hfg : f p ∘ g p = id := funext fun x => h.right_inv p hp x
    refine ⟨contDiff_iff_contDiffAt.2 hfp, ⟨hinj, fun y => ⟨g p y, h.right_inv p hp y⟩⟩, fun x => ⟨?_, ?_, ?_⟩, ?_⟩
    · filter_upwards [hN x] with y hy
      exact h.contDiffOn_map.contDiffAt ((hW.prod isOpen_univ).mem_nhds hy)
    · rw [← fderiv_comp x ((hgp _).differentiableAt (by simp)) ((hfp x).differentiableAt (by simp)), hgf,
        fderiv_id]
    · have e := fderiv_comp (f p x) ((hfp (g p (f p x))).differentiableAt (by simp))
        ((hgp (f p x)).differentiableAt (by simp))
      rw [hfg, fderiv_id, h.left_inv p hp x] at e
      exact e.symm
    · intro _
      funext y
      conv_rhs => rw [← h.right_inv p hp y]
      exact (Function.leftInverse_invFun hinj (g p y)).symm

lemma contDiffOn_ofReal_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {u : E → ℝ}
    (hu : ContDiffOn ℝ ∞ u s) : ContDiffOn ℝ ∞ (fun x => (u x : ℂ)) s :=
  ofRealCLM.contDiff.comp_contDiffOn hu

theorem smoothDiffeoFamilyOfRealCoord : SmoothDiffeoFamilyOfRealCoord := by
  intro E _ _ W
  refine ⟨fun f ⟨g, hg⟩ => ?_, fun h hh => ⟨?_, ?_⟩⟩
  · have key : ∀ u : E → ℝ → ℝ, ContDiffOn ℝ ∞ (fun q : E × ℝ => u q.1 q.2) (W ×ˢ univ) →
        ContDiffOn ℝ ∞ (fun q : E × ℂ => (u q.1 q.2.re : ℂ) + q.2.im * I) (W ×ˢ univ) := by
      intro u hu
      have h1 : ContDiffOn ℝ ∞ (fun q : E × ℂ => u q.1 q.2.re) (W ×ˢ univ) :=
        ContDiffOn.comp (g := fun q : E × ℝ => u q.1 q.2) (f := fun q : E × ℂ => (q.1, q.2.re)) hu
          (contDiffOn_fst.prodMk (reCLM.contDiff.comp contDiff_snd).contDiffOn) (fun q hq => ⟨hq.1, trivial⟩)
      have h2 : ContDiffOn ℝ ∞ (fun q : E × ℂ => q.2.im) (W ×ˢ univ) :=
        (imCLM.contDiff.comp contDiff_snd).contDiffOn
      exact (contDiffOn_ofReal_comp h1).add ((contDiffOn_ofReal_comp h2).mul contDiffOn_const)
    refine ⟨fun p (z : ℂ) => (g p z.re : ℂ) + z.im * I, key f hg.contDiffOn_map, key g hg.contDiffOn_inv, fun p hp z => ?_,
      fun p hp z => ?_⟩
    · simp [hg.left_inv p hp, Complex.re_add_im]
    · simp [hg.right_inv p hp, Complex.re_add_im]
  · have h1 : ContDiffOn ℝ ∞ (fun q : E × ℂ => h q.1 q.2.im) (W ×ˢ univ) :=
      ContDiffOn.comp (g := fun q : E × ℝ => h q.1 q.2) (f := fun q : E × ℂ => (q.1, q.2.im)) hh
        (contDiffOn_fst.prodMk (imCLM.contDiff.comp contDiff_snd).contDiffOn) (fun q hq => ⟨hq.1, trivial⟩)
    refine ⟨fun p (z : ℂ) => z - (h p z.im : ℂ), contDiffOn_snd.add (contDiffOn_ofReal_comp h1),
      contDiffOn_snd.sub (contDiffOn_ofReal_comp h1), fun p _ z => ?_, fun p _ z => ?_⟩
    · simp
    · simp
  · have h1 : ContDiffOn ℝ ∞ (fun q : E × ℂ => h q.1 q.2.re) (W ×ˢ univ) :=
      ContDiffOn.comp (g := fun q : E × ℝ => h q.1 q.2) (f := fun q : E × ℂ => (q.1, q.2.re)) hh
        (contDiffOn_fst.prodMk (reCLM.contDiff.comp contDiff_snd).contDiffOn) (fun q hq => ⟨hq.1, trivial⟩)
    refine ⟨fun p (z : ℂ) => z - (h p z.re : ℂ) * I, contDiffOn_snd.add ((contDiffOn_ofReal_comp h1).mul contDiffOn_const),
      contDiffOn_snd.sub ((contDiffOn_ofReal_comp h1).mul contDiffOn_const), fun p _ z => ?_, fun p _ z => ?_⟩
    · simp
    · simp

end MonopoleEquations.LatticeTransplant
