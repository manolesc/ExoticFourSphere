import MonopoleEquations.BubblingCompactness.LimitBundleStatements
open scoped ContDiff Topology Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace BundleIsomorphismGluing

section
variable {M : Type} [Monoid M] [StarMul M]

theorem mul_mul_star_eq_of_cocycle_of_intertwining {z a1 b1 c1 a2 b2 c2 ui uj : M} (hz : z ∈ unitary M) (hc : ∀ k, z * k = k * z)
    (hb : b1 ∈ unitary M) (h1 : a1 * b1 = z * c1) (h2 : a2 * b2 = z * c2)
    (hu : ui * b1 = b2 * uj) : a2 * ui * star a1 = c2 * uj * star c1 := by
  have e2 : c2 = star z * (a2 * b2) := by
    rw [h2, ← mul_assoc, Unitary.star_mul_self_of_mem hz, one_mul]
  have e1 : c1 = star z * (a1 * b1) := by
    rw [h1, ← mul_assoc, Unitary.star_mul_self_of_mem hz, one_mul]
  rw [e2, e1]
  simp only [star_mul, star_star]
  calc a2 * ui * star a1 = a2 * ui * (b1 * star b1) * star a1 := by
        rw [Unitary.mul_star_self_of_mem hb, mul_one]
    _ = a2 * (ui * b1) * star b1 * star a1 := by simp only [mul_assoc]
    _ = a2 * (b2 * uj) * star b1 * star a1 := by rw [hu]
    _ = (star z * z) * (a2 * (b2 * uj) * star b1 * star a1) := by
        rw [Unitary.star_mul_self_of_mem hz, one_mul]
    _ = star z * (a2 * (b2 * uj) * star b1 * star a1 * z) := by
        rw [mul_assoc (star z) z, hc]
    _ = _ := by simp only [mul_assoc]

theorem mul_mul_star_mul_eq_of_cocycle {z p1 q1 t1 p2 q2 t2 u : M} (hz : z ∈ unitary M) (hc : ∀ k, z * k = k * z)
    (hq : q1 ∈ unitary M) (h1 : q1 * t1 = z * p1) (h2 : q2 * t2 = z * p2) :
    p2 * u * star p1 * q1 = q2 * (t2 * u * star t1) := by
  have e1 : p1 = star z * (q1 * t1) := by
    rw [h1, ← mul_assoc, Unitary.star_mul_self_of_mem hz, one_mul]
  have e3 : star p1 * q1 = star t1 * z := by
    rw [e1]
    simp only [star_mul, star_star]
    rw [mul_assoc, hc, ← mul_assoc, mul_assoc (star t1), Unitary.star_mul_self_of_mem hq, mul_one]
  calc p2 * u * star p1 * q1 = p2 * u * (star p1 * q1) := by rw [mul_assoc]
    _ = p2 * u * star t1 * z := by rw [e3]; simp only [mul_assoc]
    _ = z * (p2 * u * star t1) := (hc _).symm
    _ = (q2 * t2) * u * star t1 := by rw [h2]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem mul_mul_star_eq_self_of_central_unitary {z u : M} (hz : z ∈ unitary M) (hc : ∀ k, z * k = k * z) : z * u * star z = u := by
  rw [hc, mul_assoc, Unitary.mul_star_self_of_mem hz, mul_one]

theorem central_defect_eq_of_intertwining {z1 z2 ga gb gc a1 b1 c1 a2 b2 c2 : M} (hc : ∀ k, z1 * k = k * z1)
    (hgc : gc ∈ unitary M) (hc2 : c2 ∈ unitary M) (h1 : a1 * b1 = z1 * c1) (h2 : a2 * b2 = z2 * c2)
    (ia : ga * a1 = a2 * gb) (ib : gb * b1 = b2 * gc) (ic : ga * c1 = c2 * gc) : z1 = z2 := by
  have key : z2 * (c2 * gc) = z1 * (c2 * gc) := by
    calc z2 * (c2 * gc) = (a2 * b2) * gc := by rw [h2, mul_assoc]
      _ = a2 * (gb * b1) := by rw [ib, mul_assoc]
      _ = ga * (a1 * b1) := by rw [← mul_assoc, ← ia, mul_assoc]
      _ = (ga * z1) * c1 := by rw [h1, mul_assoc]
      _ = z1 * (c2 * gc) := by rw [← hc, mul_assoc, ic]
  have hw : c2 * gc ∈ unitary M := mul_mem hc2 hgc
  calc z1 = z1 * ((c2 * gc) * star (c2 * gc)) := by rw [Unitary.mul_star_self_of_mem hw, mul_one]
    _ = z2 * ((c2 * gc) * star (c2 * gc)) := by rw [← mul_assoc, ← key, mul_assoc]
    _ = z2 := by rw [Unitary.mul_star_self_of_mem hw, mul_one]
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem chartTargetOver_mono {Ω Ω' : Set X} (h : Ω ⊆ Ω') (a : Fin 𝒜.numCharts) : 𝒜.chartTargetOver Ω a ⊆ 𝒜.chartTargetOver Ω' a :=
  fun _ hx => ⟨hx.1, h hx.2⟩

theorem chart_symm_transition {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    (𝒜.chart b).symm (𝒜.transition a b x) = (𝒜.chart a).symm x :=
  (𝒜.chart b).left_inv hx.2

theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2

theorem transition_mem_chartTargetOver {Ω : Set X} {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b)
    (h : (𝒜.chart a).symm x ∈ Ω) : 𝒜.transition a b x ∈ 𝒜.chartTargetOver Ω b :=
  ⟨transition_mem_chartTarget hx, by simpa [chart_symm_transition hx] using h⟩

theorem transition_mem_overlap {a b c : Fin 𝒜.numCharts} {x : RealFourSpace} (hb : x ∈ 𝒜.overlap a b) (hc : x ∈ 𝒜.overlap a c) :
    𝒜.transition a b x ∈ 𝒜.overlap b c :=
  ⟨transition_mem_chartTarget hb, by simpa [chart_symm_transition hb] using hc.2⟩

theorem transition_transition {a b c : Fin 𝒜.numCharts} {x : RealFourSpace} (hb : x ∈ 𝒜.overlap a b) :
    𝒜.transition b c (𝒜.transition a b x) = 𝒜.transition a c x := by
  show 𝒜.chart c ((𝒜.chart b).symm (𝒜.transition a b x)) = 𝒜.chart c ((𝒜.chart a).symm x)
  rw [chart_symm_transition hb]

theorem transition_self {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : 𝒜.transition a a x = x :=
  (𝒜.chart a).right_inv hx

theorem mem_overlap_self {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : x ∈ 𝒜.overlap a a :=
  ⟨hx, (𝒜.chart a).map_target hx⟩

theorem gaugePart_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at hk ⊢
  exact ⟨congrArg (fun w : SpinGaugeMonoid r s => w.2.2) hk.1, congrArg (fun w : SpinGaugeMonoid r s => w.2.2) hk.2⟩

theorem gaugePart_mul_comm_of_central {z : SpinGaugeMonoid r s} (hz : ∀ k, z * k = k * z) (a : GaugeAmbientAlgebra r s) :
    z.2.2 * a = a * z.2.2 :=
  congrArg (fun w : SpinGaugeMonoid r s => w.2.2) (hz (1, 1, a))

def gaugeOnlyElement (g : GaugeAmbientAlgebra r s) : SpinGaugeMonoid r s := (1, 1, g)

theorem gaugeOnlyElement_mem_unitary {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) : gaugeOnlyElement g ∈ unitary (SpinGaugeMonoid r s) := by
  rw [Unitary.mem_iff] at hg ⊢
  refine ⟨?_, ?_⟩
  · refine Prod.ext (by simp [gaugeOnlyElement]) (Prod.ext (by simp [gaugeOnlyElement]) hg.1)
  · refine Prod.ext (by simp [gaugeOnlyElement]) (Prod.ext (by simp [gaugeOnlyElement]) hg.2)

theorem gaugeOnlyElement_mul_eq_mul_gaugeOnlyElement {g g' : GaugeAmbientAlgebra r s} {k k' : SpinGaugeMonoid r s} (h1 : k'.1 = k.1) (h2 : k'.2.1 = k.2.1)
    (h : g * k.2.2 = k'.2.2 * g') : gaugeOnlyElement g * k = k' * gaugeOnlyElement g' := by
  refine Prod.ext (by simp [gaugeOnlyElement, h1]) (Prod.ext (by simp [gaugeOnlyElement, h2]) h)

theorem exists_common_cocycleDefect {B₁ B₂ : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinAndCocycleDefect B₁ B₂) {a b c : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hb : x ∈ 𝒜.overlap a b) (hc : x ∈ 𝒜.overlap a c) : ∃ z, P.IsIneffectiveCentral z ∧
      B₁.liftedTransition a b x * B₁.liftedTransition b c (𝒜.transition a b x) = z * B₁.liftedTransition a c x ∧
      B₂.liftedTransition a b x * B₂.liftedTransition b c (𝒜.transition a b x) = z * B₂.liftedTransition a c x := by
  obtain ⟨z1, hz1, e1⟩ := B₁.exists_isIneffectiveCentral_mul_eq a b c x ⟨hb, hc⟩
  obtain ⟨z2, _, e2⟩ := B₂.exists_isIneffectiveCentral_mul_eq a b c x ⟨hb, hc⟩
  have e1 := e1.self_of_nhds
  have e2 := e2.self_of_nhds
  have hd := h.cocycleDefect_eq a b c x ⟨hb, hc⟩
  rw [e1, e2, mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem (B₁.liftedTransition_mem_unitary a c x hc),
    Unitary.mul_star_self_of_mem (B₂.liftedTransition_mem_unitary a c x hc), mul_one, mul_one] at hd
  exact ⟨z1, hz1, e1, by rw [e2, hd]⟩

theorem exists_common_self_transition {B₁ B₂ : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinAndCocycleDefect B₁ B₂) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    ∃ z, P.IsIneffectiveCentral z ∧ B₁.liftedTransition a a x = z ∧ B₂.liftedTransition a a x = z := by
  have ho := mem_overlap_self hx
  obtain ⟨z, hz, e1, e2⟩ := exists_common_cocycleDefect h ho ho
  rw [transition_self hx] at e1 e2
  have cancel : ∀ {w : SpinGaugeMonoid r s}, w ∈ unitary (SpinGaugeMonoid r s) → w * w = z * w → w = z := fun {w} hw e => by
    calc w = w * (w * star w) := by rw [Unitary.mul_star_self_of_mem hw, mul_one]
      _ = z * (w * star w) := by rw [← mul_assoc, e, mul_assoc]
      _ = z := by rw [Unitary.mul_star_self_of_mem hw, mul_one]
  exact ⟨z, hz, cancel (B₁.liftedTransition_mem_unitary a a x ho) e1, cancel (B₂.liftedTransition_mem_unitary a a x ho) e2⟩

theorem hasSameSpinAndCocycleDefect_refl (B : LiftedPrincipalBundle P 𝒜) : HasSameSpinAndCocycleDefect B B := ⟨fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ => rfl⟩

theorem hasSameSpinAndCocycleDefect_symm {B₁ B₂ : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinAndCocycleDefect B₁ B₂) : HasSameSpinAndCocycleDefect B₂ B₁ :=
  ⟨fun a b x hx => ⟨(h.spin_eq a b x hx).1.symm, (h.spin_eq a b x hx).2.symm⟩,
    fun a b c x hx => (h.cocycleDefect_eq a b c x hx).symm⟩

theorem hasSameSpinAndCocycleDefect_trans {B₁ B₂ B₃ : LiftedPrincipalBundle P 𝒜} (h : HasSameSpinAndCocycleDefect B₁ B₂) (h' : HasSameSpinAndCocycleDefect B₂ B₃) : HasSameSpinAndCocycleDefect B₁ B₃ :=
  ⟨fun a b x hx => ⟨(h'.spin_eq a b x hx).1.trans (h.spin_eq a b x hx).1,
      (h'.spin_eq a b x hx).2.trans (h.spin_eq a b x hx).2⟩,
    fun a b c x hx => (h'.cocycleDefect_eq a b c x hx).trans (h.cocycleDefect_eq a b c x hx)⟩

end BundleIsomorphismGluing
end MonopoleEquations
