import FourManifoldQuotient.CellHolonomy.ChamberSamplePoints
import FourManifoldQuotient.CellHolonomy.HolonomyBasic

open Set unitInterval

namespace FourManifoldQuotient
namespace ChamberHolonomy

noncomputable def segmentPath (p q : ↥arrangementComplement) (h : ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → segmentPoint p.1 q.1 t ∈ arrangementComplement) :
    Path p q where
  toFun t := ⟨segmentPoint p.1 q.1 t, h t t.2⟩
  continuous_toFun := Continuous.subtype_mk (by unfold segmentPoint; fun_prop) _
  source' := by ext1; simp [segmentPoint]
  target' := by ext1; simp [segmentPoint]

noncomputable def chamberBasepoint (C : Fin 12) : ↥arrangementComplement := ⟨chamberRealPoint C, ambientChamberSet_subset_arrangementComplement (chamberRealPoint_mem_ambientChamberSet C)⟩

noncomputable def directionBasepoint (D : Fin 6) : ↥arrangementComplement := ⟨directionImaginaryPoint D, ambientImaginaryDirectionSet_subset_arrangementComplement (directionImaginaryPoint_mem_ambientImaginaryDirectionSet D)⟩

lemma exists_mem_chamberSlitSet (p : ↥arrangementComplement) : ∃ C, p ∈ chamberSlitSet C := exists_mem_ambientChamberSet p.1 p.2

lemma segmentPoint_chamberBasepoint_mem_arrangementComplement {C : Fin 12} {p : ↥arrangementComplement} (hp : p ∈ chamberSlitSet C) :
    ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → segmentPoint (chamberBasepoint C).1 p.1 t ∈ arrangementComplement :=
  fun _ ht => ambientChamberSet_subset_arrangementComplement (segmentPoint_chamberRealPoint_mem_ambientChamberSet hp ht)

lemma joined_directionBasepoint_one (p : ↥arrangementComplement) : Joined p (directionBasepoint 1) := by
  obtain ⟨C, hC⟩ := exists_mem_chamberSlitSet p
  have j1 : Joined (chamberBasepoint C) p := ⟨segmentPath (chamberBasepoint C) p (segmentPoint_chamberBasepoint_mem_arrangementComplement hC)⟩
  have j2 : Joined (chamberBasepoint C) (directionBasepoint 1) :=
    ⟨segmentPath (chamberBasepoint C) (directionBasepoint 1) (segmentPoint_chamberBasepoint_mem_arrangementComplement (C := C) (p := directionBasepoint 1) (ambientImaginaryDirectionSet_subset_ambientChamberSet (directionImaginaryPoint_mem_ambientImaginaryDirectionSet 1)))⟩
  exact j1.symm.trans j2

lemma pathConnectedSpace_arrangementComplement : PathConnectedSpace ↥arrangementComplement :=
  ⟨⟨directionBasepoint 1⟩, fun x y => (joined_directionBasepoint_one x).trans (joined_directionBasepoint_one y).symm⟩

variable {G : Type} [Group G] (H : Holonomy ↥arrangementComplement G)

lemma toFun_eq_of_forall_mem_chamberSlitSet (C : Fin 12) {p q : ↥arrangementComplement} (γ δ : Path p q) (hγ : ∀ t, γ t ∈ chamberSlitSet C)
    (hδ : ∀ t, δ t ∈ chamberSlitSet C) : H.toFun γ = H.toFun δ := by
  let f : C(ambientChamberSet C, ↥arrangementComplement) := ⟨fun z => ⟨z.1, ambientChamberSet_subset_arrangementComplement z.2⟩, continuous_subtype_val.subtype_mk _⟩
  let α : C(I, ambientChamberSet C) := ⟨fun t => ⟨(γ t).1, hγ t⟩,
    (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  let β : C(I, ambientChamberSet C) := ⟨fun t => ⟨(δ t).1, hδ t⟩,
    (continuous_subtype_val.comp δ.continuous).subtype_mk _⟩
  refine H.toFun_eq_of_factor_starConvex (x := chamberRealPoint C) ?_ f α β ?_ ?_ γ δ (fun t => rfl) (fun t => rfl)
  · intro z hz a b ha hb hab
    have := segmentPoint_chamberRealPoint_mem_ambientChamberSet hz (t := b) ⟨hb, by linarith⟩
    have ha' : a = 1 - b := by linarith
    convert this using 1
    simp only [segmentPoint, ha', sub_smul, one_smul, smul_sub]; abel
  · ext1; simp [α, β]
  · ext1; simp [α, β]

noncomputable def rayHolonomy (C : Fin 12) (p : ↥arrangementComplement) : G := by
  classical exact if hp : p ∈ chamberSlitSet C then H.toFun (segmentPath (chamberBasepoint C) p (segmentPoint_chamberBasepoint_mem_arrangementComplement hp)) else 1

noncomputable def chamberDirectionHolonomy (C : Fin 12) (D : Fin 6) : G := rayHolonomy H C (directionBasepoint D)

lemma rayHolonomy_eq_toFun_segmentPath {C : Fin 12} {p : ↥arrangementComplement} (hp : p ∈ chamberSlitSet C) :
    rayHolonomy H C p = H.toFun (segmentPath (chamberBasepoint C) p (segmentPoint_chamberBasepoint_mem_arrangementComplement hp)) := by
  simp [rayHolonomy, hp]

lemma toFun_eq_inv_rayHolonomy_mul_rayHolonomy (C : Fin 12) {p q : ↥arrangementComplement} (γ : Path p q) (hγ : ∀ t, γ t ∈ chamberSlitSet C) :
    H.toFun γ = (rayHolonomy H C p)⁻¹ * rayHolonomy H C q := by
  have hp : p ∈ chamberSlitSet C := by simpa using hγ 0
  have hq : q ∈ chamberSlitSet C := by simpa using hγ 1
  rw [rayHolonomy_eq_toFun_segmentPath H hp, rayHolonomy_eq_toFun_segmentPath H hq]
  have := toFun_eq_of_forall_mem_chamberSlitSet H C ((segmentPath (chamberBasepoint C) p (segmentPoint_chamberBasepoint_mem_arrangementComplement hp)).trans γ) (segmentPath (chamberBasepoint C) q (segmentPoint_chamberBasepoint_mem_arrangementComplement hq)) ?_
    (fun t => segmentPoint_chamberRealPoint_mem_ambientChamberSet hq t.2)
  · rw [H.map_trans] at this; rw [← this]; group
  · intro t
    have ht : ((segmentPath (chamberBasepoint C) p (segmentPoint_chamberBasepoint_mem_arrangementComplement hp)).trans γ) t ∈
        range ((segmentPath (chamberBasepoint C) p (segmentPoint_chamberBasepoint_mem_arrangementComplement hp)).trans γ) := mem_range_self t
    rw [Path.trans_range] at ht
    rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]; exact segmentPoint_chamberRealPoint_mem_ambientChamberSet hp s.2
    · rw [← hs]; exact hγ s

lemma rayHolonomy_mul_inv_eq_of_forall_mem_chamberSlitSet (C C' : Fin 12) {p q : ↥arrangementComplement} (γ : Path p q) (h1 : ∀ t, γ t ∈ chamberSlitSet C)
    (h2 : ∀ t, γ t ∈ chamberSlitSet C') :
    rayHolonomy H C p * (rayHolonomy H C' p)⁻¹ = rayHolonomy H C q * (rayHolonomy H C' q)⁻¹ := by
  have e1 := toFun_eq_inv_rayHolonomy_mul_rayHolonomy H C γ h1
  have e2 := toFun_eq_inv_rayHolonomy_mul_rayHolonomy H C' γ h2
  rw [e1] at e2
  have : rayHolonomy H C q = rayHolonomy H C p * ((rayHolonomy H C' p)⁻¹ * rayHolonomy H C' q) := by rw [← e2]; group
  rw [this]; group

lemma rayHolonomy_mul_inv_eq_of_mem_imaginaryDirectionTube (C C' : Fin 12) (D : Fin 6) {p : ↥arrangementComplement} (hp : p ∈ imaginaryDirectionTube D) :
    rayHolonomy H C p * (rayHolonomy H C' p)⁻¹ = chamberDirectionHolonomy H C D * (chamberDirectionHolonomy H C' D)⁻¹ := by
  have hs : ∀ t ∈ Icc (0:ℝ) 1, segmentPoint p.1 (directionBasepoint D).1 t ∈ ambientImaginaryDirectionSet D :=
    fun t ht => segmentPoint_mem_ambientImaginaryDirectionSet (mem_imaginaryDirectionTube_iff.1 hp) (directionImaginaryPoint_mem_ambientImaginaryDirectionSet D) ht
  exact rayHolonomy_mul_inv_eq_of_forall_mem_chamberSlitSet H C C' (segmentPath p (directionBasepoint D) fun t ht => ambientImaginaryDirectionSet_subset_arrangementComplement (hs t ht))
    (fun t => ambientImaginaryDirectionSet_subset_ambientChamberSet (hs t t.2)) (fun t => ambientImaginaryDirectionSet_subset_ambientChamberSet (hs t t.2))

lemma exists_rayHolonomy_mul_inv_eq_chamberDirectionHolonomy (C C' : Fin 12) {p : ↥arrangementComplement} (hp : p ∈ chamberSlitSet C) (hp' : p ∈ chamberSlitSet C') :
    ∃ D, rayHolonomy H C p * (rayHolonomy H C' p)⁻¹ = chamberDirectionHolonomy H C D * (chamberDirectionHolonomy H C' D)⁻¹ := by
  obtain ⟨D, q, hq, hs⟩ := exists_segment_to_ambientImaginaryDirectionSet p.1 C C' hp hp'
  let qM : ↥arrangementComplement := ⟨q, ambientImaginaryDirectionSet_subset_arrangementComplement hq⟩
  refine ⟨D, ?_⟩
  rw [rayHolonomy_mul_inv_eq_of_forall_mem_chamberSlitSet H C C' (segmentPath p qM fun t ht => ambientChamberSet_subset_arrangementComplement (hs t ht).1) (fun t => (hs t t.2).1)
    (fun t => (hs t t.2).2)]
  exact rayHolonomy_mul_inv_eq_of_mem_imaginaryDirectionTube H C C' D (p := qM) (mem_imaginaryDirectionTube_iff.2 hq)

lemma chamberDirectionHolonomy_mul_inv_eq_of_sign_eq (C C' : Fin 12) (D D' : Fin 6) (hrel : ∀ i, chamberSignVector C i ≠ chamberSignVector C' i → imaginaryDirectionSign D i = imaginaryDirectionSign D' i) :
    chamberDirectionHolonomy H C D * (chamberDirectionHolonomy H C' D)⁻¹ = chamberDirectionHolonomy H C D' * (chamberDirectionHolonomy H C' D')⁻¹ := by
  let m1 : ↥arrangementComplement := ⟨chamberDirectionPoint C D, ambientImaginaryDirectionSet_subset_arrangementComplement (chamberDirectionPoint_mem_ambientImaginaryDirectionSet C D)⟩
  let m2 : ↥arrangementComplement := ⟨chamberDirectionPoint C D', ambientImaginaryDirectionSet_subset_arrangementComplement (chamberDirectionPoint_mem_ambientImaginaryDirectionSet C D')⟩
  have s1 : ∀ t ∈ Icc (0:ℝ) 1, segmentPoint (directionBasepoint D).1 m1.1 t ∈ ambientImaginaryDirectionSet D :=
    fun t ht => segmentPoint_mem_ambientImaginaryDirectionSet (directionImaginaryPoint_mem_ambientImaginaryDirectionSet D) (chamberDirectionPoint_mem_ambientImaginaryDirectionSet C D) ht
  have s2 : ∀ t ∈ Icc (0:ℝ) 1, segmentPoint m1.1 m2.1 t ∈ ambientChamberSet C ∧ segmentPoint m1.1 m2.1 t ∈ ambientChamberSet C' :=
    fun t ht => ⟨segmentPoint_chamberDirectionPoint_mem_ambientChamberSet C D D', segmentPoint_chamberDirectionPoint_mem_of_sign_eq C C' D D' hrel ht⟩
  have s3 : ∀ t ∈ Icc (0:ℝ) 1, segmentPoint m2.1 (directionBasepoint D').1 t ∈ ambientImaginaryDirectionSet D' :=
    fun t ht => segmentPoint_mem_ambientImaginaryDirectionSet (chamberDirectionPoint_mem_ambientImaginaryDirectionSet C D') (directionImaginaryPoint_mem_ambientImaginaryDirectionSet D') ht
  have h1 := rayHolonomy_mul_inv_eq_of_forall_mem_chamberSlitSet H C C' (segmentPath (directionBasepoint D) m1 fun t ht => ambientImaginaryDirectionSet_subset_arrangementComplement (s1 t ht))
    (fun t => ambientImaginaryDirectionSet_subset_ambientChamberSet (s1 t t.2)) (fun t => ambientImaginaryDirectionSet_subset_ambientChamberSet (s1 t t.2))
  have h2 := rayHolonomy_mul_inv_eq_of_forall_mem_chamberSlitSet H C C' (segmentPath m1 m2 fun t ht => ambientChamberSet_subset_arrangementComplement (s2 t ht).1)
    (fun t => (s2 t t.2).1) (fun t => (s2 t t.2).2)
  have h3 := rayHolonomy_mul_inv_eq_of_forall_mem_chamberSlitSet H C C' (segmentPath m2 (directionBasepoint D') fun t ht => ambientImaginaryDirectionSet_subset_arrangementComplement (s3 t ht))
    (fun t => ambientImaginaryDirectionSet_subset_ambientChamberSet (s3 t t.2)) (fun t => ambientImaginaryDirectionSet_subset_ambientChamberSet (s3 t t.2))
  exact h1.trans (h2.trans h3)

end ChamberHolonomy
end FourManifoldQuotient
