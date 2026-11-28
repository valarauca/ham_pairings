import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# Automorphisms of the line graph of a complete graph (COD-305)

`L(K_α)` is `(⊤ : SimpleGraph α).lineGraph`: its vertices are the edges `s(a, b)`, `a ≠ b`, of the
complete graph on `α`, and two of them are adjacent when they are distinct and share a vertex.
For `|α| ≥ 5` every isomorphism `L(K_α) ≃ L(K_β)` is induced by a unique bijection `α ≃ β`. This
is the star-clique form of Whitney's theorem that `results/mine-audit-conjectures.md` §(b)
(organize-archive ce7eefd) proposes in place of Whitney for Theorem 3.5 of
`results/audit-conjectures-extend.md` (ad11c88). Mathlib has no Whitney theorem.

* `exists_mem_of_four` : four distinct edges that pairwise share a vertex all pass through one
  vertex. A triangle has only three edges, so a clique of size four in `L(K_β)` lies in a star.
* `exists_forall_mem` : for `|α| ≥ 5` the images of the `|α| - 1 ≥ 4` edges at `v` pass through a
  common vertex `σ v`. `mem_iff_mem` : `v ∈ e ↔ σ v ∈ φ e`.
* `exists_unique_equiv_of_iso` : `σ` is a bijection with `φ e = σ e`, and it is unique.
* `exists_unique_perm_of_aut` : the case `α = β = Fin m`, `m ≥ 5`.
-/

namespace Pairing.LineGraphAut

open SimpleGraph

variable {α β : Type*}

/-- `s(a, b)` as a vertex of `L(K_α)`, for `a ≠ b`. -/
def edge {a b : α} (h : a ≠ b) : (⊤ : SimpleGraph α).edgeSet :=
  ⟨s(a, b), by simpa using h⟩

/-- The underlying `Sym2` element of `edge h` is `s(a, b)`. -/
@[simp]
theorem coe_edge {a b : α} (h : a ≠ b) : (edge h : Sym2 α) = s(a, b) :=
  rfl

/-- Every vertex of `L(K_α)` is some `s(a, b)` with `a ≠ b`. -/
theorem exists_eq_edge (e : (⊤ : SimpleGraph α).edgeSet) : ∃ a b, ∃ h : a ≠ b, e = edge h := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b => exact ⟨a, b, by simpa using he, rfl⟩

/-- Two edges of `K_α` meet when they share a vertex. -/
def Meets (e f : Sym2 α) : Prop :=
  ∃ v, v ∈ e ∧ v ∈ f

/-- Two distinct edges share at most one vertex. -/
theorem eq_of_mem_of_mem {e f : Sym2 α} (hef : e ≠ f) {v w : α} (hve : v ∈ e) (hvf : v ∈ f)
    (hwe : w ∈ e) (hwf : w ∈ f) : v = w := by
  by_contra hvw
  exact hef (((Sym2.mem_and_mem_iff hvw).mp ⟨hve, hwe⟩).trans
    ((Sym2.mem_and_mem_iff hvw).mp ⟨hvf, hwf⟩).symm)

private theorem mem_of_four_aux {u a b x y c d : β} (hab : a ≠ b) (hxy : x ≠ y) (hcd : c ≠ d)
    (h14 : s(u, a) ≠ s(c, d)) (h24 : s(u, b) ≠ s(c, d)) (h34 : s(x, y) ≠ s(c, d))
    (m13 : Meets s(u, a) s(x, y)) (m14 : Meets s(u, a) s(c, d)) (m23 : Meets s(u, b) s(x, y))
    (m24 : Meets s(u, b) s(c, d)) (m34 : Meets s(x, y) s(c, d)) : u = x ∨ u = y := by
  obtain ⟨p, hp1, hp3⟩ := m13
  obtain ⟨q, hq1, hq4⟩ := m14
  obtain ⟨r, hr2, hr3⟩ := m23
  obtain ⟨t, ht2, ht4⟩ := m24
  obtain ⟨z, hz3, hz4⟩ := m34
  simp only [Sym2.mem_iff, Sym2.eq_iff, ne_eq] at *
  grind

/-- Four distinct edges of `K_β` that pairwise share a vertex all pass through one vertex, so a
clique of size four of `L(K_β)` lies in a star. This is the clique step of the star-clique route
of `results/mine-audit-conjectures.md` §(b) (organize-archive ce7eefd). -/
theorem exists_mem_of_four {e₁ e₂ e₃ e₄ : Sym2 β} (h₃ : ¬e₃.IsDiag) (h₄ : ¬e₄.IsDiag)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄) (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄)
    (h34 : e₃ ≠ e₄) (m12 : Meets e₁ e₂) (m13 : Meets e₁ e₃) (m14 : Meets e₁ e₄)
    (m23 : Meets e₂ e₃) (m24 : Meets e₂ e₄) (m34 : Meets e₃ e₄) :
    ∃ w, w ∈ e₁ ∧ w ∈ e₂ ∧ w ∈ e₃ ∧ w ∈ e₄ := by
  obtain ⟨u, hu1, hu2⟩ := m12
  refine ⟨u, hu1, hu2, ?_⟩
  rw [← Sym2.other_spec hu1] at h12 h13 h14 m13 m14
  rw [← Sym2.other_spec hu2] at h12 h23 h24 m23 m24
  have hab : Sym2.Mem.other hu1 ≠ Sym2.Mem.other hu2 := fun h ↦ h12 (by rw [h])
  induction e₃ using Sym2.ind with
  | h x y =>
  induction e₄ using Sym2.ind with
  | h c d =>
  have hxy : x ≠ y := fun h ↦ h₃ (Sym2.mk_isDiag_iff.mpr h)
  have hcd : c ≠ d := fun h ↦ h₄ (Sym2.mk_isDiag_iff.mpr h)
  refine ⟨Sym2.mem_iff.mpr (mem_of_four_aux hab hxy hcd h14 h24 h34 m13 m14 m23 m24 m34),
    Sym2.mem_iff.mpr (mem_of_four_aux hab hcd hxy h13 h23 h34.symm m14 m13 m24 m23 ?_)⟩
  obtain ⟨z, hz3, hz4⟩ := m34
  exact ⟨z, hz4, hz3⟩

/-- An isomorphism of line graphs keeps and reflects "share a vertex" on distinct edges. -/
theorem meets_iff (φ : (⊤ : SimpleGraph α).lineGraph ≃g (⊤ : SimpleGraph β).lineGraph)
    {e f : (⊤ : SimpleGraph α).edgeSet} (hef : e ≠ f) :
    Meets (e : Sym2 α) f ↔ Meets (φ e : Sym2 β) (φ f) := by
  have h := φ.map_rel_iff (a := e) (b := f)
  rw [lineGraph_adj_iff_exists, lineGraph_adj_iff_exists] at h
  have hne : φ e ≠ φ f := φ.injective.ne hef
  exact ⟨fun hm ↦ (h.mpr ⟨hef, hm⟩).2, fun hm ↦ (h.mp ⟨hne, hm⟩).2⟩

private theorem edge_ne {v y z : α} (hy : v ≠ y) (hz : v ≠ z) (hyz : y ≠ z) :
    edge hy ≠ edge hz := by
  intro h
  have := congrArg Subtype.val h
  simp only [coe_edge, Sym2.eq_iff] at this
  rcases this with ⟨-, h⟩ | ⟨-, h⟩
  · exact hyz h
  · exact hy h.symm

private theorem not_isDiag_coe (e : (⊤ : SimpleGraph β).edgeSet) : ¬(e : Sym2 β).IsDiag := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b => simpa using he

section Iso

variable [Fintype α]
  (φ : (⊤ : SimpleGraph α).lineGraph ≃g (⊤ : SimpleGraph β).lineGraph)

private theorem exists_notMem {s : Finset α} (hs : s.card < Fintype.card α) : ∃ x, x ∉ s := by
  classical
  by_contra! h
  exact (Finset.card_le_card (fun x _ ↦ h x) |>.trans_lt hs).ne (Finset.card_univ).symm

private theorem exists_ne_ne_ne (hα : 5 ≤ Fintype.card α) (a b c : α) :
    ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  classical
  obtain ⟨x, hx⟩ := exists_notMem (s := {a, b, c})
    ((Finset.card_le_three).trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact ⟨x, hx⟩

private theorem exists_ne_ne_ne_ne (hα : 5 ≤ Fintype.card α) (a b c d : α) :
    ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
  classical
  obtain ⟨x, hx⟩ := exists_notMem (s := {a, b, c, d})
    ((Finset.card_le_four).trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact ⟨x, hx⟩

/-- The star-clique step. For `|α| ≥ 5` the images of the edges at `v` pass through one vertex:
two of them meet in a single vertex `w`, and any third lies with them and a fourth in a clique
of size four of `L(K_β)`, which lies in a star (`exists_mem_of_four`). -/
theorem exists_forall_mem (hα : 5 ≤ Fintype.card α) (v : α) :
    ∃ w, ∀ x (h : v ≠ x), w ∈ (φ (edge h) : Sym2 β) := by
  obtain ⟨a, hav, -, -⟩ := exists_ne_ne_ne hα v v v
  obtain ⟨b, hbv, hba, -⟩ := exists_ne_ne_ne hα v a a
  have hva : v ≠ a := hav.symm
  have hvb : v ≠ b := hbv.symm
  have hab : edge hva ≠ edge hvb := edge_ne hva hvb (Ne.symm hba)
  obtain ⟨w, hwa, hwb⟩ := (meets_iff φ hab).mp ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  refine ⟨w, fun x hvx ↦ ?_⟩
  by_cases hxa : x = a
  · subst hxa
    exact hwa
  by_cases hxb : x = b
  · subst hxb
    exact hwb
  obtain ⟨d, hdv, hda, hdb, hdx⟩ := exists_ne_ne_ne_ne hα v a b x
  have hvd : v ≠ d := hdv.symm
  have hne : ∀ {y z : α} (hy : v ≠ y) (hz : v ≠ z), y ≠ z → edge hy ≠ edge hz :=
    fun hy hz hyz ↦ edge_ne hy hz hyz
  have hm : ∀ {y z : α} (hy : v ≠ y) (hz : v ≠ z), y ≠ z →
      Meets (φ (edge hy) : Sym2 β) (φ (edge hz)) := fun hy hz hyz ↦
    (meets_iff φ (hne hy hz hyz)).mp ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  have hi : ∀ {y z : α} (hy : v ≠ y) (hz : v ≠ z), y ≠ z →
      (φ (edge hy) : Sym2 β) ≠ φ (edge hz) := fun hy hz hyz h ↦
    hne hy hz hyz (φ.injective (Subtype.ext h))
  obtain ⟨w', hw'a, hw'b, hw'x, -⟩ := exists_mem_of_four (not_isDiag_coe _) (not_isDiag_coe _)
    (hi hva hvb (Ne.symm hba)) (hi hva hvx (Ne.symm hxa)) (hi hva hvd (Ne.symm hda))
    (hi hvb hvx (Ne.symm hxb)) (hi hvb hvd (Ne.symm hdb)) (hi hvx hvd (Ne.symm hdx))
    (hm hva hvb (Ne.symm hba)) (hm hva hvx (Ne.symm hxa)) (hm hva hvd (Ne.symm hda))
    (hm hvb hvx (Ne.symm hxb)) (hm hvb hvd (Ne.symm hdb)) (hm hvx hvd (Ne.symm hdx))
    (e₁ := (φ (edge hva) : Sym2 β)) (e₂ := (φ (edge hvb) : Sym2 β))
  rwa [eq_of_mem_of_mem (hi hva hvb (Ne.symm hba)) hw'a hw'b hwa hwb] at hw'x

/-- The vertex map `σ` of `φ`, `σ v` the common vertex of the images of the edges at `v`. -/
noncomputable def vertexMap (hα : 5 ≤ Fintype.card α) (v : α) : β :=
  (exists_forall_mem φ hα v).choose

/-- `σ v` lies on the image of every edge at `v`. -/
theorem vertexMap_mem (hα : 5 ≤ Fintype.card α) {v x : α} (h : v ≠ x) :
    vertexMap φ hα v ∈ (φ (edge h) : Sym2 β) :=
  (exists_forall_mem φ hα v).choose_spec x h

/-- `v ∈ e ↔ σ v ∈ φ e`. If `σ v ∈ φ(xy)` with `v ∉ xy`, take `z ∉ {v, x, y}`: then `φ(vz)` and
`φ(xy)` share `σ v`, so `vz` and `xy` share a vertex, which is false. -/
theorem mem_iff_mem (hα : 5 ≤ Fintype.card α) (v : α) (e : (⊤ : SimpleGraph α).edgeSet) :
    v ∈ (e : Sym2 α) ↔ vertexMap φ hα v ∈ (φ e : Sym2 β) := by
  obtain ⟨x, y, hxy, rfl⟩ := exists_eq_edge e
  constructor
  · intro hv
    rw [coe_edge, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact vertexMap_mem φ hα hxy
    · have h : edge hxy = edge (Ne.symm hxy) := Subtype.ext Sym2.eq_swap
      rw [h]
      exact vertexMap_mem φ hα _
  · intro hw
    by_contra hv
    rw [coe_edge, Sym2.mem_iff, not_or] at hv
    obtain ⟨z, hzv, hzx, hzy⟩ := exists_ne_ne_ne hα v x y
    have hvz : v ≠ z := hzv.symm
    have hne : edge hvz ≠ edge hxy := by
      intro h
      have := congrArg Subtype.val h
      simp only [coe_edge, Sym2.eq_iff] at this
      rcases this with ⟨h, -⟩ | ⟨h, -⟩
      · exact hv.1 h
      · exact hv.2 h
    obtain ⟨u, hu1, hu2⟩ := (meets_iff φ hne).mpr ⟨_, vertexMap_mem φ hα hvz, hw⟩
    simp only [coe_edge, Sym2.mem_iff] at hu1 hu2
    rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
    · exact hv.1 rfl
    · exact hv.2 rfl
    · exact hzx rfl
    · exact hzy rfl

/-- `σ` is injective: if `σ v = σ v'` with `v ≠ v'`, then `σ v'` lies on `φ(vx)` for `x ∉ {v, v'}`,
so `v' ∈ vx` by `mem_iff_mem`. -/
theorem vertexMap_injective (hα : 5 ≤ Fintype.card α) : Function.Injective (vertexMap φ hα) := by
  intro v v' h
  by_contra hvv
  obtain ⟨x, hxv, hxv', -⟩ := exists_ne_ne_ne hα v v' v'
  have hvx : v ≠ x := hxv.symm
  have hmem := vertexMap_mem φ hα hvx
  rw [h, ← mem_iff_mem, coe_edge, Sym2.mem_iff] at hmem
  rcases hmem with h' | h'
  · exact hvv h'.symm
  · exact hxv' h'.symm

/-- `φ(s(x, y)) = s(σ x, σ y)`, since both `σ x ≠ σ y` lie on `φ(s(x, y))`. -/
theorem coe_apply_eq_map (hα : 5 ≤ Fintype.card α) (e : (⊤ : SimpleGraph α).edgeSet) :
    (φ e : Sym2 β) = Sym2.map (vertexMap φ hα) e := by
  obtain ⟨x, y, hxy, rfl⟩ := exists_eq_edge e
  rw [coe_edge, Sym2.map_mk]
  exact ((Sym2.mem_and_mem_iff ((vertexMap_injective φ hα).ne hxy)).mp
    ⟨(mem_iff_mem φ hα x _).mp (Sym2.mem_mk_left _ _),
      (mem_iff_mem φ hα y _).mp (Sym2.mem_mk_right _ _)⟩)

/-- `σ` is surjective: for `w ≠ σ a`, the edge `s(w, σ a)` is `φ(s(x, y)) = s(σ x, σ y)`. -/
theorem vertexMap_surjective (hα : 5 ≤ Fintype.card α) :
    Function.Surjective (vertexMap φ hα) := by
  intro w
  obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  by_cases hw : w = vertexMap φ hα a
  · exact ⟨a, hw.symm⟩
  obtain ⟨x, y, hxy, he⟩ := exists_eq_edge (φ.symm (edge hw))
  have h := coe_apply_eq_map φ hα (φ.symm (edge hw))
  rw [φ.apply_symm_apply, he, coe_edge, coe_edge, Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨x, h.symm⟩
  · exact ⟨y, h.symm⟩

/-- **Star-clique Whitney.** For `|α| ≥ 5`, every isomorphism `φ : L(K_α) ≃ L(K_β)` of line graphs
of complete graphs is induced by a unique bijection `σ : α ≃ β`, `φ(s(a, b)) = s(σ a, σ b)`. The
maximal cliques of `L(K_α)` are the stars, of size `|α| - 1 ≥ 4`, and the triangles, of size `3`
(`exists_mem_of_four`), so `φ` maps stars into stars. This is the form of Whitney's theorem used
by Theorem 3.5 of `results/audit-conjectures-extend.md` (organize-archive ad11c88), as proposed in
`results/mine-audit-conjectures.md` §(b) (ce7eefd). -/
theorem exists_unique_equiv_of_iso (hα : 5 ≤ Fintype.card α) :
    ∃! σ : α ≃ β, ∀ e, (φ e : Sym2 β) = Sym2.map σ e := by
  refine ⟨Equiv.ofBijective _ ⟨vertexMap_injective φ hα, vertexMap_surjective φ hα⟩,
    coe_apply_eq_map φ hα, fun τ hτ ↦ Equiv.ext fun v ↦ ?_⟩
  obtain ⟨a, hav, -, -⟩ := exists_ne_ne_ne hα v v v
  obtain ⟨b, hbv, hba, -⟩ := exists_ne_ne_ne hα v a a
  have ha := (hτ (edge hav.symm)).symm.trans (coe_apply_eq_map φ hα _)
  have hb := (hτ (edge hbv.symm)).symm.trans (coe_apply_eq_map φ hα _)
  simp only [coe_edge, Sym2.map_mk, Sym2.eq_iff] at ha hb ⊢
  have hi := vertexMap_injective φ hα
  rcases ha with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact h
  rcases hb with ⟨h, -⟩ | ⟨h3, h4⟩
  · exact h
  exact absurd (hi (h1.symm.trans h3)) (Ne.symm hba)

end Iso

/-- **Target (i) of COD-305.** For `m ≥ 5`, every automorphism of the line graph of the complete
graph on `Fin m` is induced by a unique permutation of `Fin m`. Case `α = β = Fin m` of
`exists_unique_equiv_of_iso`, the star-clique form of Whitney's theorem of
`results/mine-audit-conjectures.md` §(b) (organize-archive ce7eefd). -/
theorem exists_unique_perm_of_aut {m : ℕ} (hm : 5 ≤ m)
    (φ : (⊤ : SimpleGraph (Fin m)).lineGraph ≃g (⊤ : SimpleGraph (Fin m)).lineGraph) :
    ∃! σ : Equiv.Perm (Fin m), ∀ e, (φ e : Sym2 (Fin m)) = Sym2.map σ e :=
  exists_unique_equiv_of_iso φ (by rwa [Fintype.card_fin])

end Pairing.LineGraphAut
