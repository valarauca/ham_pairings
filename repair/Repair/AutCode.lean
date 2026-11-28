import Repair.LineGraphAut
import Repair.Solids
import Suppression.Canonical

/-!
# The automorphism group of the fingerprint code (COD-305)

Let `|V| = 2n`, `φ(P) = rowW P` the fingerprints in `W V` (ham-spin c7b3809), `Φ = range φ`, and
`L_E = matchingStar E`. Theorem 3.5 of `results/audit-conjectures-extend.md` (organize-archive
ad11c88), verified in `results/audit-conjectures-factcheck-extend.md` row 18 (ad11c88), says
`Stab_(GL(W V))(Φ) = ρ(S_V)` for `n ≥ 4`, so the automorphisms of the code `C_n` come from `S_2n`.
Its proof uses Proposition 3.3 (the solids, `Repair.Solids`), which rests on Theorem 3.2 of the
source through the hypothesis `hsix`, and Whitney's theorem in the star-clique form of
`Repair.LineGraphAut`, as `results/mine-audit-conjectures.md` §(b) (ce7eefd) proposes.

* `edges X` : the `n` edges of a perfect matching (`card_edges`). `exists_subset_edges` : a partial
  matching extends (`exists_edgesOff_eq`, ham_pairings main 6f218d0).
* `isSolid_matchingStar` : `L_E` is a solid for `n - 3` edges `E` of a matching, by the count
  `card_filter_subset_edges` of the matchings through `E`. `IsSolid.exists_eq_of_mem` : given
  `hsix`, every solid through `φ(Y)` is such an `L_F` with `F ⊆ Y`.
* `subset_of_matchingStar_le` : inside one matching `L_E ≤ L_F` forces `F ⊆ E` for `|E| ≤ n - 2`.
* `exists_edgeMap_of_eq_four` : at `n = 4` the solids are the edge stars and `g L_e = L_(σ e)`.
* `exists_local` : for `n ≥ 5`, Whitney on `T(n)` at a matching `X`, with the planes
  `L_(X ∖ D)` as vertices (`exists_map_del_eq`) and adjacency "in a common solid"
  (`meets_iff_exists_isSolid`). `eq_of_le_card_inter` : the local maps agree along four-switch
  lines. `eq_of_mem_inter_of_glue` : they agree everywhere, by connectivity of the four-switch
  graph on the matchings through an edge.
* `exists_perm_of_edgeMap` : an edge map compatible with `π` keeps disjointness, so Whitney on
  `L(K_V)` gives `τ` with `π X = τ X`.
* `exists_eq_ρW_of_card_diffSet_le`, `forall_exists_rowW_iff` : Theorem 3.5 given `hsix`.

`hsix` is the bound `card_diffSet_smul_le` applied to the collinear-triple classification
`rowW_add_add_eq_zero_iff` (`clifford/Clifford/CollinearTriples.lean`, ham-spin c7b3809).
-/

namespace Pairing.PerfectMatching

open Finset Module

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

section Edges

/-- The edges `s(v, X(v))` of a perfect matching, as a finset. -/
def edges (X : PerfectMatching V) : Finset (Sym2 V) :=
  univ.image fun v ↦ s(v, X.mate v)

/-- `s(v, X(v))` is an edge of `X`. -/
theorem mk_mem_edges (X : PerfectMatching V) (v : V) : s(v, X.mate v) ∈ edges X :=
  mem_image_of_mem _ (mem_univ v)

/-- `edges X` is the edge set of `X.toGraph`. -/
theorem mem_edges {X : PerfectMatching V} {e : Sym2 V} : e ∈ edges X ↔ e ∈ X.toGraph.edgeSet := by
  constructor
  · intro he
    obtain ⟨v, -, rfl⟩ := mem_image.mp he
    rw [SimpleGraph.mem_edgeSet, toGraph_adj]
  · intro he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet, toGraph_adj] at he
      rw [← he]
      exact mk_mem_edges X a

/-- `edges X` as a set is the edge set of `X.toGraph`. -/
theorem coe_edges (X : PerfectMatching V) : (edges X : Set (Sym2 V)) = X.toGraph.edgeSet :=
  Set.ext fun _ ↦ mem_edges

/-- `s(a, b)` is an edge of `X` iff `X(a) = b`. -/
theorem mk_mem_edges_iff {X : PerfectMatching V} {a b : V} : s(a, b) ∈ edges X ↔ X.mate a = b := by
  rw [mem_edges, SimpleGraph.mem_edgeSet, toGraph_adj]

/-- A perfect matching of `2n` vertices has `n` edges. -/
theorem card_edges (hV : Fintype.card V = 2 * n) (X : PerfectMatching V) : #(edges X) = n := by
  have h := card_filter_mem_eq X (E := edges X) (coe_edges X).le
  rw [filter_true_of_mem fun v _ ↦ mk_mem_edges X v, card_univ, hV] at h
  omega

/-- Edges of a matching are not loops. -/
theorem not_isDiag_of_mem_edges {X : PerfectMatching V} {e : Sym2 V} (he : e ∈ edges X) :
    ¬e.IsDiag := by
  obtain ⟨v, -, rfl⟩ := mem_image.mp he
  rw [Sym2.mk_isDiag_iff]
  exact (X.mate_ne v).symm

/-- An edge of `X` through `v` is `s(v, X(v))`. -/
theorem eq_mk_of_mem_edges {X : PerfectMatching V} {e : Sym2 V} (he : e ∈ edges X) {v : V}
    (hv : v ∈ e) : e = s(v, X.mate v) := by
  obtain ⟨u, -, rfl⟩ := mem_image.mp he
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · rfl
  · rw [mate_mate, Sym2.eq_swap]

/-- Two edges of one matching that share a vertex are equal. -/
theorem eq_of_mem_edges_of_mem {X : PerfectMatching V} {e f : Sym2 V} (he : e ∈ edges X)
    (hf : f ∈ edges X) {v : V} (hve : v ∈ e) (hvf : v ∈ f) : e = f :=
  (eq_mk_of_mem_edges he hve).trans (eq_mk_of_mem_edges hf hvf).symm

/-- A perfect matching is determined by its edges. -/
theorem eq_of_edges_subset {X Y : PerfectMatching V} (h : edges X ⊆ edges Y) : X = Y := by
  ext v
  exact (mk_mem_edges_iff.mp (h (mk_mem_edges X v))).symm

/-- The edges of `τX` are the images of the edges of `X`. -/
theorem edges_smul (τ : Equiv.Perm V) (X : PerfectMatching V) :
    edges (τ • X) = (edges X).image (Sym2.map τ) := by
  ext e
  simp only [edges, mem_image, mem_univ, true_and, exists_exists_eq_and, Sym2.map_mk, smul_mate]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨τ⁻¹ v, by simp⟩
  · rintro ⟨v, rfl⟩
    exact ⟨τ v, by simp⟩

/-- Every partial matching lies in a perfect matching (`exists_edgesOff_eq`, ham_pairings main
6f218d0). -/
theorem exists_subset_edges (hV : Fintype.card V = 2 * n) {E : Finset (Sym2 V)}
    (hE : IsPartialMatching E) : ∃ P : PerfectMatching V, E ⊆ edges P := by
  obtain ⟨P, -, hP⟩ := exists_edgesOff_eq ⟨n, by omega⟩ hE
  refine ⟨P, fun e he ↦ ?_⟩
  rw [← hP] at he
  obtain ⟨v, -, rfl⟩ := mem_image.mp he
  exact mk_mem_edges P v

/-- Every edge lies in a perfect matching. -/
theorem exists_mem_edges (hV : Fintype.card V = 2 * n) {e : Sym2 V} (he : ¬e.IsDiag) :
    ∃ P : PerfectMatching V, e ∈ edges P := by
  obtain ⟨P, hP⟩ := exists_subset_edges hV (E := {e}) ⟨by simpa using he, by simp⟩
  exact ⟨P, hP (mem_singleton_self e)⟩

/-- Two disjoint edges lie in a perfect matching. -/
theorem exists_mem_edges_of_disjoint (hV : Fintype.card V = 2 * n) {e f : Sym2 V}
    (he : ¬e.IsDiag) (hf : ¬f.IsDiag) (hef : ∀ v ∈ e, v ∉ f) :
    ∃ P : PerfectMatching V, e ∈ edges P ∧ f ∈ edges P := by
  obtain ⟨P, hP⟩ := exists_subset_edges hV (E := {e, f}) ⟨by
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨he, hf⟩, by
    intro x hx y hy v hvx hvy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact absurd hvy (hef v hvx)
    · exact absurd hvx (hef v hvy)
    · rfl⟩
  exact ⟨P, hP (by simp), hP (by simp)⟩

end Edges

section Stars

/-- A finset of edges of `X` is a subset of the edge set of `X.toGraph`. -/
theorem coe_subset_edgeSet {X : PerfectMatching V} {E : Finset (Sym2 V)} (hE : E ⊆ edges X) :
    (E : Set (Sym2 V)) ⊆ X.toGraph.edgeSet :=
  (coe_subset.mpr hE).trans (coe_edges X).le

/-- `L_(E ∪ F) = L_E ∩ L_F`. -/
theorem matchingStar_union (E F : Finset (Sym2 V)) :
    matchingStar ((E ∪ F : Finset (Sym2 V)) : Set (Sym2 V)) =
      matchingStar (E : Set (Sym2 V)) ⊓ matchingStar (F : Set (Sym2 V)) := by
  ext x
  simp only [Submodule.mem_inf, mem_matchingStar, coe_union, Set.mem_union, mem_coe]
  constructor
  · intro h
    exact ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩
  · rintro ⟨h1, h2⟩ e (he | he)
    exacts [h1 e he, h2 e he]

/-- For `E ⊆ edges R`, `φ(Y) ∈ L_E` iff `E ⊆ edges Y` (`rowW_mem_matchingStar_iff`, ham-spin
c7b3809). -/
theorem rowW_mem_matchingStar_iff' (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    {R : PerfectMatching V} {E : Finset (Sym2 V)} (hE : E ⊆ edges R) (Y : PerfectMatching V) :
    rowW Y ∈ matchingStar (E : Set (Sym2 V)) ↔ E ⊆ edges Y := by
  rw [rowW_mem_matchingStar_iff hV hn Y fun e he ↦ not_isDiag_of_mem_edges (hE he), ← coe_edges,
    coe_subset]

/-- `dim L_X ≤ 1` for a perfect matching `X`, since `L_X ≤ L_(X ∖ f)` and `dim L_(X ∖ f) = 1`
(`finrank_matchingStar`). -/
theorem finrank_matchingStar_edges_le (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    (X : PerfectMatching V) : finrank F₂ (matchingStar (edges X : Set (Sym2 V))) ≤ 1 := by
  obtain ⟨f, hf⟩ : (edges X).Nonempty := card_pos.mp (by rw [card_edges hV]; omega)
  have h := finrank_matchingStar hV hn X (E := (edges X).erase f)
    (coe_subset_edgeSet (erase_subset f _)) (by rw [card_erase_of_mem hf, card_edges hV])
  rw [card_erase_of_mem hf, card_edges hV, Nat.sub_self, pow_zero] at h
  exact h ▸ Submodule.finrank_mono (matchingStar_anti (coe_subset.mpr (erase_subset f _)))

/-- Within one matching `X`, `L_E ≤ L_F` forces `F ⊆ E` when `|E| + 2 ≤ n`: an edge `f ∈ F ∖ E`
would give `L_E ≤ L_(E ∪ f)`, of half the dimension (`finrank_matchingStar`). -/
theorem subset_of_matchingStar_le (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    {X : PerfectMatching V} {E F : Finset (Sym2 V)} (hE : E ⊆ edges X) (hF : F ⊆ edges X)
    (hcard : #E + 2 ≤ n) (h : matchingStar (E : Set (Sym2 V)) ≤ matchingStar (F : Set (Sym2 V))) :
    F ⊆ E := by
  intro f hf
  by_contra hfE
  have h1 : matchingStar (E : Set (Sym2 V)) ≤
      matchingStar ((insert f E : Finset (Sym2 V)) : Set (Sym2 V)) := by
    intro x hx
    have hxF := h hx
    rw [mem_matchingStar] at hx hxF ⊢
    intro e he
    rw [coe_insert, Set.mem_insert_iff] at he
    rcases he with rfl | he
    · exact hxF _ hf
    · exact hx e he
  have h2 := Submodule.finrank_mono h1
  have hci : #(insert f E) = #E + 1 := card_insert_of_notMem hfE
  have hc1 : #(insert f E) ≤ n - 1 := by rw [hci]; omega
  have hc2 : #E ≤ n - 1 := by omega
  have d1 := finrank_matchingStar hV hn X (coe_subset_edgeSet (insert_subset (hF hf) hE)) hc1
  have d2 := finrank_matchingStar hV hn X (coe_subset_edgeSet hE) hc2
  rw [d1, d2, hci] at h2
  have hlt : n - 1 - (#E + 1) < n - 1 - #E := by omega
  exact absurd h2 (not_le.mpr (Nat.pow_lt_pow_right (by norm_num) hlt))

/-- The matchings containing `|E|` edges of `R` number `(2(n - |E|) - 1)!!`: they agree with `R`
off the `2(n - |E|)` vertices that `E` leaves uncovered (`glueEquiv`, ham_pairings main
6f218d0). -/
theorem card_filter_subset_edges (hV : Fintype.card V = 2 * n) (R : PerfectMatching V)
    {E : Finset (Sym2 V)} (hE : E ⊆ edges R) :
    #(univ.filter fun Y : PerfectMatching V ↦ E ⊆ edges Y) =
      Nat.doubleFactorial (2 * (n - #E) - 1) := by
  set A := univ.filter fun v ↦ s(v, R.mate v) ∉ E with hAdef
  have hA : ∀ v ∈ A, R.mate v ∈ A := by
    intro v hv
    simp only [A, mem_filter, mem_univ, true_and] at hv ⊢
    rwa [mate_mate, Sym2.eq_swap]
  have hiff : ∀ Y : PerfectMatching V, E ⊆ edges Y ↔ ∀ v ∉ A, Y.mate v = R.mate v := by
    intro Y
    constructor
    · intro h v hv
      simp only [A, mem_filter, mem_univ, true_and, not_not] at hv
      exact mk_mem_edges_iff.mp (h hv)
    · intro h e he
      obtain ⟨v, -, rfl⟩ := mem_image.mp (hE he)
      have hv : v ∉ A := by
        simp only [A, mem_filter, mem_univ, true_and, not_not]
        exact he
      rw [← h v hv]
      exact mk_mem_edges Y v
  have hcardA : Fintype.card A = 2 * (n - #E) := by
    rw [Fintype.card_coe]
    have h1 := card_filter_mem_eq R (E := E) (coe_subset_edgeSet hE)
    have h2 := card_filter_add_card_filter_not (s := univ) (fun v ↦ s(v, R.mate v) ∈ E)
    rw [card_univ, hV] at h2
    have : #E ≤ n := card_edges hV R ▸ card_le_card hE
    simp only [A]
    omega
  rw [← card_eq_doubleFactorial hcardA, Fintype.card_congr (glueEquiv R A hA),
    ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight hiff)

private theorem card_filter_mem' (M : Submodule F₂ (W V)) [Fintype (W V)]
    [DecidablePred (· ∈ M)] : #(univ.filter (· ∈ M)) = 2 ^ finrank F₂ M := by
  classical
  rw [← Fintype.card_subtype]
  have h := Module.card_eq_pow_finrank (K := F₂) (V := M)
  rw [ZMod.card] at h
  convert h

end Stars

section Solid

/-- A solid: a 4-dimensional subspace `U` of `W V` with `U ∖ 0 ⊆ Φ`. -/
def IsSolid (U : Submodule F₂ (W V)) : Prop :=
  finrank F₂ U = 4 ∧ ∀ x ∈ U, x ≠ 0 → ∃ P, rowW P = x

/-- `L_E` is a solid for `n - 3` edges `E` of a matching. It has dimension `4`
(`finrank_matchingStar`) and holds the `5!! = 15` fingerprints of the matchings through `E`
(`card_filter_subset_edges`), which are all its nonzero vectors. This is the easy half of
Proposition 3.3 of `results/audit-conjectures-extend.md` (organize-archive ad11c88). -/
theorem isSolid_matchingStar (hV : Fintype.card V = 2 * n) (hn3 : 3 ≤ n) {R : PerfectMatching V}
    {E : Finset (Sym2 V)} (hE : E ⊆ edges R) (hcard : #E = n - 3) :
    IsSolid (matchingStar (E : Set (Sym2 V))) := by
  classical
  have hn : 1 ≤ n := by omega
  have hdim : finrank F₂ (matchingStar (E : Set (Sym2 V))) = 4 := by
    rw [finrank_matchingStar hV hn R (coe_subset_edgeSet hE) (by omega), hcard,
      show n - 1 - (n - 3) = 2 by omega]
    norm_num
  refine ⟨hdim, fun x hx hx0 ↦ ?_⟩
  set T := univ.filter fun Y : PerfectMatching V ↦ E ⊆ edges Y
  have hT : #T = 15 := by
    rw [card_filter_subset_edges hV R hE, hcard, show 2 * (n - (n - 3)) - 1 = 5 by omega]
    rfl
  have hsub : T.image rowW ⊆ (univ.filter (· ∈ matchingStar (E : Set (Sym2 V)))).erase 0 := by
    intro y hy
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hy
    refine mem_erase.mpr ⟨rowW_ne_zero hV hn Y, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact (rowW_mem_matchingStar_iff' hV hn hE Y).mpr (mem_filter.mp hY).2
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, zero_mem _⟩), card_filter_mem', hdim,
      card_image_of_injective _ (rowW_injective hV hn), hT]
    norm_num)
  have hx' : x ∈ T.image rowW := by
    rw [heq]
    exact mem_erase.mpr ⟨hx0, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  obtain ⟨Y, -, rfl⟩ := mem_image.mp hx'
  exact ⟨Y, rfl⟩

/-- A linear automorphism `g` with `g(Φ) ⊆ Φ` maps solids to solids. -/
theorem IsSolid.map {g : W V ≃ₗ[F₂] W V} (hg : ∀ P, ∃ Q, g (rowW P) = rowW Q)
    {U : Submodule F₂ (W V)} (hU : IsSolid U) : IsSolid (U.map (g : W V →ₗ[F₂] W V)) := by
  refine ⟨(LinearEquiv.finrank_map_eq g U).trans hU.1, fun y hy hy0 ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  have hx0 : x ≠ 0 := fun h ↦ hy0 (by rw [h, map_zero])
  obtain ⟨P, rfl⟩ := hU.2 x hx hx0
  obtain ⟨Q, hQ⟩ := hg P
  exact ⟨Q, hQ.symm⟩

/-- Proposition 3.3 of `results/audit-conjectures-extend.md` (organize-archive ad11c88) in the
`edges` form, given `hsix` (`exists_eq_matchingStar_of_card_diffSet_le`). -/
theorem IsSolid.exists_eq (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    (hsix : ∀ X Y Z : PerfectMatching V, rowW X + rowW Y + rowW Z = 0 → #(diffSet X Y) ≤ 6)
    {U : Submodule F₂ (W V)} (hU : IsSolid U) :
    ∃ R : PerfectMatching V, ∃ E : Finset (Sym2 V), E ⊆ edges R ∧ #E = n - 3 ∧
      U = matchingStar (E : Set (Sym2 V)) := by
  obtain ⟨R, E, hE, hcard, hUE⟩ := exists_eq_matchingStar_of_card_diffSet_le hV hn hsix hU.1 hU.2
  refine ⟨R, E, fun e he ↦ mem_edges.mpr (hE he), hcard, hUE⟩

/-- A solid through `φ(Y)` is `L_F` for `n - 3` edges `F` of `Y`. -/
theorem IsSolid.exists_eq_of_mem (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    (hsix : ∀ X Y Z : PerfectMatching V, rowW X + rowW Y + rowW Z = 0 → #(diffSet X Y) ≤ 6)
    {U : Submodule F₂ (W V)} (hU : IsSolid U) {Y : PerfectMatching V} (hY : rowW Y ∈ U) :
    ∃ F : Finset (Sym2 V), F ⊆ edges Y ∧ #F = n - 3 ∧ U = matchingStar (F : Set (Sym2 V)) := by
  obtain ⟨R, E, hE, hcard, rfl⟩ := hU.exists_eq hV hn hsix
  exact ⟨E, (rowW_mem_matchingStar_iff' hV hn hE Y).mp hY, hcard, rfl⟩

end Solid

section Map

variable {g : W V ≃ₗ[F₂] W V} (hg : ∀ P, ∃ Q, g (rowW P) = rowW Q)
include hg

/-- The permutation `π` of the matchings induced by `g`, `φ(π X) = g φ(X)`. -/
noncomputable def matchingMap (P : PerfectMatching V) : PerfectMatching V :=
  (hg P).choose

/-- `φ(π P) = g φ(P)`. -/
theorem rowW_matchingMap (P : PerfectMatching V) : rowW (matchingMap hg P) = g (rowW P) :=
  (hg P).choose_spec.symm

/-- `π` is injective, since `g` and `φ` are (`rowW_injective`, ham-spin c7b3809). -/
theorem matchingMap_injective (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n) :
    Function.Injective (matchingMap hg) := fun P Q h ↦
  rowW_injective hV hn (g.injective (by rw [← rowW_matchingMap hg, ← rowW_matchingMap hg, h]))

/-- `π` is a permutation of the finite set of matchings. -/
theorem matchingMap_surjective (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n) :
    Function.Surjective (matchingMap hg) :=
  Finite.surjective_of_injective (matchingMap_injective hg hV hn)

/-- `g⁻¹` maps fingerprints to fingerprints too. -/
theorem symm_rowW (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n) (Q : PerfectMatching V) :
    ∃ P, g.symm (rowW Q) = rowW P := by
  obtain ⟨P, rfl⟩ := matchingMap_surjective hg hV hn Q
  exact ⟨P, by rw [rowW_matchingMap, LinearEquiv.symm_apply_apply]⟩

end Map

section Final

omit [Fintype V] [DecidableEq V] in
/-- The edges of `K_V` are the non-diagonal elements of `Sym2 V`. -/
theorem mem_edgeSet_top_iff {e : Sym2 V} : e ∈ (⊤ : SimpleGraph V).edgeSet ↔ ¬e.IsDiag := by
  induction e using Sym2.ind with
  | h a b => simp

/-- The last step of Theorem 3.5 of `results/audit-conjectures-extend.md` (organize-archive
ad11c88). Let `π` permute the matchings and let `σ` map the edges of each `X` injectively into the
edges of `π X`. Then `σ` permutes the edges of `K_V` and keeps disjointness both ways, since two
disjoint edges lie in one matching. So it is an automorphism of `L(K_V)`, induced by some
`τ ∈ S_V` (`LineGraphAut.exists_unique_equiv_of_iso`, the star-clique Whitney), and
`π X = τ X`. -/
theorem exists_perm_of_edgeMap (hV : Fintype.card V = 2 * n) (hn3 : 3 ≤ n)
    {π : PerfectMatching V → PerfectMatching V} (hπ : Function.Surjective π)
    (σ : Sym2 V → Sym2 V) (hσ : ∀ X, ∀ e ∈ edges X, σ e ∈ edges (π X))
    (hinj : ∀ X : PerfectMatching V, Set.InjOn σ (edges X : Set (Sym2 V))) :
    ∃ τ : Equiv.Perm V, ∀ X, π X = τ • X := by
  classical
  have himage : ∀ X, (edges X).image σ = edges (π X) := fun X ↦
    eq_of_subset_of_card_le (fun e he ↦ by
      obtain ⟨f, hf, rfl⟩ := mem_image.mp he
      exact hσ X f hf)
      (by rw [card_image_of_injOn (hinj X), card_edges hV, card_edges hV])
  have hnd : ∀ e, ¬e.IsDiag → ¬(σ e).IsDiag := fun e he ↦ by
    obtain ⟨X, hX⟩ := exists_mem_edges hV he
    exact not_isDiag_of_mem_edges (hσ X e hX)
  set N := (univ : Finset (Sym2 V)).filter fun e ↦ ¬e.IsDiag with hNdef
  have hpre : ∀ e, ¬e.IsDiag → ∃ X, ∃ f ∈ edges X, σ f = e := fun e he ↦ by
    obtain ⟨Z, hZ⟩ := exists_mem_edges hV he
    obtain ⟨X, rfl⟩ := hπ Z
    rw [← himage X] at hZ
    obtain ⟨f, hf, hfe⟩ := mem_image.mp hZ
    exact ⟨X, f, hf, hfe⟩
  have hinjN : Set.InjOn σ N := by
    refine injOn_of_card_image_eq (le_antisymm card_image_le (card_le_card fun e he ↦ ?_))
    obtain ⟨X, f, hf, rfl⟩ := hpre e (mem_filter.mp he).2
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, not_isDiag_of_mem_edges hf⟩)
  have hmemN : ∀ {e}, ¬e.IsDiag → e ∈ N := fun he ↦ mem_filter.mpr ⟨mem_univ _, he⟩
  have hmeet : ∀ e f, ¬e.IsDiag → ¬f.IsDiag → e ≠ f →
      (LineGraphAut.Meets e f ↔ LineGraphAut.Meets (σ e) (σ f)) := by
    intro e f he hf hef
    have hσef : σ e ≠ σ f := fun h ↦ hef (hinjN (hmemN he) (hmemN hf) h)
    constructor
    · intro hm
      by_contra hm'
      obtain ⟨Z, hZe, hZf⟩ := exists_mem_edges_of_disjoint hV (hnd e he) (hnd f hf)
        fun v hv hv' ↦ hm' ⟨v, hv, hv'⟩
      obtain ⟨X, rfl⟩ := hπ Z
      rw [← himage X] at hZe hZf
      obtain ⟨x, hx, hxe⟩ := mem_image.mp hZe
      obtain ⟨y, hy, hyf⟩ := mem_image.mp hZf
      have hx' := hinjN (hmemN (not_isDiag_of_mem_edges hx)) (hmemN he) hxe
      have hy' := hinjN (hmemN (not_isDiag_of_mem_edges hy)) (hmemN hf) hyf
      subst hx' hy'
      obtain ⟨v, hv, hv'⟩ := hm
      exact hef (eq_of_mem_edges_of_mem hx hy hv hv')
    · intro hm
      by_contra hm'
      obtain ⟨X, hXe, hXf⟩ := exists_mem_edges_of_disjoint hV he hf
        fun v hv hv' ↦ hm' ⟨v, hv, hv'⟩
      obtain ⟨v, hv, hv'⟩ := hm
      exact hσef (eq_of_mem_edges_of_mem (hσ X e hXe) (hσ X f hXf) hv hv')
  let F : (⊤ : SimpleGraph V).edgeSet → (⊤ : SimpleGraph V).edgeSet := fun e ↦
    ⟨σ e, mem_edgeSet_top_iff.mpr (hnd e (mem_edgeSet_top_iff.mp e.2))⟩
  have hFinj : Function.Injective F := fun e f h ↦ Subtype.ext
    (hinjN (hmemN (mem_edgeSet_top_iff.mp e.2)) (hmemN (mem_edgeSet_top_iff.mp f.2))
      (congrArg Subtype.val h))
  have hFsurj : Function.Surjective F := fun e ↦ by
    obtain ⟨X, f, hf, hfe⟩ := hpre e (mem_edgeSet_top_iff.mp e.2)
    exact ⟨⟨f, mem_edgeSet_top_iff.mpr (not_isDiag_of_mem_edges hf)⟩, Subtype.ext hfe⟩
  let φ : (⊤ : SimpleGraph V).lineGraph ≃g (⊤ : SimpleGraph V).lineGraph :=
    { toEquiv := Equiv.ofBijective F ⟨hFinj, hFsurj⟩
      map_rel_iff' := by
        intro a b
        change (⊤ : SimpleGraph V).lineGraph.Adj (F a) (F b) ↔ (⊤ : SimpleGraph V).lineGraph.Adj a b
        rw [SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.lineGraph_adj_iff_exists,
          hFinj.ne_iff]
        constructor
        · rintro ⟨hne, hm⟩
          exact ⟨hne, (hmeet a b (mem_edgeSet_top_iff.mp a.2) (mem_edgeSet_top_iff.mp b.2)
            fun h ↦ hne (Subtype.ext h)).mpr hm⟩
        · rintro ⟨hne, hm⟩
          exact ⟨hne, (hmeet a b (mem_edgeSet_top_iff.mp a.2) (mem_edgeSet_top_iff.mp b.2)
            fun h ↦ hne (Subtype.ext h)).mp hm⟩ }
  obtain ⟨τ, hτ, -⟩ := LineGraphAut.exists_unique_equiv_of_iso φ (by rw [hV]; omega)
  refine ⟨τ, fun X ↦ (eq_of_edges_subset ?_).symm⟩
  rw [edges_smul, ← himage X]
  intro e he
  obtain ⟨f, hf, rfl⟩ := mem_image.mp he
  have h := hτ ⟨f, mem_edgeSet_top_iff.mpr (not_isDiag_of_mem_edges hf)⟩
  exact mem_image.mpr ⟨f, hf, h⟩

end Final

section Rel

/-- The star-clique Whitney theorem in relational form. A relation `r` between the edges of `K_α`
and of `K_β` that is a bijection on non-diagonal edges and keeps "share a vertex" both ways is
induced by a bijection `α ≃ β` (`LineGraphAut.exists_unique_equiv_of_iso`). -/
theorem LineGraphAut.exists_equiv_of_rel {α β : Type*} [Fintype α] (hα : 5 ≤ Fintype.card α)
    (r : Sym2 α → Sym2 β → Prop) (h1 : ∀ D, ¬D.IsDiag → ∃ D', ¬D'.IsDiag ∧ r D D')
    (h2 : ∀ D D₁ D₂, ¬D₁.IsDiag → ¬D₂.IsDiag → r D D₁ → r D D₂ → D₁ = D₂)
    (h3 : ∀ D', ¬D'.IsDiag → ∃ D, ¬D.IsDiag ∧ r D D')
    (h4 : ∀ D₁ D₂ D', ¬D₁.IsDiag → ¬D₂.IsDiag → r D₁ D' → r D₂ D' → D₁ = D₂)
    (h5 : ∀ D E D' E', ¬D.IsDiag → ¬E.IsDiag → ¬D'.IsDiag → ¬E'.IsDiag → D ≠ E → r D D' →
      r E E' → (LineGraphAut.Meets D E ↔ LineGraphAut.Meets D' E')) :
    ∃ σ : α ≃ β, ∀ D D', ¬D.IsDiag → ¬D'.IsDiag → r D D' → D' = Sym2.map σ D := by
  have hex : ∀ D : (⊤ : SimpleGraph α).edgeSet, ∃ D' : (⊤ : SimpleGraph β).edgeSet,
      r (D : Sym2 α) D' := fun D ↦ by
    obtain ⟨D', hD', hr⟩ := h1 D (mem_edgeSet_top_iff.mp D.2)
    exact ⟨⟨D', mem_edgeSet_top_iff.mpr hD'⟩, hr⟩
  choose F hF using hex
  have hnd : ∀ D : (⊤ : SimpleGraph α).edgeSet, ¬(D : Sym2 α).IsDiag := fun D ↦
    mem_edgeSet_top_iff.mp D.2
  have hnd' : ∀ D : (⊤ : SimpleGraph β).edgeSet, ¬(D : Sym2 β).IsDiag := fun D ↦
    mem_edgeSet_top_iff.mp D.2
  have hFinj : Function.Injective F := fun D₁ D₂ h ↦ Subtype.ext
    (h4 _ _ _ (hnd D₁) (hnd D₂) (hF D₁) (h ▸ hF D₂))
  have hFsurj : Function.Surjective F := fun D' ↦ by
    obtain ⟨D, hD, hr⟩ := h3 D' (hnd' D')
    exact ⟨⟨D, mem_edgeSet_top_iff.mpr hD⟩,
      Subtype.ext (h2 _ _ _ (hnd' _) (hnd' D') (hF ⟨D, mem_edgeSet_top_iff.mpr hD⟩) hr)⟩
  let φ : (⊤ : SimpleGraph α).lineGraph ≃g (⊤ : SimpleGraph β).lineGraph :=
    { toEquiv := Equiv.ofBijective F ⟨hFinj, hFsurj⟩
      map_rel_iff' := by
        intro a b
        change (⊤ : SimpleGraph β).lineGraph.Adj (F a) (F b) ↔ (⊤ : SimpleGraph α).lineGraph.Adj a b
        rw [SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.lineGraph_adj_iff_exists,
          hFinj.ne_iff]
        constructor
        · rintro ⟨hne, hm⟩
          exact ⟨hne, (h5 _ _ _ _ (hnd a) (hnd b) (hnd' _) (hnd' _) (fun h ↦ hne (Subtype.ext h))
            (hF a) (hF b)).mpr hm⟩
        · rintro ⟨hne, hm⟩
          exact ⟨hne, (h5 _ _ _ _ (hnd a) (hnd b) (hnd' _) (hnd' _) (fun h ↦ hne (Subtype.ext h))
            (hF a) (hF b)).mp hm⟩ }
  obtain ⟨σ, hσ, -⟩ := LineGraphAut.exists_unique_equiv_of_iso φ hα
  refine ⟨σ, fun D D' hD hD' hr ↦ ?_⟩
  have h := hσ ⟨D, mem_edgeSet_top_iff.mpr hD⟩
  rw [← h2 _ _ _ (hnd' _) hD' (hF ⟨D, mem_edgeSet_top_iff.mpr hD⟩) hr]
  exact h

end Rel

section Pairs

variable {X : PerfectMatching V}

/-- The two edges of `X` named by a pair `D` of edges of `X`. -/
def pairEdges (D : Sym2 ↥(edges X)) : Finset (Sym2 V) :=
  (D.map Subtype.val).toFinset

/-- The edges of `X` outside the pair `D`, the `n - 2` common edges of the four-switch line
`ℓ_X D` of Theorem 3.5 of `results/audit-conjectures-extend.md` (organize-archive ad11c88). -/
def del (D : Sym2 ↥(edges X)) : Finset (Sym2 V) :=
  edges X \ pairEdges D

/-- The edges named by `D` are the values of its two members. -/
theorem mem_pairEdges {D : Sym2 ↥(edges X)} {e : Sym2 V} :
    e ∈ pairEdges D ↔ ∃ a ∈ D, (a : Sym2 V) = e := by
  rw [pairEdges, Sym2.mem_toFinset, Sym2.mem_map]

/-- `pairEdges s(a, b) = {a, b}`. -/
theorem pairEdges_mk (a b : ↥(edges X)) :
    pairEdges s(a, b) = ({(a : Sym2 V), (b : Sym2 V)} : Finset (Sym2 V)) := by
  ext e
  rw [mem_pairEdges, mem_insert, mem_singleton]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rcases Sym2.mem_iff.mp hc with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨a, Sym2.mem_mk_left _ _, rfl⟩
    · exact ⟨b, Sym2.mem_mk_right _ _, rfl⟩

/-- The edges named by `D` are edges of `X`. -/
theorem pairEdges_subset (D : Sym2 ↥(edges X)) : pairEdges D ⊆ edges X := fun e he ↦ by
  obtain ⟨a, -, rfl⟩ := mem_pairEdges.mp he
  exact a.2

/-- `X ∖ D` is a set of edges of `X`. -/
theorem del_subset (D : Sym2 ↥(edges X)) : del D ⊆ edges X :=
  sdiff_subset

/-- A non-diagonal pair names two edges. -/
theorem card_pairEdges {D : Sym2 ↥(edges X)} (hD : ¬D.IsDiag) : #(pairEdges D) = 2 := by
  induction D using Sym2.ind with
  | h a b =>
    rw [pairEdges_mk, card_pair]
    exact fun h ↦ hD (Sym2.mk_isDiag_iff.mpr (Subtype.ext h))

/-- `X ∖ D` has `n - 2` edges for a non-diagonal pair `D`. -/
theorem card_del (hV : Fintype.card V = 2 * n) {D : Sym2 ↥(edges X)} (hD : ¬D.IsDiag) :
    #(del D) = n - 2 := by
  rw [del, card_sdiff_of_subset (pairEdges_subset D), card_pairEdges hD, card_edges hV]

/-- A non-diagonal pair is determined by the edges it names. -/
theorem pairEdges_injective {D₁ D₂ : Sym2 ↥(edges X)} (hD₁ : ¬D₁.IsDiag)
    (h : pairEdges D₁ = pairEdges D₂) : D₁ = D₂ := by
  induction D₁ using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := fun h ↦ hD₁ (Sym2.mk_isDiag_iff.mpr h)
    have hmem : ∀ c : ↥(edges X), (c : Sym2 V) ∈ pairEdges s(a, b) → c ∈ D₂ := fun c hc ↦ by
      rw [h] at hc
      obtain ⟨d, hd, hdc⟩ := mem_pairEdges.mp hc
      rwa [← Subtype.ext hdc]
    exact ((Sym2.mem_and_mem_iff hab).mp ⟨hmem a (by rw [pairEdges_mk]; simp),
      hmem b (by rw [pairEdges_mk]; simp)⟩).symm

/-- A non-diagonal pair `D` is determined by `X ∖ D`. -/
theorem del_injective {D₁ D₂ : Sym2 ↥(edges X)} (hD₁ : ¬D₁.IsDiag) (h : del D₁ = del D₂) :
    D₁ = D₂ := by
  refine pairEdges_injective hD₁ ?_
  rw [← Finset.sdiff_sdiff_eq_self (pairEdges_subset D₁),
    ← Finset.sdiff_sdiff_eq_self (pairEdges_subset D₂)]
  exact congrArg (edges X \ ·) h

end Pairs

section Local

variable (hsix : ∀ X Y Z : PerfectMatching V, rowW X + rowW Y + rowW Z = 0 → #(diffSet X Y) ≤ 6)
include hsix

omit hsix in
/-- Two pairs `D₁, D₂` of edges of `X` with `L_(X ∖ D₁) = L_(X ∖ D₂)` are equal. -/
theorem del_eq_of_matchingStar_eq (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    {X : PerfectMatching V} {D₁ D₂ : Sym2 ↥(edges X)} (hD₁ : ¬D₁.IsDiag) (hD₂ : ¬D₂.IsDiag)
    (h : matchingStar (del D₁ : Set (Sym2 V)) = matchingStar (del D₂ : Set (Sym2 V))) :
    D₁ = D₂ := by
  have hc₁ := card_del hV hD₁
  have hc₂ := card_del hV hD₂
  have hn2 : 2 ≤ n := by
    have := card_le_card (pairEdges_subset D₁)
    rw [card_pairEdges hD₁, card_edges hV] at this
    exact this
  exact del_injective hD₁ (subset_antisymm
    (subset_of_matchingStar_le hV hn (del_subset D₂) (del_subset D₁) (by omega) h.symm.le)
    (subset_of_matchingStar_le hV hn (del_subset D₁) (del_subset D₂) (by omega) h.le))

/-- Two pairs `D ≠ E` of edges of `X` share an edge iff the planes `L_(X ∖ D)` and `L_(X ∖ E)` lie
in a common solid. The solid `L_(X ∖ (D ∪ E))` works when `|D ∪ E| = 3`, and a solid `L_F` above
both has `F ⊆ X ∖ (D ∪ E)` (`subset_of_matchingStar_le`), impossible when `|D ∪ E| = 4`. This is
the adjacency of `T(n)` in Theorem 3.5 of `results/audit-conjectures-extend.md` (organize-archive
ad11c88). -/
theorem meets_iff_exists_isSolid (hV : Fintype.card V = 2 * n) (hn5 : 5 ≤ n)
    {X : PerfectMatching V} {D E : Sym2 ↥(edges X)} (hD : ¬D.IsDiag) (hE : ¬E.IsDiag)
    (hDE : D ≠ E) :
    LineGraphAut.Meets D E ↔ ∃ S, IsSolid S ∧ matchingStar (del D : Set (Sym2 V)) ≤ S ∧
      matchingStar (del E : Set (Sym2 V)) ≤ S := by
  have hn : 1 ≤ n := by omega
  constructor
  · rintro ⟨w, hwD, hwE⟩
    have hD' : D = s(w, Sym2.Mem.other hwD) := (Sym2.other_spec hwD).symm
    have hE' : E = s(w, Sym2.Mem.other hwE) := (Sym2.other_spec hwE).symm
    set b := Sym2.Mem.other hwD
    set c := Sym2.Mem.other hwE
    have hwb : w ≠ b := fun h ↦ hD (by rw [hD', ← h]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have hwc : w ≠ c := fun h ↦ hE (by rw [hE', ← h]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have hbc : b ≠ c := fun h ↦ hDE (by rw [hD', hE', h])
    have hv : ∀ {x y : ↥(edges X)}, x ≠ y → (x : Sym2 V) ≠ y := fun h h' ↦ h (Subtype.ext h')
    set P : Finset (Sym2 V) := {(w : Sym2 V), (b : Sym2 V), (c : Sym2 V)}
    have hPsub : P ⊆ edges X := by
      intro e he
      simp only [P, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl
      exacts [w.2, b.2, c.2]
    have hPcard : #P = 3 := by
      rw [card_insert_of_notMem (by simp [hv hwb, hv hwc]), card_pair (hv hbc)]
    set T := edges X \ P
    have hT : T ⊆ edges X := sdiff_subset
    have hTc : #T = n - 3 := by rw [card_sdiff_of_subset hPsub, hPcard, card_edges hV]
    refine ⟨_, isSolid_matchingStar hV (by omega) hT hTc, matchingStar_anti ?_,
      matchingStar_anti ?_⟩
    · rw [hD', del, pairEdges_mk, coe_subset]
      exact sdiff_subset_sdiff subset_rfl (by simp [P, insert_subset_iff])
    · rw [hE', del, pairEdges_mk, coe_subset]
      exact sdiff_subset_sdiff subset_rfl (by simp [P, insert_subset_iff])
  · rintro ⟨S, hS, hDS, hES⟩
    by_contra hm
    have hXD : rowW X ∈ matchingStar (del D : Set (Sym2 V)) :=
      (rowW_mem_matchingStar_iff' hV hn (del_subset D) X).mpr (del_subset D)
    obtain ⟨F, hF, hFc, rfl⟩ := hS.exists_eq_of_mem hV hn hsix (hDS hXD)
    have h1 := subset_of_matchingStar_le hV hn (del_subset D) hF
      (by rw [card_del hV hD]; omega) hDS
    have h2 := subset_of_matchingStar_le hV hn (del_subset E) hF
      (by rw [card_del hV hE]; omega) hES
    have hdisj : Disjoint (pairEdges D) (pairEdges E) := by
      rw [disjoint_left]
      intro e heD heE
      obtain ⟨a, haD, rfl⟩ := mem_pairEdges.mp heD
      obtain ⟨a', ha'E, ha'⟩ := mem_pairEdges.mp heE
      rw [← Subtype.ext ha'] at haD
      exact hm ⟨a', haD, ha'E⟩
    have hsub : F ⊆ edges X \ (pairEdges D ∪ pairEdges E) := by
      intro e he
      have he1 := mem_sdiff.mp (h1 he)
      have he2 := mem_sdiff.mp (h2 he)
      exact mem_sdiff.mpr ⟨he1.1, fun h ↦ (mem_union.mp h).elim he1.2 he2.2⟩
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset (union_subset (pairEdges_subset D) (pairEdges_subset E)),
      card_union_of_disjoint hdisj, card_pairEdges hD, card_pairEdges hE, card_edges hV] at hle
    omega

end Local

section Theorem

variable {g : W V ≃ₗ[F₂] W V} (hg : ∀ P, ∃ Q, g (rowW P) = rowW Q)
  (hsix : ∀ X Y Z : PerfectMatching V, rowW X + rowW Y + rowW Z = 0 → #(diffSet X Y) ≤ 6)
include hg hsix

/-- `g` maps the solid `L_E`, `E` a set of `n - 3` edges of `X`, onto a solid `L_F` with `F` a set
of `n - 3` edges of `Y`, where `g φ(X) = φ(Y)`. -/
theorem exists_map_matchingStar_eq (hV : Fintype.card V = 2 * n) (hn3 : 3 ≤ n)
    {X Y : PerfectMatching V} (hXY : g (rowW X) = rowW Y) {E : Finset (Sym2 V)}
    (hE : E ⊆ edges X) (hcard : #E = n - 3) :
    ∃ F : Finset (Sym2 V), F ⊆ edges Y ∧ #F = n - 3 ∧
      (matchingStar (E : Set (Sym2 V))).map (g : W V →ₗ[F₂] W V) =
        matchingStar (F : Set (Sym2 V)) := by
  have hn : 1 ≤ n := by omega
  have hS := (isSolid_matchingStar hV hn3 hE hcard).map hg
  have hmem : rowW Y ∈ (matchingStar (E : Set (Sym2 V))).map (g : W V →ₗ[F₂] W V) := by
    rw [← hXY]
    exact Submodule.mem_map_of_mem ((rowW_mem_matchingStar_iff' hV hn hE X).mpr hE)
  exact hS.exists_eq_of_mem hV hn hsix hmem

/-- `g` maps the plane `L_(X ∖ D)` of a pair `D` of edges of `X` onto a plane `L_(Y ∖ D')`. With
`D ⊆ T, T'` for two triples `T ≠ T'`, `L_(X ∖ D) = L_(X ∖ T) ∩ L_(X ∖ T')`, and `g` maps the two
solids to solids `L_(G₁)`, `L_(G₂)` through `φ(Y)`. So `g L_(X ∖ D) = L_(G₁ ∪ G₂)`, of dimension
`2`, and `|G₁ ∪ G₂| = n - 2`. -/
theorem exists_map_del_eq (hV : Fintype.card V = 2 * n) (hn5 : 5 ≤ n) {X Y : PerfectMatching V}
    (hXY : g (rowW X) = rowW Y) {D : Sym2 ↥(edges X)} (hD : ¬D.IsDiag) :
    ∃ D' : Sym2 ↥(edges Y), ¬D'.IsDiag ∧
      (matchingStar (del D : Set (Sym2 V))).map (g : W V →ₗ[F₂] W V) =
        matchingStar (del D' : Set (Sym2 V)) := by
  have hn : 1 ≤ n := by omega
  have hcD := card_del hV hD
  obtain ⟨c, hc, c', hc', hcc'⟩ := one_lt_card.mp (by omega : 1 < #(del D))
  set E₁ := (del D).erase c
  set E₂ := (del D).erase c'
  have hE₁ : E₁ ⊆ edges X := (erase_subset _ _).trans (del_subset _)
  have hE₂ : E₂ ⊆ edges X := (erase_subset _ _).trans (del_subset _)
  have hc₁ : #E₁ = n - 3 := by rw [card_erase_of_mem hc, hcD]; omega
  have hc₂ : #E₂ = n - 3 := by rw [card_erase_of_mem hc', hcD]; omega
  have hunion : E₁ ∪ E₂ = del D := by
    ext e
    simp only [E₁, E₂, mem_union, mem_erase]
    constructor
    · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
    · intro h
      by_cases hec : e = c
      · exact Or.inr ⟨hec ▸ hcc', h⟩
      · exact Or.inl ⟨hec, h⟩
  obtain ⟨G₁, hG₁, -, hmap₁⟩ := exists_map_matchingStar_eq hg hsix hV (by omega) hXY hE₁ hc₁
  obtain ⟨G₂, hG₂, -, hmap₂⟩ := exists_map_matchingStar_eq hg hsix hV (by omega) hXY hE₂ hc₂
  have hmap : (matchingStar (del D : Set (Sym2 V))).map (g : W V →ₗ[F₂] W V) =
      matchingStar ((G₁ ∪ G₂ : Finset (Sym2 V)) : Set (Sym2 V)) := by
    rw [← hunion, matchingStar_union, Submodule.map_inf _ g.injective, hmap₁, hmap₂,
      matchingStar_union]
  have hdim : finrank F₂ (matchingStar ((G₁ ∪ G₂ : Finset (Sym2 V)) : Set (Sym2 V))) = 2 := by
    rw [← hmap, LinearEquiv.finrank_map_eq, finrank_matchingStar hV hn X
      (coe_subset_edgeSet (del_subset _)) (by omega), hcD, show n - 1 - (n - 2) = 1 by omega,
      pow_one]
  have hFsub : G₁ ∪ G₂ ⊆ edges Y := union_subset hG₁ hG₂
  have hFcard : #(G₁ ∪ G₂) = n - 2 := by
    have hle : #(G₁ ∪ G₂) ≤ n := card_edges hV Y ▸ card_le_card hFsub
    by_cases hn' : #(G₁ ∪ G₂) ≤ n - 1
    · have h := finrank_matchingStar hV hn Y (coe_subset_edgeSet hFsub) hn'
      rw [hdim] at h
      have h1 : n - 1 - #(G₁ ∪ G₂) = 1 :=
        Nat.pow_right_injective (le_refl 2) (show 2 ^ (n - 1 - #(G₁ ∪ G₂)) = 2 ^ 1 by
          rw [← h, pow_one])
      omega
    · have heq : G₁ ∪ G₂ = edges Y :=
        eq_of_subset_of_card_le hFsub (by rw [card_edges hV]; omega)
      have h := finrank_matchingStar_edges_le hV hn Y
      rw [← heq, hdim] at h
      omega
  have hcomp : #(edges Y \ (G₁ ∪ G₂)) = 2 := by
    rw [card_sdiff_of_subset hFsub, card_edges hV, hFcard]
    omega
  obtain ⟨x, y, hxy, hxyeq⟩ := card_eq_two.mp hcomp
  have hx : x ∈ edges Y := (mem_sdiff.mp (hxyeq ▸ mem_insert_self x {y})).1
  have hy : y ∈ edges Y := (mem_sdiff.mp (hxyeq ▸ mem_insert_of_mem (mem_singleton_self y))).1
  refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), fun h ↦ hxy (congrArg Subtype.val (Sym2.mk_isDiag_iff.mp h)), ?_⟩
  rw [hmap, del, pairEdges_mk]
  change matchingStar ((G₁ ∪ G₂ : Finset (Sym2 V)) : Set (Sym2 V)) =
    matchingStar ((edges Y \ {x, y} : Finset (Sym2 V)) : Set (Sym2 V))
  rw [← hxyeq, Finset.sdiff_sdiff_eq_self hFsub]

/-- The edge map at `n = 4`. The solids are the edge stars `L_e` (`IsSolid.exists_eq`), so
`g(L_e) = L_(σ e)` defines `σ`. This is the case `n = 4` of Theorem 3.5 of
`results/audit-conjectures-extend.md` (organize-archive ad11c88), Proposition 2 of
`results/outside-applications-contra.md` (8a04fbd) with its computer step replaced by
Proposition 3.3. -/
theorem exists_edgeMap_of_eq_four (hV : Fintype.card V = 2 * n) (hn4 : n = 4) :
    ∃ σ : Sym2 V → Sym2 V, (∀ X, ∀ e ∈ edges X, σ e ∈ edges (matchingMap hg X)) ∧
      ∀ X : PerfectMatching V, Set.InjOn σ (edges X : Set (Sym2 V)) := by
  subst hn4
  have hn : 1 ≤ 4 := by norm_num
  have hspec : ∀ e : Sym2 V, ∃ e' : Sym2 V, ¬e.IsDiag → ¬e'.IsDiag ∧
      (matchingStar ({e} : Set (Sym2 V))).map (g : W V →ₗ[F₂] W V) =
        matchingStar ({e'} : Set (Sym2 V)) := by
    intro e
    by_cases he : e.IsDiag
    · exact ⟨e, fun h ↦ absurd he h⟩
    obtain ⟨X, hX⟩ := exists_mem_edges hV he
    obtain ⟨F, hF, hcard, hmap⟩ := exists_map_matchingStar_eq hg hsix hV (by norm_num)
      (rowW_matchingMap hg X).symm (singleton_subset_iff.mpr hX) (by rw [card_singleton])
    obtain ⟨e', rfl⟩ := card_eq_one.mp hcard
    refine ⟨e', fun _ ↦ ⟨not_isDiag_of_mem_edges (hF (mem_singleton_self e')), ?_⟩⟩
    rw [← coe_singleton, hmap, coe_singleton]
  choose σ hσ using hspec
  refine ⟨σ, fun X e he ↦ ?_, fun X e he f hf hef ↦ ?_⟩
  · obtain ⟨hnd, hmap⟩ := hσ e (not_isDiag_of_mem_edges he)
    have hmem : rowW (matchingMap hg X) ∈ matchingStar ({σ e} : Set (Sym2 V)) := by
      rw [← hmap, rowW_matchingMap hg]
      refine Submodule.mem_map_of_mem ?_
      rw [← coe_singleton]
      exact (rowW_mem_matchingStar_iff' hV hn (singleton_subset_iff.mpr he) X).mpr
        (singleton_subset_iff.mpr he)
    rw [rowW_mem_matchingStar_iff hV hn _ (by simpa using hnd)] at hmem
    exact mem_edges.mpr (hmem rfl)
  · have he' := mem_coe.mp he
    have hf' := mem_coe.mp hf
    have h := (hσ e (not_isDiag_of_mem_edges he')).2.trans
      ((congrArg (fun x ↦ matchingStar ({x} : Set (Sym2 V))) hef).trans
        (hσ f (not_isDiag_of_mem_edges hf')).2.symm)
    have h' := Submodule.map_injective_of_injective g.injective h
    rw [← coe_singleton, ← coe_singleton] at h'
    have := subset_of_matchingStar_le hV hn (singleton_subset_iff.mpr he')
      (singleton_subset_iff.mpr hf') (by rw [card_singleton]; norm_num) h'.le
    exact (mem_singleton.mp (singleton_subset_iff.mp this)).symm

/-- **The local step** of Theorem 3.5 of `results/audit-conjectures-extend.md` (organize-archive
ad11c88), for `n ≥ 5`. Let `g φ(X) = φ(Y)`. The planes `L_(X ∖ D)`, `D` a pair of edges of `X`,
are the vertices of `T(n) = L(K_X)`, and `g` maps them onto the planes of `Y`
(`exists_map_del_eq`), keeping adjacency (`meets_iff_exists_isSolid`). Whitney on `T(n)`
(`LineGraphAut.exists_equiv_of_rel`) gives a bijection `σ` from the edges of `X` onto those of `Y`
with `g(L_E) = L_(σ E)` for every `n - 3` edges `E` of `X`. -/
theorem exists_local (hV : Fintype.card V = 2 * n) (hn5 : 5 ≤ n) {X Y : PerfectMatching V}
    (hXY : g (rowW X) = rowW Y) :
    ∃ σ : Sym2 V → Sym2 V, (∀ e ∈ edges X, σ e ∈ edges Y) ∧
      Set.InjOn σ (edges X : Set (Sym2 V)) ∧ ∀ E ⊆ edges X, #E = n - 3 →
        (matchingStar (E : Set (Sym2 V))).map (g : W V →ₗ[F₂] W V) =
          matchingStar ((E.image σ : Finset (Sym2 V)) : Set (Sym2 V)) := by
  classical
  have hn : 1 ≤ n := by omega
  have hg' := symm_rowW hg hV hn
  have hYX : g.symm (rowW Y) = rowW X := by rw [← hXY, LinearEquiv.symm_apply_apply]
  have hgg : ∀ M : Submodule F₂ (W V),
      (M.map (g.symm : W V →ₗ[F₂] W V)).map (g : W V →ₗ[F₂] W V) = M := fun M ↦ by
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rwa [LinearEquiv.apply_symm_apply]
    · intro hx
      exact ⟨g.symm x, ⟨x, hx, rfl⟩, LinearEquiv.apply_symm_apply g x⟩
  have hgg' : ∀ M : Submodule F₂ (W V),
      (M.map (g : W V →ₗ[F₂] W V)).map (g.symm : W V →ₗ[F₂] W V) = M := fun M ↦ by
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rwa [LinearEquiv.symm_apply_apply]
    · intro hx
      exact ⟨g x, ⟨x, hx, rfl⟩, LinearEquiv.symm_apply_apply g x⟩
  have hcardX : 5 ≤ Fintype.card ↥(edges X) := by rw [Fintype.card_coe, card_edges hV]; exact hn5
  let r : Sym2 ↥(edges X) → Sym2 ↥(edges Y) → Prop := fun D D' ↦
    (matchingStar (del D : Set (Sym2 V))).map (g : W V →ₗ[F₂] W V) =
      matchingStar (del D' : Set (Sym2 V))
  have hr1 : ∀ D, ¬D.IsDiag → ∃ D', ¬D'.IsDiag ∧ r D D' := fun D hD ↦
    exists_map_del_eq hg hsix hV hn5 hXY hD
  have hr2 : ∀ D D₁ D₂, ¬D₁.IsDiag → ¬D₂.IsDiag → r D D₁ → r D D₂ → D₁ = D₂ :=
    fun _ _ _ h₁ h₂ e₁ e₂ ↦ del_eq_of_matchingStar_eq hV hn h₁ h₂ (e₁.symm.trans e₂)
  have hr3 : ∀ D', ¬D'.IsDiag → ∃ D, ¬D.IsDiag ∧ r D D' := fun D' hD' ↦ by
    obtain ⟨D, hD, h⟩ := exists_map_del_eq hg' hsix hV hn5 hYX hD'
    refine ⟨D, hD, ?_⟩
    change (matchingStar (del D : Set (Sym2 V))).map (g : W V →ₗ[F₂] W V) =
      matchingStar (del D' : Set (Sym2 V))
    rw [← h, hgg]
  have hr4 : ∀ D₁ D₂ D', ¬D₁.IsDiag → ¬D₂.IsDiag → r D₁ D' → r D₂ D' → D₁ = D₂ :=
    fun _ _ _ h₁ h₂ e₁ e₂ ↦ del_eq_of_matchingStar_eq hV hn h₁ h₂
      (Submodule.map_injective_of_injective g.injective (e₁.trans e₂.symm))
  have hr5 : ∀ D E D' E', ¬D.IsDiag → ¬E.IsDiag → ¬D'.IsDiag → ¬E'.IsDiag → D ≠ E → r D D' →
      r E E' → (LineGraphAut.Meets D E ↔ LineGraphAut.Meets D' E') := by
    intro D E D' E' hD hE hD' hE' hDE e₁ e₂
    have hD'E' : D' ≠ E' := fun h ↦ hDE (hr4 D E D' hD hE e₁ (h ▸ e₂))
    rw [meets_iff_exists_isSolid hsix hV hn5 hD hE hDE,
      meets_iff_exists_isSolid hsix hV hn5 hD' hE' hD'E']
    constructor
    · rintro ⟨S, hS, h1, h2⟩
      exact ⟨S.map (g : W V →ₗ[F₂] W V), hS.map hg, e₁ ▸ Submodule.map_mono h1,
        e₂ ▸ Submodule.map_mono h2⟩
    · rintro ⟨S, hS, h1, h2⟩
      refine ⟨S.map (g.symm : W V →ₗ[F₂] W V), hS.map hg', ?_, ?_⟩
      · rw [← hgg' (matchingStar (del D : Set (Sym2 V)))]
        exact Submodule.map_mono (e₁ ▸ h1)
      · rw [← hgg' (matchingStar (del E : Set (Sym2 V)))]
        exact Submodule.map_mono (e₂ ▸ h2)
  obtain ⟨σ, hσ⟩ := LineGraphAut.exists_equiv_of_rel hcardX r hr1 hr2 hr3 hr4 hr5
  have hpair : ∀ a b : ↥(edges X), a ≠ b → r s(a, b) s(σ a, σ b) := by
    intro a b hab
    have hD : ¬(s(a, b)).IsDiag := fun h ↦ hab (Sym2.mk_isDiag_iff.mp h)
    obtain ⟨D', hD', h⟩ := hr1 _ hD
    have h' := hσ _ _ hD hD' h
    rw [Sym2.map_mk] at h'
    rwa [h'] at h
  let σ' : Sym2 V → Sym2 V := fun e ↦ if h : e ∈ edges X then (σ ⟨e, h⟩ : Sym2 V) else e
  have hσ'X : ∀ e (h : e ∈ edges X), σ' e = σ ⟨e, h⟩ := fun e h ↦ dite_eq_left h
  have hL1 : ∀ e ∈ edges X, σ' e ∈ edges Y := fun e h ↦ by
    rw [hσ'X e h]
    exact (σ _).2
  have hL2 : Set.InjOn σ' (edges X : Set (Sym2 V)) := by
    intro e he f hf h
    rw [hσ'X e he, hσ'X f hf] at h
    exact congrArg Subtype.val (σ.injective (Subtype.ext h))
  refine ⟨σ', hL1, hL2, fun E hE hcard ↦ ?_⟩
  obtain ⟨F, hF, hFc, hmap⟩ := exists_map_matchingStar_eq hg hsix hV (by omega) hXY hE hcard
  have hout : ∀ x ∈ edges X \ E, ∀ y ∈ edges X \ E, x ≠ y → σ' x ∉ F := by
    intro x hx y hy hxy
    obtain ⟨hxX, hxE⟩ := mem_sdiff.mp hx
    obtain ⟨hyX, hyE⟩ := mem_sdiff.mp hy
    have hne : (⟨x, hxX⟩ : ↥(edges X)) ≠ ⟨y, hyX⟩ := fun h ↦ hxy (congrArg Subtype.val h)
    have hsub : E ⊆ del s((⟨x, hxX⟩ : ↥(edges X)), ⟨y, hyX⟩) := by
      intro e he
      rw [del, pairEdges_mk, mem_sdiff, mem_insert, mem_singleton]
      refine ⟨hE he, ?_⟩
      rintro (rfl | rfl)
      · exact hxE he
      · exact hyE he
    have hle := Submodule.map_mono (f := (g : W V →ₗ[F₂] W V))
      (matchingStar_anti (coe_subset.mpr hsub))
    rw [hpair _ _ hne, hmap] at hle
    have hσne : σ ⟨x, hxX⟩ ≠ σ ⟨y, hyX⟩ := σ.injective.ne hne
    have hFsub := subset_of_matchingStar_le hV hn (del_subset _) hF
      (by rw [card_del hV (fun h ↦ hσne (Sym2.mk_isDiag_iff.mp h))]; omega) hle
    intro hxF
    have := hFsub (hσ'X x hxX ▸ hxF)
    rw [del, pairEdges_mk, mem_sdiff] at this
    exact this.2 (mem_insert_self _ _)
  have hTc : #(edges X \ E) = 3 := by
    rw [card_sdiff_of_subset hE, card_edges hV, hcard]
    omega
  have hFsub : F ⊆ E.image σ' := by
    intro f hf
    have hfY := hF hf
    set x : ↥(edges X) := σ.symm ⟨f, hfY⟩
    have hx : σ' x = f := by
      rw [hσ'X x x.2]
      change ((σ (σ.symm ⟨f, hfY⟩) : ↥(edges Y)) : Sym2 V) = f
      rw [Equiv.apply_symm_apply]
    by_cases hxE : (x : Sym2 V) ∈ E
    · exact mem_image.mpr ⟨x, hxE, hx⟩
    · exfalso
      have hxT : (x : Sym2 V) ∈ edges X \ E := mem_sdiff.mpr ⟨x.2, hxE⟩
      obtain ⟨y, hyT, hyx⟩ : ∃ y ∈ edges X \ E, y ≠ x := by
        by_contra! h
        have := card_le_one.mpr fun a ha b hb ↦ (h a ha).trans (h b hb).symm
        omega
      exact hout x hxT y hyT hyx.symm (hx ▸ hf)
  have heq : F = E.image σ' := eq_of_subset_of_card_le hFsub (by
    rw [card_image_of_injOn (hL2.mono (coe_subset.mpr hE)), hcard, hFc])
  rw [hmap, heq]

omit hsix in
/-- **Consistency along four-switch lines** in Theorem 3.5 of
`results/audit-conjectures-extend.md` (organize-archive ad11c88). If `X` and `Y` share at least
`n - 2` edges, the local maps of `exists_local` agree on the common edges: for `n - 3` common edges
`E`, `g(L_E) = L_(σ_X E) = L_(σ_Y E)` forces `σ_X E = σ_Y E`, and two such `E` separate `k`. -/
theorem eq_of_le_card_inter (hV : Fintype.card V = 2 * n) (hn5 : 5 ≤ n)
    {σ : PerfectMatching V → Sym2 V → Sym2 V}
    (hL1 : ∀ X, ∀ e ∈ edges X, σ X e ∈ edges (matchingMap hg X))
    (hL2 : ∀ X, Set.InjOn (σ X) (edges X : Set (Sym2 V)))
    (hL3 : ∀ X, ∀ E ⊆ edges X, #E = n - 3 →
      (matchingStar (E : Set (Sym2 V))).map (g : W V →ₗ[F₂] W V) =
        matchingStar ((E.image (σ X) : Finset (Sym2 V)) : Set (Sym2 V)))
    {X Y : PerfectMatching V} (hXY : n - 2 ≤ #(edges X ∩ edges Y)) {k : Sym2 V}
    (hk : k ∈ edges X ∩ edges Y) : σ X k = σ Y k := by
  have hn : 1 ≤ n := by omega
  have himg : ∀ E ⊆ edges X ∩ edges Y, #E = n - 3 → E.image (σ X) = E.image (σ Y) := by
    intro E hE hcard
    have hEX : E ⊆ edges X := hE.trans inter_subset_left
    have hEY : E ⊆ edges Y := hE.trans inter_subset_right
    have h := (hL3 X E hEX hcard).symm.trans (hL3 Y E hEY hcard)
    have hX' : E.image (σ X) ⊆ edges (matchingMap hg X) := fun e he ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      exact hL1 X x (hEX hx)
    have hY' : E.image (σ Y) ⊆ edges (matchingMap hg Y) := fun e he ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      exact hL1 Y x (hEY hx)
    have hmem : rowW (matchingMap hg X) ∈
        matchingStar ((E.image (σ X) : Finset (Sym2 V)) : Set (Sym2 V)) :=
      (rowW_mem_matchingStar_iff' hV hn hX' _).mpr hX'
    rw [h] at hmem
    have hY'' := (rowW_mem_matchingStar_iff' hV hn hY' _).mp hmem
    have hcX : #(E.image (σ X)) = n - 3 := by
      rw [card_image_of_injOn ((hL2 X).mono (coe_subset.mpr hEX)), hcard]
    have hcY : #(E.image (σ Y)) = n - 3 := by
      rw [card_image_of_injOn ((hL2 Y).mono (coe_subset.mpr hEY)), hcard]
    exact subset_antisymm (subset_of_matchingStar_le hV hn hY'' hX' (by omega) h.symm.le)
      (subset_of_matchingStar_le hV hn hX' hY'' (by omega) h.le)
  set I := edges X ∩ edges Y
  have hcI : n - 3 ≤ #(I.erase k) := by rw [card_erase_of_mem hk]; omega
  obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq hcI
  obtain ⟨k', hk'⟩ : J.Nonempty := card_pos.mp (by omega)
  have hkJ : k ∉ J := fun h ↦ (mem_erase.mp (hJ h)).1 rfl
  have hJI : J ⊆ I := hJ.trans (erase_subset _ _)
  set E₂ := insert k (J.erase k')
  have hE₂I : E₂ ⊆ I := insert_subset hk ((erase_subset _ _).trans hJI)
  have hcE₂ : #E₂ = n - 3 := by
    rw [card_insert_of_notMem (fun h ↦ hkJ (mem_of_mem_erase h)), card_erase_of_mem hk', hJc]
    omega
  have h1 := himg J hJI hJc
  have h2 := himg E₂ hE₂I hcE₂
  have hmem : σ X k ∈ E₂.image (σ Y) := h2 ▸ mem_image_of_mem _ (mem_insert_self k _)
  obtain ⟨j, hj, hjk⟩ := mem_image.mp hmem
  have hjJ : j ∉ J := by
    intro hjJ
    have : σ X k ∈ J.image (σ X) := by
      rw [h1, ← hjk]
      exact mem_image_of_mem _ hjJ
    obtain ⟨x, hx, hxk⟩ := mem_image.mp this
    have := (hL2 X) (coe_subset.mpr (hJI.trans inter_subset_left) hx)
      (mem_inter.mp hk).1 hxk
    exact hkJ (this ▸ hx)
  rcases mem_insert.mp hj with rfl | hj'
  · exact hjk.symm
  · exact absurd (mem_of_mem_erase hj') hjJ

omit hg hsix in
/-- **Connectivity.** If a family of maps `σ_X` agrees on the common edges of any two matchings
sharing `n - 2` edges, it agrees on the common edges of any two matchings. Induction on the number
of vertices where `X` and `X₀` differ: at such a vertex `a`, with `b = X₀(a)`, `c = X(a)`,
`d = X(b)`, the four-switch `Y = (b c) X` shares `n - 2` edges with `X`, keeps every common edge of
`X` and `X₀`, and agrees with `X₀` at `a` and `b`. This is the step "the four-switch graph on the
matchings through `h` is connected" of Theorem 3.5 of `results/audit-conjectures-extend.md`
(organize-archive ad11c88). -/
theorem eq_of_mem_inter_of_glue (hV : Fintype.card V = 2 * n)
    {σ : PerfectMatching V → Sym2 V → Sym2 V}
    (hglue : ∀ X Y : PerfectMatching V, n - 2 ≤ #(edges X ∩ edges Y) →
      ∀ k ∈ edges X ∩ edges Y, σ X k = σ Y k)
    (X₀ X : PerfectMatching V) {h : Sym2 V} (hh : h ∈ edges X ∩ edges X₀) : σ X h = σ X₀ h := by
  suffices H : ∀ m, ∀ X : PerfectMatching V, #(diffSet X X₀) = m →
      ∀ h ∈ edges X ∩ edges X₀, σ X h = σ X₀ h from H _ X rfl h hh
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro X hm h hh
  by_cases hd : diffSet X X₀ = ∅
  · have hXX : X = X₀ := by
      ext v
      by_contra hv
      exact (eq_empty_iff_forall_notMem.mp hd v) (mem_diffSet.mpr hv)
    rw [hXX]
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hd
  have ha' := mem_diffSet.mp ha
  set b := X₀.mate a with hb
  set c := X.mate a with hc
  set d := X.mate b with hdd
  have hab : a ≠ b := (X₀.mate_ne a).symm
  have hac : a ≠ c := (X.mate_ne a).symm
  have hbc : b ≠ c := Ne.symm ha'
  have hXc : X.mate c = a := X.mate_mate a
  have hX₀b : X₀.mate b = a := X₀.mate_mate a
  have hXd : X.mate d = b := X.mate_mate b
  have hda : d ≠ a := fun h ↦ hbc (by rw [← hXd, h])
  have hbd : b ≠ d := (X.mate_ne b).symm
  have hcd : c ≠ d := fun h ↦ hab (X.mate.injective (by rw [← hc, h]))
  set Y := Equiv.swap b c • X with hY
  have hYmate : ∀ v, Y.mate v = Equiv.swap b c (X.mate (Equiv.swap b c v)) := fun v ↦ by
    rw [hY, smul_mate, Equiv.swap_inv]
  have hY1 : ∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d → Y.mate v = X.mate v := by
    intro v hva hvb hvc hvd
    rw [hYmate, Equiv.swap_apply_of_ne_of_ne hvb hvc]
    refine Equiv.swap_apply_of_ne_of_ne (fun h ↦ hvd ?_) (fun h ↦ hva ?_)
    · rw [← X.mate_mate v, h]
    · rw [← X.mate_mate v, h, hXc]
  have hY2 : Y.mate a = b := by
    rw [hYmate, Equiv.swap_apply_of_ne_of_ne hab hac, ← hc, Equiv.swap_apply_right]
  have hY3 : Y.mate b = a := by
    rw [hYmate, Equiv.swap_apply_left, hXc, Equiv.swap_apply_of_ne_of_ne hab hac]
  have hbD : b ∈ diffSet X X₀ := mem_diffSet.mpr (by rw [hX₀b]; exact hda.symm ∘ (·.symm))
  have hcD : c ∈ diffSet X X₀ := mem_diffSet.mpr fun h ↦ hbc (by
    rw [hXc] at h
    rw [← X₀.mate_mate c, ← h, hb])
  have hdD : d ∈ diffSet X X₀ := mem_diffSet.mpr fun h ↦ hda (by
    rw [hXd] at h
    rw [← X₀.mate_mate d, ← h, hX₀b])
  have hsub : diffSet Y X₀ ⊆ (diffSet X X₀).erase a := by
    intro v hv
    have hv' := mem_diffSet.mp hv
    have hva : v ≠ a := by
      rintro rfl
      exact hv' hY2
    have hvb : v ≠ b := by
      rintro rfl
      exact hv' (hY3.trans hX₀b.symm)
    refine mem_erase.mpr ⟨hva, ?_⟩
    by_cases hvc : v = c
    · rw [hvc]
      exact hcD
    by_cases hvd : v = d
    · rw [hvd]
      exact hdD
    exact mem_diffSet.mpr (by rwa [← hY1 v hva hvb hvc hvd])
  have hlt : #(diffSet Y X₀) < m := by
    have := card_le_card hsub
    rw [card_erase_of_mem ha] at this
    have : 0 < #(diffSet X X₀) := card_pos.mpr ⟨a, ha⟩
    omega
  have hfix : ∀ u, u ∉ diffSet X X₀ → Y.mate u = X.mate u := fun u hu ↦
    hY1 u (fun h ↦ hu (h ▸ ha)) (fun h ↦ hu (h ▸ hbD)) (fun h ↦ hu (h ▸ hcD))
      (fun h ↦ hu (h ▸ hdD))
  have hhY : h ∈ edges Y := by
    obtain ⟨hX, hX₀⟩ := mem_inter.mp hh
    obtain ⟨u, -, rfl⟩ := mem_image.mp hX
    have hu : u ∉ diffSet X X₀ := fun h ↦ mem_diffSet.mp h (mk_mem_edges_iff.mp hX₀).symm
    rw [← hfix u hu]
    exact mk_mem_edges Y u
  have hXY : n - 2 ≤ #(edges X ∩ edges Y) := by
    have hsub' : ((edges X).erase s(a, c)).erase s(b, d) ⊆ edges X ∩ edges Y := by
      intro e he
      obtain ⟨heb, he'⟩ := mem_erase.mp he
      obtain ⟨hea, heX⟩ := mem_erase.mp he'
      refine mem_inter.mpr ⟨heX, ?_⟩
      obtain ⟨u, -, rfl⟩ := mem_image.mp heX
      have hua : u ≠ a := fun h ↦ hea (by rw [h])
      have huc : u ≠ c := fun h ↦ hea (by rw [h, hXc, Sym2.eq_swap])
      have hub : u ≠ b := fun h ↦ heb (by rw [h])
      have hud : u ≠ d := fun h ↦ heb (by rw [h, hXd, Sym2.eq_swap])
      rw [← hY1 u hua hub huc hud]
      exact mk_mem_edges Y u
    have h1 := card_le_card hsub'
    have h2 := pred_card_le_card_erase (s := (edges X).erase s(a, c)) (a := s(b, d))
    have h3 := pred_card_le_card_erase (s := edges X) (a := s(a, c))
    rw [card_edges hV] at h3
    omega
  rw [hglue X Y hXY h (mem_inter.mpr ⟨(mem_inter.mp hh).1, hhY⟩)]
  exact ih _ hlt Y rfl h (mem_inter.mpr ⟨hhY, (mem_inter.mp hh).2⟩)

/-- The edge map for `n ≥ 5`: the local maps of `exists_local` glue along four-switch lines
(`eq_of_le_card_inter`) and hence along any two matchings (`eq_of_mem_inter_of_glue`), so
`σ(h) = σ_X(h)` for any `X ∋ h` is well defined. -/
theorem exists_edgeMap_of_five_le (hV : Fintype.card V = 2 * n) (hn5 : 5 ≤ n) :
    ∃ σ : Sym2 V → Sym2 V, (∀ X, ∀ e ∈ edges X, σ e ∈ edges (matchingMap hg X)) ∧
      ∀ X : PerfectMatching V, Set.InjOn σ (edges X : Set (Sym2 V)) := by
  have hloc : ∀ X : PerfectMatching V, ∃ σ : Sym2 V → Sym2 V,
      (∀ e ∈ edges X, σ e ∈ edges (matchingMap hg X)) ∧
      Set.InjOn σ (edges X : Set (Sym2 V)) ∧ ∀ E ⊆ edges X, #E = n - 3 →
        (matchingStar (E : Set (Sym2 V))).map (g : W V →ₗ[F₂] W V) =
          matchingStar ((E.image σ : Finset (Sym2 V)) : Set (Sym2 V)) := fun X ↦
    exists_local hg hsix hV hn5 (rowW_matchingMap hg X).symm
  choose σ hL1 hL2 hL3 using hloc
  have hglue : ∀ X Y : PerfectMatching V, n - 2 ≤ #(edges X ∩ edges Y) →
      ∀ k ∈ edges X ∩ edges Y, σ X k = σ Y k := fun X Y hXY k hk ↦
    eq_of_le_card_inter hg hV hn5 hL1 hL2 hL3 hXY hk
  obtain ⟨X₁⟩ := nonempty_of_even_card (W := V) ⟨n, by omega⟩
  have hex : ∀ e : Sym2 V, ∃ X : PerfectMatching V, ¬e.IsDiag → e ∈ edges X := fun e ↦ by
    by_cases he : e.IsDiag
    · exact ⟨X₁, fun h ↦ absurd he h⟩
    · obtain ⟨X, hX⟩ := exists_mem_edges hV he
      exact ⟨X, fun _ ↦ hX⟩
  choose Xe hXe using hex
  have hσX : ∀ X : PerfectMatching V, ∀ e ∈ edges X, σ (Xe e) e = σ X e := fun X e he ↦
    eq_of_mem_inter_of_glue hV hglue X (Xe e)
      (mem_inter.mpr ⟨hXe e (not_isDiag_of_mem_edges he), he⟩)
  refine ⟨fun e ↦ σ (Xe e) e, fun X e he ↦ ?_, fun X e he f hf h ↦ ?_⟩
  · change σ (Xe e) e ∈ _
    rw [hσX X e he]
    exact hL1 X e he
  · change σ (Xe e) e = σ (Xe f) f at h
    rw [hσX X e he, hσX X f hf] at h
    exact hL2 X he hf h

/-- **Theorem 3.5** of `results/audit-conjectures-extend.md` (organize-archive ad11c88), verified
in `results/audit-conjectures-factcheck-extend.md` row 18 (ad11c88), given its input `hsix`
(Theorem 3.2 of the source). For `n ≥ 4`, a linear automorphism `g` of `W V` with
`g(Φ) ⊆ Φ` is `ρ(τ)` for a permutation `τ` of `V`. The matching map `π` of `g` comes with an edge
map `σ`, from the edge stars at `n = 4` (`exists_edgeMap_of_eq_four`) and from Whitney on `T(n)`
at each matching glued along four-switch lines for `n ≥ 5` (`exists_edgeMap_of_five_le`).
Whitney on `L(K_V)` turns `σ` into `τ` with `π X = τ X` (`exists_perm_of_edgeMap`), and the
fingerprints span `W V` (`span_rowW`, ham-spin c7b3809). -/
theorem exists_eq_ρW_of_card_diffSet_le (hV : Fintype.card V = 2 * n) (hn4 : 4 ≤ n) :
    ∃ τ : Equiv.Perm V, (g : W V →ₗ[F₂] W V) = ρW τ := by
  have hn : 1 ≤ n := by omega
  obtain ⟨σ, hσ, hinj⟩ := (show n = 4 ∨ 5 ≤ n by omega).elim
    (exists_edgeMap_of_eq_four hg hsix hV) (exists_edgeMap_of_five_le hg hsix hV)
  obtain ⟨τ, hτ⟩ := exists_perm_of_edgeMap hV (by omega) (matchingMap_surjective hg hV hn) σ hσ
    hinj
  refine ⟨τ, LinearMap.ext_on_range span_rowW fun P ↦ ?_⟩
  rw [LinearEquiv.coe_coe, ← rowW_matchingMap hg, hτ, ρW_rowW]

omit hg in
/-- `Stab_(GL(W V))(Φ) = ρ(S_V)` for `n ≥ 4`, given `hsix`: a linear automorphism of `W V` maps
fingerprints to fingerprints iff it is some `ρ(τ)` (`exists_eq_ρW_of_card_diffSet_le`,
`ρW_rowW`, ham-spin c7b3809). Theorem 3.5 of `results/audit-conjectures-extend.md`
(organize-archive ad11c88). -/
theorem forall_exists_rowW_iff (hV : Fintype.card V = 2 * n) (hn4 : 4 ≤ n)
    (g : W V ≃ₗ[F₂] W V) :
    (∀ P, ∃ Q, g (rowW P) = rowW Q) ↔ ∃ τ : Equiv.Perm V, (g : W V →ₗ[F₂] W V) = ρW τ := by
  refine ⟨fun hg ↦ exists_eq_ρW_of_card_diffSet_le hg hsix hV hn4, ?_⟩
  rintro ⟨τ, hτ⟩ P
  refine ⟨τ • P, ?_⟩
  rw [← LinearEquiv.coe_coe, hτ, ρW_rowW]

end Theorem

end Pairing.PerfectMatching
