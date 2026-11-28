import Clifford.PolarSection
import Mathlib.FieldTheory.Finiteness

/-!
# Solids inside the fingerprint set (COD-305)

Let `|V| = 2n`, `Φ = {φ(P)} ⊆ W V` the fingerprints, `φ(P) = rowW P` (ham-spin c7b3809), and
`L_E = matchingStar E`. Proposition 3.3 of `results/audit-conjectures-extend.md` (organize-archive
ad11c88) says that every 4-dimensional subspace `U ⊆ W V` with `U ∖ 0 ⊆ Φ` is an `L_E` with
`|E| = n - 3`. Its proof, verified in `results/audit-conjectures-factcheck-extend.md` row 16
(ad11c88) and redone as Theorem 1 of `results/wei-weights-contra.md` (72305ef), has one geometric
input, that two points of `U` differ at most at six vertices (Theorem 3.2 of the source), and is
otherwise a count. This file proves the count and the dimension formula, with that input as the
hypothesis `hsix`.

* `diffSet X Y` : the vertices where `X` and `Y` differ. `card_diffSet_smul_le` : `X` and `τX`
  differ at most at six vertices for a three-cycle `τ`. With the collinear-triple classification
  `rowW_add_add_eq_zero_iff` (`clifford/Clifford/CollinearTriples.lean`, ham-spin c7b3809) this
  discharges `hsix`.
* `card_add_one_le_two_pow`, `two_pow_le_card_add_one` : a subspace `M` holds at most
  `2^(dim M) - 1` fingerprints, and at least that many when `M ∖ 0 ⊆ Φ`. So `U` holds `15`.
* `finrank_matchingStar` : `dim L_E = 2^(n-1-|E|)` for `|E| ≤ n - 1` edges of one perfect
  matching (Lemma 1.1.2 of `results/zero-span-extend.md`, fba249b). An edge `ab` disjoint from `E`
  halves the dimension, since `Γ_(ab)` and `Γ_(ac)` preserve `L_E` and anticommute
  (`two_mul_finrank_inf_ker`).
* `sum_card_sq_le` : at a vertex `v` not pinned by `U`, the classes `U ∩ L_(vw)` are subspaces
  meeting pairwise in `0`, so `Σ_w #(class w)² ≤ 57`, and at least `225 - 57 = 168` ordered pairs of
  points of `U` are split at `v`.
* `exists_le_matchingStar_of_card_diffSet_le` : summing, `168 · #free ≤ 6 · 210`, so at most `7`
  vertices are free. The pinned vertices are matched by the common edges `E` of the points of `U`,
  so `|E| ≥ n - 3` and `U ≤ L_E`.
* `exists_eq_matchingStar_of_card_diffSet_le` : Proposition 3.3 given `hsix`, `U = L_E` with
  `|E| = n - 3`.
-/

namespace Pairing.PerfectMatching

open Finset Module

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

private theorem add_self_W' (x : W V) : x + x = 0 := by
  rw [← two_smul F₂ x, show (2 : F₂) = 0 by decide, zero_smul]

section Diff

/-- The vertices at which two perfect matchings differ. -/
def diffSet (X Y : PerfectMatching V) : Finset V :=
  univ.filter fun v ↦ X.mate v ≠ Y.mate v

/-- `v ∈ diffSet X Y` iff `X` and `Y` give `v` different partners. -/
theorem mem_diffSet {X Y : PerfectMatching V} {v : V} :
    v ∈ diffSet X Y ↔ X.mate v ≠ Y.mate v := by
  simp [diffSet]

/-- A matching does not differ from itself. -/
theorem diffSet_self (X : PerfectMatching V) : diffSet X X = ∅ := by
  ext v
  simp [diffSet]

/-- A three-cycle `τ` changes `X` only at the vertices it moves and at their partners, so `X` and
`τX` differ at most at six vertices. With the collinear-triple classification
`rowW_add_add_eq_zero_iff` (`clifford/Clifford/CollinearTriples.lean`, ham-spin c7b3809) this is
the input of Proposition 3.3 of `results/audit-conjectures-extend.md` (organize-archive ad11c88)
that two points of a subspace inside `Φ ∪ {0}` differ at most at six vertices. -/
theorem card_diffSet_smul_le {τ : Equiv.Perm V} (hτ : τ.IsThreeCycle) (X : PerfectMatching V) :
    #(diffSet X (τ • X)) ≤ 6 := by
  have hsub : diffSet X (τ • X) ⊆ τ.support ∪ τ.support.image X.mate := by
    intro v hv
    rw [mem_diffSet, smul_mate] at hv
    rw [mem_union, mem_image]
    by_contra h
    rw [not_or, Equiv.Perm.mem_support, not_not] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : τ (X.mate v) = X.mate v := by
      by_contra h3
      exact h2 ⟨X.mate v, Equiv.Perm.mem_support.mpr h3, X.mate_mate v⟩
    have h4 : τ⁻¹ v = v := by rw [Equiv.Perm.inv_eq_iff_eq, h1]
    rw [h4, h3] at hv
    exact hv rfl
  calc #(diffSet X (τ • X)) ≤ #(τ.support ∪ τ.support.image X.mate) := card_le_card hsub
    _ ≤ #τ.support + #(τ.support.image X.mate) := card_union_le _ _
    _ ≤ 3 + 3 := add_le_add hτ.card_support.le (card_image_le.trans hτ.card_support.le)

end Diff

section Count

private theorem card_filter_mem (M : Submodule F₂ (W V)) [Fintype (W V)] [DecidablePred (· ∈ M)] :
    #(univ.filter (· ∈ M)) = 2 ^ finrank F₂ M := by
  classical
  rw [← Fintype.card_subtype]
  have h := Module.card_eq_pow_finrank (K := F₂) (V := M)
  rw [ZMod.card] at h
  convert h

/-- A subspace `M` of `W V` holds at most `2^(dim M) - 1` fingerprints, since `φ` is injective
with nonzero values (`rowW_injective`, `rowW_ne_zero`, ham-spin c7b3809). -/
theorem card_add_one_le_two_pow (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    {M : Submodule F₂ (W V)} (T : Finset (PerfectMatching V)) (hT : ∀ X ∈ T, rowW X ∈ M) :
    #T + 1 ≤ 2 ^ finrank F₂ M := by
  classical
  have hsub : T.image rowW ⊆ (univ.filter (· ∈ M)).erase 0 := by
    intro x hx
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨rowW_ne_zero hV hn X, mem_filter.mpr ⟨mem_univ _, hT X hX⟩⟩
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ (rowW_injective hV hn), card_erase_of_mem
    (mem_filter.mpr ⟨mem_univ _, zero_mem M⟩), card_filter_mem M] at h1
  have := Nat.one_le_two_pow (n := finrank F₂ M)
  omega

/-- If every nonzero vector of `M` is a fingerprint `φ(X)` with `X ∈ T`, then `T` has at least
`2^(dim M) - 1` elements. -/
theorem two_pow_le_card_add_one {M : Submodule F₂ (W V)} (T : Finset (PerfectMatching V))
    (hT : ∀ x ∈ M, x ≠ 0 → ∃ X ∈ T, rowW X = x) : 2 ^ finrank F₂ M ≤ #T + 1 := by
  classical
  have hsub : (univ.filter (· ∈ M)).erase 0 ⊆ T.image rowW := by
    intro x hx
    obtain ⟨hx0, hxM⟩ := mem_erase.mp hx
    obtain ⟨X, hX, rfl⟩ := hT x (mem_filter.mp hxM).2 hx0
    exact mem_image_of_mem _ hX
  have h1 := (card_le_card hsub).trans card_image_le
  rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, zero_mem M⟩), card_filter_mem M] at h1
  omega

end Count

section Dim

/-- If `B² = 1`, `{A, B} = 1` and both preserve `M`, then `ker(1 + B) ∩ M` has half the dimension
of `M`: `N = 1 + B` has `N² = 0`, and `x = A N x + N A x` shows `ker N = im N` on `M`. -/
private theorem two_mul_finrank_inf_ker {M : Submodule F₂ (W V)} {A B : Module.End F₂ (W V)}
    (hA : ∀ x ∈ M, A x ∈ M) (hB : ∀ x ∈ M, B x ∈ M) (hBB : B * B = 1)
    (hAB : B * A + A * B = 1) :
    2 * finrank F₂ ↥(M ⊓ LinearMap.ker (1 + B)) = finrank F₂ M := by
  set N : Module.End F₂ (W V) := 1 + B with hN
  have hNM : ∀ x ∈ M, N x ∈ M := fun x hx ↦ M.add_mem hx (hB x hx)
  have hNN : N * N = 0 := by
    calc N * N = (1 + 1) + (B + B) := by
          rw [hN, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hBB]
          abel
      _ = 0 := by rw [end_add_self, end_add_self, add_zero]
  have hANNA : A * N + N * A = 1 := by
    calc A * N + N * A = (A + A) + (B * A + A * B) := by
          rw [hN, mul_add, add_mul, mul_one, one_mul]
          abel
      _ = 1 := by rw [hAB, end_add_self, zero_add]
  set Nr : M →ₗ[F₂] M := N.restrict hNM with hNr
  have hrk : LinearMap.range Nr = LinearMap.ker Nr := by
    refine le_antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change N (N y) = 0
      rw [← Module.End.mul_apply, hNN, LinearMap.zero_apply]
    · rw [LinearMap.mem_ker] at hy
      have hy' : N y = 0 := congrArg Subtype.val hy
      refine ⟨⟨A y, hA y y.2⟩, Subtype.ext ?_⟩
      change N (A y) = y
      have h := LinearMap.congr_fun hANNA (y : W V)
      rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hy', map_zero,
        zero_add, Module.End.one_apply] at h
      exact h
  have h1 := LinearMap.finrank_range_add_finrank_ker (K := F₂) (V := ↥M) (V₂ := ↥M) Nr
  rw [hrk] at h1
  have h2 : (LinearMap.ker Nr).map M.subtype = M ⊓ LinearMap.ker N := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf, Submodule.subtype_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, congrArg Subtype.val hy⟩
    · rintro ⟨hxM, hx⟩
      exact ⟨⟨x, hxM⟩, Subtype.ext hx, rfl⟩
  rw [← h2, Submodule.finrank_map_subtype_eq]
  omega

/-- A set `E` of edges of `R` covers exactly `2|E|` vertices. -/
theorem card_filter_mem_eq (R : PerfectMatching V) {E : Finset (Sym2 V)}
    (hE : (E : Set (Sym2 V)) ⊆ R.toGraph.edgeSet) :
    #(univ.filter fun v ↦ s(v, R.mate v) ∈ E) = 2 * #E := by
  rw [card_eq_sum_card_fiberwise (f := fun v ↦ s(v, R.mate v))
    (s := univ.filter fun v ↦ s(v, R.mate v) ∈ E) (t := E) (fun v hv ↦ (mem_filter.mp hv).2)]
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun e he ↦ ?_
  have he' := hE he
  induction e using Sym2.ind with
  | h u w =>
  rw [SimpleGraph.mem_edgeSet, toGraph_adj] at he'
  subst he'
  have hfib : (univ.filter fun v ↦ s(v, R.mate v) ∈ E).filter
      (fun v ↦ s(v, R.mate v) = s(u, R.mate u)) = {u, R.mate u} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨?_, Or.inr ⟨rfl, mate_mate _ _⟩⟩
        rw [mate_mate, Sym2.eq_swap]
        exact he
  rw [hfib, card_pair (R.mate_ne u).symm]

omit [Fintype V] [DecidableEq V] in
private theorem nodup_of_edges {R : PerfectMatching V} {a x y : V} (hxy : R.mate x = y)
    (hax : s(a, R.mate a) ≠ s(x, y)) (c : V) (hca : c ≠ a) (hcx : s(c, R.mate c) ≠ s(x, y)) :
    [a, c, x, y].Nodup := by
  have hy : R.mate y = x := by rw [← hxy, mate_mate]
  have hxy' : x ≠ y := hxy ▸ (R.mate_ne x).symm
  have hne : ∀ z, s(z, R.mate z) ≠ s(x, y) → z ≠ x ∧ z ≠ y := fun z hz ↦
    ⟨fun h ↦ hz (by rw [h, hxy]), fun h ↦ hz (by rw [h, hy, Sym2.eq_swap])⟩
  obtain ⟨hax', hay'⟩ := hne a hax
  obtain ⟨hcx', hcy'⟩ := hne c hcx
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨hca.symm, hax', hay'⟩, ⟨hcx', hcy'⟩, hxy'⟩

private theorem Γ_mem_matchingStar {R : PerfectMatching V} {E : Finset (Sym2 V)}
    (hE : (E : Set (Sym2 V)) ⊆ R.toGraph.edgeSet) {a c : V} (hac : a ≠ c)
    (ha : s(a, R.mate a) ∉ E) (hc : s(c, R.mate c) ∉ E) {z : W V}
    (hz : z ∈ matchingStar (E : Set (Sym2 V))) : Γ a c z ∈ matchingStar (E : Set (Sym2 V)) := by
  rw [mem_matchingStar] at hz ⊢
  intro e he
  have he' := hE he
  induction e using Sym2.ind with
  | h x y =>
  rw [SimpleGraph.mem_edgeSet, toGraph_adj] at he'
  have hnd := nodup_of_edges he' (fun h ↦ ha (h ▸ he)) c (Ne.symm hac) (fun h ↦ hc (h ▸ he))
  have hz' := mem_edgeStar_mk.mp (hz _ he)
  rw [mem_edgeStar_mk, ← Module.End.mul_apply, ← Γ_mul_comm_of_disjoint hnd, Module.End.mul_apply,
    hz']

/-- `dim L_E = 2^(n-1-|E|)` for a set `E` of at most `n - 1` edges of a perfect matching `R`, the
matching-star dimension of Lemma 1.1.2 of `results/zero-span-extend.md` (organize-archive fba249b).
Adding an edge `ab` disjoint from `E` halves the dimension: `Γ_(ab)` and `Γ_(ac)`, for `c` off
`E ∪ {ab}`, preserve `L_E` and anticommute (`Γ_anticomm_of_adj`, ham-spin c7b3809), so
`two_mul_finrank_inf_ker` applies. -/
theorem finrank_matchingStar (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n) (R : PerfectMatching V)
    {E : Finset (Sym2 V)} (hE : (E : Set (Sym2 V)) ⊆ R.toGraph.edgeSet) (hcard : #E ≤ n - 1) :
    finrank F₂ (matchingStar (E : Set (Sym2 V))) = 2 ^ (n - 1 - #E) := by
  induction E using Finset.induction_on with
  | empty =>
    have htop : matchingStar ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) = ⊤ := by
      ext x
      simp [mem_matchingStar]
    rw [htop, finrank_top, finrank_W_eq_of_card hV hn, card_empty, Nat.sub_zero]
  | insert f E hf ih =>
    rw [coe_insert] at hE
    rw [card_insert_of_notMem hf] at hcard ⊢
    have hE' : (E : Set (Sym2 V)) ⊆ R.toGraph.edgeSet := (Set.subset_insert _ _).trans hE
    have hf' := hE (Set.mem_insert _ _)
    have ih' := ih hE' (by omega)
    induction f using Sym2.ind with
    | h a b =>
    rw [SimpleGraph.mem_edgeSet, toGraph_adj] at hf'
    subst hf'
    have hcov := card_filter_mem_eq R hE'
    obtain ⟨c, hc⟩ : ∃ c, c ∉ univ.filter (fun v ↦ s(v, R.mate v) ∈ insert s(a, R.mate a) E) := by
      by_contra! h
      have h1 := card_filter_mem_eq R (E := insert s(a, R.mate a) E) (by rwa [coe_insert])
      rw [card_insert_of_notMem hf, eq_univ_of_forall h, card_univ, hV] at h1
      omega
    simp only [mem_filter, mem_univ, true_and, mem_insert, not_or] at hc
    obtain ⟨hca, hcE⟩ := hc
    have hac : a ≠ c := by
      rintro rfl
      exact hca rfl
    have hab : R.mate a ≠ a := R.mate_ne a
    have hstar : matchingStar ((insert s(a, R.mate a) E : Finset (Sym2 V)) : Set (Sym2 V)) =
        matchingStar (E : Set (Sym2 V)) ⊓ LinearMap.ker (1 + Γ (R.mate a) a) := by
      ext x
      simp only [mem_matchingStar, coe_insert, Set.mem_insert_iff, forall_eq_or_imp,
        Submodule.mem_inf]
      rw [and_comm, ← edgeStar_mk, Sym2.eq_swap]
    have hB : ∀ x ∈ matchingStar (E : Set (Sym2 V)), Γ (R.mate a) a x ∈
        matchingStar (E : Set (Sym2 V)) := fun x hx ↦ by
      rw [Γ_comm]
      refine Γ_mem_matchingStar hE' (Ne.symm hab) hf (fun h ↦ hf ?_) hx
      rw [mate_mate, Sym2.eq_swap] at h
      exact h
    have hA : ∀ x ∈ matchingStar (E : Set (Sym2 V)), Γ a c x ∈ matchingStar (E : Set (Sym2 V)) :=
      fun x hx ↦ Γ_mem_matchingStar hE' hac hf hcE hx
    have hAB : Γ (R.mate a) a * Γ a c + Γ a c * Γ (R.mate a) a = 1 :=
      Γ_anticomm_of_adj hab hac (fun h ↦ hca (by rw [← h, mate_mate, Sym2.eq_swap]))
    have h2 := two_mul_finrank_inf_ker hA hB (Γ_mul_self _ _) hAB
    rw [hstar]
    rw [ih'] at h2
    have hpow : 2 ^ (n - 1 - #E) = 2 * 2 ^ (n - 1 - (#E + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hpow] at h2
    omega

end Dim

section Solid

variable {U : Submodule F₂ (W V)}

private theorem card_filter_mate_add_one_le (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    {S : Finset (PerfectMatching V)} (hS : ∀ X ∈ S, rowW X ∈ U) {v w : V} (hvw : v ≠ w) :
    #(S.filter (·.mate v = w)) + 1 ≤ 2 ^ finrank F₂ ↥(U ⊓ edgeStar s(v, w)) :=
  card_add_one_le_two_pow hV hn _ fun X hX ↦ by
    obtain ⟨hXS, hXv⟩ := mem_filter.mp hX
    exact ⟨hS X hXS, (rowW_mem_edgeStar_mk_iff hV hn X hvw).mpr hXv⟩

private theorem finrank_inf_add_finrank_inf_le (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    (hΦ : ∀ x ∈ U, x ≠ 0 → ∃ P, rowW P = x) {v w w' : V} (hvw : v ≠ w) (hvw' : v ≠ w')
    (hww' : w ≠ w') :
    finrank F₂ ↥(U ⊓ edgeStar s(v, w)) + finrank F₂ ↥(U ⊓ edgeStar s(v, w')) ≤
      finrank F₂ U := by
  have hbot : (U ⊓ edgeStar s(v, w)) ⊓ (U ⊓ edgeStar s(v, w')) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hx0
    obtain ⟨⟨hxU, hx1⟩, -, hx2⟩ := hx
    obtain ⟨P, rfl⟩ := hΦ _ hxU hx0
    exact hww' (((rowW_mem_edgeStar_mk_iff hV hn P hvw).mp hx1).symm.trans
      ((rowW_mem_edgeStar_mk_iff hV hn P hvw').mp hx2))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ edgeStar s(v, w))
    (U ⊓ edgeStar s(v, w'))
  rw [hbot, finrank_bot] at h
  have := Submodule.finrank_mono (sup_le inf_le_left inf_le_left :
    (U ⊓ edgeStar s(v, w)) ⊔ (U ⊓ edgeStar s(v, w')) ≤ U)
  omega

private theorem mate_eq_of_finrank_inf_eq (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    {v w : V} (hvw : v ≠ w) (h : finrank F₂ ↥(U ⊓ edgeStar s(v, w)) = finrank F₂ U)
    {X : PerfectMatching V} (hX : rowW X ∈ U) : X.mate v = w := by
  have heq : U ⊓ edgeStar s(v, w) = U := Submodule.eq_of_le_of_finrank_eq inf_le_left h
  have hX' : rowW X ∈ U ⊓ edgeStar s(v, w) := by
    rw [heq]
    exact hX
  exact (rowW_mem_edgeStar_mk_iff hV hn X hvw).mp hX'.2

/-- At a vertex `v` where two points `φ(X₀), φ(Y₀)` of a 4-dimensional `U ⊆ Φ ∪ {0}` have
different partners, the classes `{X : φ(X) ∈ U, X(v) = w}` have `Σ_w #(class w)² ≤ 57`. The class
of `w` is the nonzero part of `U ∩ L_(vw)`, of dimension `d_w ≤ 3`, and `d_w + d_w' ≤ 4` for
`w ≠ w'` since `L_(vw) ∩ L_(vw')` holds no fingerprint. So either one class has `7` points and the
others at most one, or every class has at most `3`. This is the partition step of Proposition 3.3
of `results/audit-conjectures-extend.md` (organize-archive ad11c88). -/
theorem sum_card_sq_le (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n) (hU : finrank F₂ U = 4)
    (hΦ : ∀ x ∈ U, x ≠ 0 → ∃ P, rowW P = x) {S : Finset (PerfectMatching V)}
    (hS : ∀ X, X ∈ S ↔ rowW X ∈ U) (hS15 : #S = 15) {v : V} {X₀ Y₀ : PerfectMatching V}
    (hX₀ : X₀ ∈ S) (hY₀ : Y₀ ∈ S) (hfree : X₀.mate v ≠ Y₀.mate v) :
    ∑ w, #(S.filter (·.mate v = w)) ^ 2 ≤ 57 := by
  set s : V → ℕ := fun w ↦ #(S.filter (·.mate v = w)) with hs
  set d : V → ℕ := fun w ↦ finrank F₂ ↥(U ⊓ edgeStar s(v, w)) with hd
  change ∑ w, s w ^ 2 ≤ 57
  have hsum : ∑ w, s w = 15 := by
    rw [← hS15, card_eq_sum_card_fiberwise (f := fun X ↦ X.mate v) (t := univ)
      (fun _ _ ↦ mem_univ _)]
  have hsv : s v = 0 := by
    simp only [s, card_eq_zero, filter_eq_empty_iff]
    exact fun X _ ↦ X.mate_ne v
  have hsd : ∀ w, v ≠ w → s w + 1 ≤ 2 ^ d w := fun w hvw ↦
    card_filter_mate_add_one_le hV hn (fun X hX ↦ (hS X).mp hX) hvw
  have hdd : ∀ w w', v ≠ w → v ≠ w' → w ≠ w' → d w + d w' ≤ 4 := fun w w' hvw hvw' hww' ↦
    hU ▸ finrank_inf_add_finrank_inf_le hV hn hΦ hvw hvw' hww'
  have hd3 : ∀ w, v ≠ w → d w ≤ 3 := by
    intro w hvw
    have h4 : d w ≤ 4 := hU ▸ Submodule.finrank_mono inf_le_left
    by_contra h
    have h4' : d w = finrank F₂ U := by omega
    exact hfree ((mate_eq_of_finrank_inf_eq hV hn hvw h4' ((hS X₀).mp hX₀)).trans
      (mate_eq_of_finrank_inf_eq hV hn hvw h4' ((hS Y₀).mp hY₀)).symm)
  have hpow : ∀ w, v ≠ w → ∀ k, d w ≤ k → s w + 1 ≤ 2 ^ k := fun w hvw k hk ↦
    (hsd w hvw).trans (Nat.pow_le_pow_right (by norm_num) hk)
  by_cases h3 : ∃ w₀, v ≠ w₀ ∧ d w₀ = 3
  · obtain ⟨w₀, hvw₀, hdw₀⟩ := h3
    have hs0 : s w₀ ≤ 7 := by
      have := hpow w₀ hvw₀ 3 hdw₀.le
      norm_num at this
      omega
    have hle1 : ∀ w ∈ univ.erase w₀, s w ≤ 1 := by
      intro w hw
      by_cases hvw : v = w
      · rw [← hvw, hsv]
        omega
      · have := hdd w₀ w hvw₀ hvw (Ne.symm (mem_erase.mp hw).1)
        have := hpow w hvw 1 (by omega)
        omega
    rw [← add_sum_erase _ _ (mem_univ w₀)] at hsum ⊢
    have hle : ∑ w ∈ univ.erase w₀, s w ^ 2 ≤ ∑ w ∈ univ.erase w₀, s w :=
      sum_le_sum fun w hw ↦ by
        have := hle1 w hw
        nlinarith
    have hsq : s w₀ ^ 2 ≤ 7 * s w₀ := by nlinarith
    omega
  · push Not at h3
    have hle3 : ∀ w, s w ≤ 3 := by
      intro w
      by_cases hvw : v = w
      · rw [← hvw, hsv]
        omega
      · have := hd3 w hvw
        have := h3 w hvw
        have := hpow w hvw 2 (by omega)
        omega
    calc ∑ w, s w ^ 2 ≤ ∑ w, 3 * s w := sum_le_sum fun w _ ↦ by
          have := hle3 w
          nlinarith
      _ = 3 * 15 := by rw [← mul_sum, hsum]
      _ ≤ 57 := by norm_num

private theorem card_filter_same_eq (S : Finset (PerfectMatching V)) (v : V) :
    #((S ×ˢ S).filter fun p ↦ p.1.mate v = p.2.mate v) =
      ∑ w, #(S.filter (·.mate v = w)) ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun p ↦ p.1.mate v) (t := univ) (fun _ _ ↦ mem_univ _)]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [sq, ← card_product]
  congr 1
  ext ⟨X, Y⟩
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨hX, hY⟩, h⟩, hw⟩
    exact ⟨⟨hX, hw⟩, hY, h ▸ hw⟩
  · rintro ⟨⟨hX, hw⟩, hY, hw'⟩
    exact ⟨⟨⟨hX, hY⟩, hw.trans hw'.symm⟩, hw⟩

/-- **The counting core of Proposition 3.3** of `results/audit-conjectures-extend.md`
(organize-archive ad11c88), verified in `results/audit-conjectures-factcheck-extend.md` row 16
(ad11c88), in the counting form of Theorem 1 of `results/wei-weights-contra.md` (72305ef). Let
`U ⊆ W V` have dimension `4` with `U ∖ 0 ⊆ Φ`, and assume `hsix` : two matchings whose
fingerprints sum to a fingerprint differ at most at six vertices (Theorem 3.2 of the source,
`rowW_add_add_eq_zero_iff` with `card_diffSet_smul_le`). Then `U ≤ L_E` for a set `E` of edges of
one perfect matching `R` with `|E| ≥ n - 3`.

`U` holds `15` points. Over the `210` ordered pairs of distinct points the differing vertices
number at most `6 · 210`, while each vertex not pinned by `U` splits at least `168` ordered pairs
(`sum_card_sq_le`). So at most `7` vertices are free. The pinned vertices are closed under the
partner map, so their number is even and at least `2n - 6`, and their edges `E` lie in every
point of `U`. -/
theorem exists_le_matchingStar_of_card_diffSet_le (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    (hsix : ∀ X Y Z : PerfectMatching V, rowW X + rowW Y + rowW Z = 0 → #(diffSet X Y) ≤ 6)
    (hU : finrank F₂ U = 4) (hΦ : ∀ x ∈ U, x ≠ 0 → ∃ P, rowW P = x) :
    ∃ R : PerfectMatching V, ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ R.toGraph.edgeSet ∧
      n - 3 ≤ #E ∧ U ≤ matchingStar (E : Set (Sym2 V)) := by
  classical
  set S := univ.filter fun X : PerfectMatching V ↦ rowW X ∈ U with hSdef
  have hS : ∀ X, X ∈ S ↔ rowW X ∈ U := fun X ↦ by simp [S]
  have hS15 : #S = 15 := by
    have h1 := card_add_one_le_two_pow hV hn (M := U) S fun X hX ↦ (hS X).mp hX
    have h2 := two_pow_le_card_add_one (M := U) S fun x hx hx0 ↦ by
      obtain ⟨P, rfl⟩ := hΦ x hx hx0
      exact ⟨P, (hS P).mpr hx, rfl⟩
    rw [hU] at h1 h2
    norm_num at h1 h2
    omega
  obtain ⟨X₀, hX₀⟩ : S.Nonempty := card_pos.mp (by omega)
  have hpair : ∀ X ∈ S, ∀ Y ∈ S, #(diffSet X Y) ≤ 6 := by
    intro X hX Y hY
    by_cases hXY : X = Y
    · rw [hXY, diffSet_self, card_empty]
      omega
    have hne : rowW X + rowW Y ≠ 0 := fun h ↦ hXY (rowW_injective hV hn (by
      calc rowW X = rowW X + (rowW Y + rowW Y) := by rw [add_self_W', add_zero]
        _ = (rowW X + rowW Y) + rowW Y := (add_assoc _ _ _).symm
        _ = rowW Y := by rw [h, zero_add]))
    obtain ⟨Z, hZ⟩ := hΦ _ (add_mem ((hS X).mp hX) ((hS Y).mp hY)) hne
    exact hsix X Y Z (by rw [← hZ, add_self_W'])
  set sep : V → ℕ := fun v ↦ #((S ×ˢ S).filter fun p ↦ p.1.mate v ≠ p.2.mate v) with hsep
  have hsepsum : ∑ v, sep v ≤ 1260 := by
    have hswap : ∑ v, sep v = ∑ p ∈ S ×ˢ S, #(diffSet p.1 p.2) := by
      simp only [sep, card_filter, diffSet]
      exact sum_comm
    have hoff : ∑ p ∈ S ×ˢ S, #(diffSet p.1 p.2) = ∑ p ∈ S.offDiag, #(diffSet p.1 p.2) := by
      rw [← sum_filter_add_sum_filter_not (S ×ˢ S) (fun p ↦ p.1 = p.2)]
      have h0 : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 = p.2), #(diffSet p.1 p.2) = 0 :=
        sum_eq_zero fun p hp ↦ by rw [(mem_filter.mp hp).2, diffSet_self, card_empty]
      rw [h0, zero_add]
      congr 1
      ext p
      simp [mem_offDiag, mem_product, and_assoc]
    rw [hswap, hoff]
    calc ∑ p ∈ S.offDiag, #(diffSet p.1 p.2) ≤ ∑ _p ∈ S.offDiag, 6 := sum_le_sum fun p hp ↦ by
          obtain ⟨h1, h2, -⟩ := mem_offDiag.mp hp
          exact hpair _ h1 _ h2
      _ = 1260 := by rw [sum_const, offDiag_card, hS15, smul_eq_mul]
  set F := univ.filter fun v ↦ ¬∀ X ∈ S, X.mate v = X₀.mate v with hFdef
  have hsepF : ∀ v ∈ F, 168 ≤ sep v := by
    intro v hv
    have hv' := (mem_filter.mp hv).2
    push Not at hv'
    obtain ⟨X, hX, hXv⟩ := hv'
    have hsq := sum_card_sq_le hV hn hU hΦ hS hS15 hX hX₀ hXv
    have htot := card_filter_add_card_filter_not (s := S ×ˢ S)
      (fun p : PerfectMatching V × PerfectMatching V ↦ p.1.mate v = p.2.mate v)
    rw [card_product, hS15, card_filter_same_eq] at htot
    simp only [sep, ne_eq] at htot ⊢
    omega
  have hF : #F ≤ 7 := by
    have h1 : #F * 168 ≤ ∑ v ∈ F, sep v := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum hsepF
    have h2 : ∑ v ∈ F, sep v ≤ ∑ v, sep v := sum_le_sum_of_subset (subset_univ F)
    omega
  set Pin := univ.filter fun v ↦ ∀ X ∈ S, X.mate v = X₀.mate v with hPindef
  have hPinF : #Pin + #F = 2 * n := by
    rw [card_filter_add_card_filter_not, card_univ, hV]
  have hPin_mate : ∀ v ∈ Pin, X₀.mate v ∈ Pin := by
    intro v hv
    simp only [Pin, mem_filter, mem_univ, true_and] at hv ⊢
    intro X hX
    rw [mate_mate]
    have h := congrArg X.mate (hv X hX)
    rw [mate_mate] at h
    exact h.symm
  set E := Pin.image fun v ↦ s(v, X₀.mate v) with hEdef
  have hPinE : #Pin = 2 * #E := by
    rw [card_eq_sum_card_fiberwise (f := fun v ↦ s(v, X₀.mate v)) (t := E)
      (fun v hv ↦ mem_image_of_mem _ hv)]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he ↦ ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.mp he
    have hfib : Pin.filter (fun v ↦ s(v, X₀.mate v) = s(u, X₀.mate u)) = {u, X₀.mate u} := by
      ext v
      simp only [mem_filter, mem_insert, mem_singleton, Sym2.eq_iff]
      constructor
      · rintro ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨hu, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hPin_mate u hu, Or.inr ⟨rfl, mate_mate _ _⟩⟩
    rw [hfib, card_pair (X₀.mate_ne u).symm]
  have hEdiag : ∀ e ∈ (E : Set (Sym2 V)), ¬e.IsDiag := by
    intro e he
    obtain ⟨u, -, rfl⟩ := mem_image.mp he
    rw [Sym2.mk_isDiag_iff]
    exact (X₀.mate_ne u).symm
  refine ⟨X₀, E, ?_, by omega, ?_⟩
  · intro e he
    obtain ⟨u, -, rfl⟩ := mem_image.mp he
    rw [SimpleGraph.mem_edgeSet, toGraph_adj]
  · intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]
      exact zero_mem _
    obtain ⟨P, rfl⟩ := hΦ x hx hx0
    refine (rowW_mem_matchingStar_iff hV hn P hEdiag).mpr fun e he ↦ ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.mp he
    rw [SimpleGraph.mem_edgeSet, toGraph_adj]
    exact (mem_filter.mp hu).2 P ((hS P).mpr hx)

/-- `L_E ≤ L_(E')` for `E' ⊆ E`. -/
theorem matchingStar_anti {E E' : Set (Sym2 V)} (h : E' ⊆ E) : matchingStar E ≤ matchingStar E' :=
  fun _ hx ↦ mem_matchingStar.mpr fun e he ↦ mem_matchingStar.mp hx e (h he)

/-- **Proposition 3.3** of `results/audit-conjectures-extend.md` (organize-archive ad11c88),
verified in `results/audit-conjectures-factcheck-extend.md` row 16 (ad11c88), given its one
geometric input `hsix` (Theorem 3.2 of the source). Every 4-dimensional `U ⊆ W V` with
`U ∖ 0 ⊆ Φ` is `L_E` for a set `E` of `n - 3` edges of a perfect matching `R`. The counting core
`exists_le_matchingStar_of_card_diffSet_le` gives `U ≤ L_E` with `|E| ≥ n - 3`, and
`finrank_matchingStar` gives `dim L_E = 2^(n-1-|E|)`, so `|E| = n - 3` and `U = L_E`. -/
theorem exists_eq_matchingStar_of_card_diffSet_le (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    (hsix : ∀ X Y Z : PerfectMatching V, rowW X + rowW Y + rowW Z = 0 → #(diffSet X Y) ≤ 6)
    (hU : finrank F₂ U = 4) (hΦ : ∀ x ∈ U, x ≠ 0 → ∃ P, rowW P = x) :
    ∃ R : PerfectMatching V, ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ R.toGraph.edgeSet ∧
      #E = n - 3 ∧ U = matchingStar (E : Set (Sym2 V)) := by
  obtain ⟨R, E, hE, hcard, hle⟩ := exists_le_matchingStar_of_card_diffSet_le hV hn hsix hU hΦ
  have hn3 : 3 ≤ n := by
    have h := Submodule.finrank_le U
    rw [hU, finrank_W_eq_of_card hV hn] at h
    by_contra! h3
    have : 2 ^ (n - 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hE3 : #E = n - 3 := by
    by_contra hne
    obtain ⟨E', hE'E, hE'⟩ := exists_subset_card_eq (s := E) (n := n - 2) (by omega)
    have hE'R : (E' : Set (Sym2 V)) ⊆ R.toGraph.edgeSet := (coe_subset.mpr hE'E).trans hE
    have h2 := finrank_matchingStar hV hn R hE'R (by omega)
    have h4 := Submodule.finrank_mono (hle.trans (matchingStar_anti (coe_subset.mpr hE'E)))
    rw [hU, h2, hE', show n - 1 - (n - 2) = 1 by omega] at h4
    omega
  refine ⟨R, E, hE, hE3, Submodule.eq_of_le_of_finrank_eq hle ?_⟩
  rw [hU, finrank_matchingStar hV hn R hE (by omega), hE3, show n - 1 - (n - 3) = 2 by omega]
  norm_num

end Solid

end Pairing.PerfectMatching
