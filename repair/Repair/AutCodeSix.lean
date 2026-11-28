import Clifford.CollinearTriples
import Repair.AutCode

/-!
# The six-vertex bound, and the solids and stabilizer theorems without hypotheses

`Repair.Solids` and `Repair.AutCode` (ham_pairings main d5ae36a) prove the solids theorem and
`Stab_(GL(W V))(Φ) = ρ(S_V)` given the six-vertex bound `hsix`. Here `hsix` is proved from the
collinear-triple classification `rowW_add_add_eq_zero_iff`
(`clifford/Clifford/CollinearTriples.lean`, ham-spin c7b3809), Theorem 3.2 of
`results/audit-conjectures-extend.md` (organize-archive ad11c88), and the three theorems are
restated without it.

## Main results

* `card_diffSet_le_six` : three fingerprints summing to `0` come from matchings that differ in at
  most six vertices.
* `exists_eq_matchingStar_of_finrank_eq_four` : Proposition 3.3 of the source, every solid inside
  `Φ` is `L_E` with `|E| = n - 3`.
* `exists_eq_ρW_of_forall_rowW` and `forall_exists_rowW_iff_exists_ρW` : Theorem 3.5 of the
  source, `Stab_(GL(W V))(Φ) = ρ(S_V)` for `n ≥ 4`.
-/

open Finset Module

namespace Pairing.PerfectMatching

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- The six-vertex bound `hsix` of `Repair.Solids` and `Repair.AutCode` (main d5ae36a): if
`φ(X) + φ(Y) + φ(Z) = 0` then `X` and `Y` give different partners to at most six vertices. By
`rowW_add_add_eq_zero_iff` (ham-spin c7b3809), `Y = τ X` for a three-cycle `τ`, and
`card_diffSet_smul_le` (main d5ae36a) bounds `diffSet X (τ X)`. Theorem 3.2 of
`results/audit-conjectures-extend.md` (organize-archive ad11c88). -/
theorem card_diffSet_le_six (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    {X Y Z : PerfectMatching V} (h : rowW X + rowW Y + rowW Z = 0) : #(diffSet X Y) ≤ 6 := by
  by_cases hXY : X = Y
  · simp [hXY, diffSet_self]
  obtain ⟨τ, hτ, rfl, -⟩ := (rowW_add_add_eq_zero_iff hV hn hXY).mp h
  exact card_diffSet_smul_le hτ X

/-- Proposition 3.3 of `results/audit-conjectures-extend.md` (organize-archive ad11c88), with no
hypothesis: a `4`-dimensional subspace `U` of `W V` whose nonzero vectors are fingerprints is
`L_E` for a set `E` of `n - 3` edges of one perfect matching
(`exists_eq_matchingStar_of_card_diffSet_le`, main d5ae36a, with `card_diffSet_le_six`). -/
theorem exists_eq_matchingStar_of_finrank_eq_four (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    {U : Submodule F₂ (W V)} (hU : finrank F₂ U = 4) (hΦ : ∀ x ∈ U, x ≠ 0 → ∃ P, rowW P = x) :
    ∃ R : PerfectMatching V, ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ R.toGraph.edgeSet ∧
      #E = n - 3 ∧ U = matchingStar (E : Set (Sym2 V)) :=
  exists_eq_matchingStar_of_card_diffSet_le hV hn (fun _ _ _ h ↦ card_diffSet_le_six hV hn h) hU
    hΦ

/-- Theorem 3.5 of `results/audit-conjectures-extend.md` (organize-archive ad11c88), with no
hypothesis: for `n ≥ 4`, a linear automorphism `g` of `W V` that maps fingerprints to
fingerprints is `ρ(τ)` for a permutation `τ` of `V` (`exists_eq_ρW_of_card_diffSet_le`, main
d5ae36a, with `card_diffSet_le_six`). -/
theorem exists_eq_ρW_of_forall_rowW (hV : Fintype.card V = 2 * n) (hn4 : 4 ≤ n)
    {g : W V ≃ₗ[F₂] W V} (hg : ∀ P, ∃ Q, g (rowW P) = rowW Q) :
    ∃ τ : Equiv.Perm V, (g : W V →ₗ[F₂] W V) = ρW τ :=
  exists_eq_ρW_of_card_diffSet_le hg (fun _ _ _ h ↦ card_diffSet_le_six hV (by omega) h) hV hn4

/-- `Stab_(GL(W V))(Φ) = ρ(S_V)` for `n ≥ 4`, with no hypothesis: a linear automorphism of `W V`
maps fingerprints to fingerprints iff it is some `ρ(τ)` (`forall_exists_rowW_iff`, main d5ae36a,
with `card_diffSet_le_six`). Theorem 3.5 of `results/audit-conjectures-extend.md`
(organize-archive ad11c88). -/
theorem forall_exists_rowW_iff_exists_ρW (hV : Fintype.card V = 2 * n) (hn4 : 4 ≤ n)
    (g : W V ≃ₗ[F₂] W V) :
    (∀ P, ∃ Q, g (rowW P) = rowW Q) ↔ ∃ τ : Equiv.Perm V, (g : W V →ₗ[F₂] W V) = ρW τ :=
  forall_exists_rowW_iff (fun _ _ _ h ↦ card_diffSet_le_six hV (by omega) h) hV hn4 g

end Pairing.PerfectMatching
