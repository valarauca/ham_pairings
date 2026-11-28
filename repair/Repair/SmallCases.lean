import Pairing.Affine
import Repair.Covering.Witness

/-!
# No zero states below the threshold: `Z_m = ∅` for `1 ≤ m ≤ 5`

Paper II, Proposition `prop:small` (`paper/main.tex`, ham_pairings 760493d). The check copies the
census of `Repair/ExceptionalSix.lean` (main 62377e4): a kernel search over the perfect matchings
that pair `∞` with `0`, with the leaf test `hamSome`, and a translation that moves the partner of
`∞` to `0`.

* `verts m` : every vertex of `V_m`, `∞` first. `pairInfZero m` : the partial pairing `∞ ↔ 0`.
* `searchOK m` : no perfect matching of `V_m` that pairs `∞` with `0` is a zero state. The search
  has `(2m - 3)!!` leaves, `1, 1, 3, 15, 105` for `m = 1, …, 5`.
* `not_isZeroState_of_searchOK` : translations reduce every matching to one that pairs `∞` with
  `0`, so `searchOK m` rules out every zero state of `V_m`.
* `isEmpty_zeroState_of_le_five`, `zeroCount_eq_zero_of_le_five` : `Z_m = ∅` for `m ≤ 5`.

The same enumeration, without the translation, is `paper/scripts/zero_states_small.py`
(ham_pairings ea92e46).
-/

namespace Pairing

namespace RoundRobin.Canonical

namespace SmallCases

open PerfectMatching Covering

variable {m : ℕ} [NeZero m]

/-- Every vertex of `V_m`, with `∞` first (Paper II `prop:small`). -/
def verts (m : ℕ) : List (Vertex m) :=
  none :: (List.range (2 * m - 1)).map fun x : ℕ ↦ some (x : ZMod (2 * m - 1))

/-- `verts m` lists every vertex of `V_m` (Paper II `prop:small`). -/
theorem mem_verts (v : Vertex m) : v ∈ verts m := by
  rcases v with _ | x
  · exact List.mem_cons_self
  · rw [verts, List.mem_cons, List.mem_map]
    exact Or.inr ⟨x.val, List.mem_range.mpr x.val_lt, by rw [ZMod.natCast_zmod_val]⟩

/-- The partial pairing `∞ ↔ 0` of `V_m` (Paper II `prop:small`). -/
def pairInfZero (m : ℕ) : Vertex m → Option (Vertex m) :=
  pairUp (fun _ ↦ none) none (some 0)

omit [NeZero m] in
/-- The pairing `∞ ↔ 0` is symmetric (Paper II `prop:small`). -/
theorem partialSymm_pairInfZero : PartialSymm (pairInfZero m) :=
  PartialSymm.pairUp (fun _ _ h ↦ by simp at h) (Option.some_ne_none 0) rfl rfl

/-- The search over the perfect matchings of `V_m` that pair `∞` with `0`: each one closes a
single cycle with some `F_t` (Paper II `prop:small`). -/
def searchOK (m : ℕ) [NeZero m] : Bool :=
  allComplete (hamSome (2 * m - 1) m) (verts m) (2 * m) (pairInfZero m)

/-- Translations preserve zero states, for every `m` (Paper II `prop:small`). It is
`PSL211.isZeroState_shift_smul` of `Repair/ExceptionalSix.lean` (main 62377e4) at every `m`. -/
theorem isZeroState_shift_smul (b : ZMod (2 * m - 1)) {P : PerfectMatching (Vertex m)}
    (hP : IsZeroState (factor m) P) : IsZeroState (factor m) (shift m b • P) := by
  intro t h
  apply hP (t - b)
  rw [← ham_smul (shift m b), shift_smul_factor, sub_add_cancel]
  exact h

/-- If the search succeeds, `V_m` has no zero state (Paper II `prop:small`). A zero state `P`
with `P(∞) = x` translates by `-x` to a zero state that pairs `∞` with `0`, which the search
rules out. -/
theorem not_isZeroState_of_searchOK (h : searchOK m = true) (P : PerfectMatching (Vertex m)) :
    ¬IsZeroState (factor m) P := by
  intro hP
  obtain ⟨x, hx⟩ : ∃ x, P.mate none = some x := Option.ne_none_iff_exists'.1 (P.mate_ne none)
  have h0 : (shift m (-x) • P).mate none = some 0 := by
    rw [smul_mate, shift_inv_none, hx, shift_some, add_neg_cancel]
  exact not_isZeroState_of_allComplete (modulus_odd m) mem_verts partialSymm_pairInfZero h
    ((extends_none _).pairUp h0) (isZeroState_shift_smul (-x) hP)

/-- The search succeeds at `m = 1`, one leaf (Paper II `prop:small`). -/
theorem searchOK_one : searchOK 1 = true := by
  decide +kernel

/-- The search succeeds at `m = 2`, one leaf (Paper II `prop:small`). -/
theorem searchOK_two : searchOK 2 = true := by
  decide +kernel

/-- The search succeeds at `m = 3`, `3` leaves (Paper II `prop:small`). -/
theorem searchOK_three : searchOK 3 = true := by
  decide +kernel

/-- The search succeeds at `m = 4`, `15` leaves (Paper II `prop:small`). -/
theorem searchOK_four : searchOK 4 = true := by
  decide +kernel

/-- The search succeeds at `m = 5`, `105` leaves (Paper II `prop:small`). -/
theorem searchOK_five : searchOK 5 = true := by
  decide +kernel

/-- The search succeeds for every `m ≤ 5` (Paper II `prop:small`). -/
theorem searchOK_of_le_five (hm : m ≤ 5) : searchOK m = true := by
  have h1 := NeZero.pos m
  interval_cases m
  exacts [searchOK_one, searchOK_two, searchOK_three, searchOK_four, searchOK_five]

/-- **No zero states for `m ≤ 5`** (Paper II Proposition `prop:small`). For `1 ≤ m ≤ 5` no
perfect matching of `V_m` is a zero state of the round-robin factorization. -/
theorem not_isZeroState_of_le_five (hm : m ≤ 5) (P : PerfectMatching (Vertex m)) :
    ¬IsZeroState (factor m) P :=
  not_isZeroState_of_searchOK (searchOK_of_le_five hm) P

/-- **`Z_m = ∅` for `1 ≤ m ≤ 5`** (Paper II Proposition `prop:small`). -/
theorem isEmpty_zeroState_of_le_five (hm : m ≤ 5) : IsEmpty (ZeroState m) :=
  ⟨fun P ↦ not_isZeroState_of_le_five hm P.1 P.2⟩

/-- **`|Z_m| = 0` for `1 ≤ m ≤ 5`** (Paper II Proposition `prop:small`). -/
theorem zeroCount_eq_zero_of_le_five (hm : m ≤ 5) : zeroCount m = 0 :=
  Fintype.card_eq_zero_iff.mpr (isEmpty_zeroState_of_le_five hm)

end SmallCases

end RoundRobin.Canonical

end Pairing
