import Repair.Covering.Witness
import Repair.LowerBound.ZeroCore

/-!
# The factor tail at `n = 13` has repair distance `1`

Paper II, Remark `rem:thirteen` (`paper/main.tex`, ham_pairings 760493d). At `m = 7`, `n = 13`,
the factor tail is `T(13) = F_{10} ∖ {16, 25, 34} = {∞ 10, 0 7, 8 12, 9 11}` in the original
labels of `FactorCap.factorTail` (`repair/Repair/FactorCap/Tail.lean`, main 62377e4).

* `zeroThirteen` : the matching `{∞ 10, 0 7, 8 12, 1 5, 2 6, 3 9, 4 11}`. It keeps every edge of
  `T(13)` except `9 11`. In the centered labels `x = 2v - 7` it is
  `{∞ 0, 6 -6, 4 -4, -5 3, -3 5, -1 -2, 1 2}`, and the missing edge is `e_2 = {2, -2}`.
* `isZeroState_zeroThirteen` : it is a zero state, by the walk certificate `ClosedMiss` of
  `Repair/Covering/Witness.lean` (main 62377e4) for each of the 13 factors.
* `tailDist_zeroThirteen` : `|T(13) ∖ P| = 1`.
* `rho_factorTail_thirteen` : `ρ(T(13)) = 1`. The lower bound is `one_le_tailDist_factorTail`
  (`thm:kone`, `repair/Repair/LowerBound/ZeroCore.lean`, main 62377e4).

The matching was found by a search over the `4 · 105` matchings that keep three of the four edges
of `T(13)`. Exactly two of them are zero states, and both drop the edge `9 11`.
-/

namespace Pairing

namespace RoundRobin.Canonical

namespace ThirteenCap

open PerfectMatching Covering Covering.Witness

/-- The pairs of `zeroThirteen` in the original labels, with `13 = ∞` (Paper II
`rem:thirteen`). -/
def zeroThirteenPairs : List (ℕ × ℕ) :=
  [(10, 13), (0, 7), (8, 12), (1, 5), (2, 6), (3, 9), (4, 11)]

/-- The perfect matching `{∞ 10, 0 7, 8 12, 1 5, 2 6, 3 9, 4 11}` of `V_7` (Paper II
`rem:thirteen`). -/
def zeroThirteen : PerfectMatching (Vertex 7) :=
  mkMatching (natPairs 7 zeroThirteenPairs) (by decide +kernel) (by decide +kernel)

/-- `zeroThirteen` is a zero state: for each `t ∈ ℤ/13` the alternating walk from `∞` closes up
before it visits every vertex (Paper II `rem:thirteen`). -/
theorem isZeroState_zeroThirteen : IsZeroState (factor 7) zeroThirteen :=
  isZeroState_of_closedMiss (j := 7) (modulus_odd 7) (by decide +kernel)

/-- `zeroThirteen` misses exactly one edge of the factor tail `T(13)`, the edge `9 11`
(Paper II `rem:thirteen`). -/
theorem tailDist_zeroThirteen : tailDist zeroThirteen (FactorCap.factorTail 7 (by omega)) = 1 := by
  decide +kernel

/-- **`ρ(T(13)) ≤ 1`** (Paper II Remark `rem:thirteen`). Some zero state of `V_7` misses exactly
one edge of the factor tail `T(13)`. -/
theorem exists_tailDist_factorTail_thirteen_eq_one :
    ∃ P : ZeroState 7, tailDist P.1 (FactorCap.factorTail 7 (by omega)) = 1 :=
  ⟨⟨zeroThirteen, isZeroState_zeroThirteen⟩, tailDist_zeroThirteen⟩

/-- **`ρ(T(13)) = 1`** (Paper II Remark `rem:thirteen`). Every zero state of `V_7` misses at least
one edge of the factor tail `T(13)`, by `one_le_tailDist_factorTail` (`thm:kone`), and
`zeroThirteen` misses exactly one. -/
theorem rho_factorTail_thirteen :
    (∀ P : ZeroState 7, 1 ≤ tailDist P.1 (FactorCap.factorTail 7 (by omega))) ∧
      ∃ P : ZeroState 7, tailDist P.1 (FactorCap.factorTail 7 (by omega)) = 1 :=
  ⟨one_le_tailDist_factorTail (by omega), exists_tailDist_factorTail_thirteen_eq_one⟩

/-- **`ρ(T(13)) = 1`** as a least value (Paper II Remark `rem:thirteen`). The least of the
distances `|T(13) ∖ P|` over the zero states `P` of `V_7` is `1`. -/
theorem isLeast_tailDist_factorTail_thirteen :
    IsLeast (Set.range fun P : ZeroState 7 ↦ tailDist P.1 (FactorCap.factorTail 7 (by omega))) 1 :=
  ⟨exists_tailDist_factorTail_thirteen_eq_one,
    fun _ ⟨P, hP⟩ ↦ hP ▸ one_le_tailDist_factorTail (by omega) P⟩

end ThirteenCap

end RoundRobin.Canonical

end Pairing
