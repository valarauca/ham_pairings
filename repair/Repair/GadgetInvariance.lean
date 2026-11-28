import Repair.AutCode
import Repair.DensityFloor
import Repair.RandomFamily.RepairBound

/-!
# The repair radius depends on the gadget only up to `6`

Paper II, Definition `def:repair` and §1.2 (`subsec:repair`, `paper/main.tex`, ham_pairings
760493d), and the gadget-invariance remark of `paper/main_draft_v2.tex` (ham_pairings
760493d), which is Lemma 1 of `results/family-gadget-contra.md` §1 (organize-archive 4f654aa).
For a class `𝒵` of perfect matchings of `V_m`, the gadget-free covering radius of Aw and Ku is
`R(𝒵) = max_M min_{P ∈ 𝒵} |M ∖ P|` over all perfect matchings `M` of `V_m`.

* `PerfectMatching.matchDist P M` : `|M ∖ P|`, the edges of `M` that are not edges of `P`, through
  `PerfectMatching.edges` of `Repair/AutCode.lean` (main 62377e4).
* `tailDist_le_matchDist`, `matchDist_le_tailDist_add` : `|T ∖ P| ≤ |M ∖ P|` for `M ⊇ T`, and
  `|M ∖ P| ≤ |T ∖ P| + |G|` for a tail `T` that keeps every edge of `M` off `G`.
* `RandomFamily.CoverBoundFor 𝒵 K` : `R(𝒵) ≤ K`, in the form of `RandomFamily.RepairBoundFor`
  (`Repair/RandomFamily/RepairBound.lean`, main 62377e4).
* `repairBoundFor_of_coverBoundFor` : `N(𝒵, G) ≤ R(𝒵)`. `coverBoundFor_of_repairBoundFor` :
  `R(𝒵) ≤ N(𝒵, G) + 6` for a six-vertex gadget. `repairBoundFor_add_six` and `repairBound_add_six` :
  `N(𝒵, G') ≤ N(𝒵, G) + 6`, so `|N(𝒵, G) - N(𝒵, G')| ≤ 6`.
* `repairRadius`, `coverRadius` : `N(𝒵, G)` and `R(𝒵)` as values in `ℕ∞`, with `min ∅ = ⊤`.
  `repairRadius_le_coverRadius`, `coverRadius_le_repairRadius_add`,
  `repairRadius_le_repairRadius_add` : the same three bounds as inequalities of numbers.
-/

namespace Pairing

namespace PerfectMatching

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `|M ∖ P|`, the number of edges of the perfect matching `M` that are not edges of `P`
(Paper II `subsec:repair`, gadget invariance). It is `tailDist` with an empty gadget. -/
def matchDist (P M : PerfectMatching V) : ℕ :=
  ((edges M).filter fun e ↦ e ∉ P.toGraph.edgeSet).card

/-- If `M` contains the tail `T`, then `|T ∖ P| ≤ |M ∖ P|` (Paper II `subsec:repair`, gadget
invariance). -/
theorem tailDist_le_matchDist {U : Finset V} {T : PerfectMatching U} {M : PerfectMatching V}
    (hM : ∀ u : U, M.mate u = T.mate u) (P : PerfectMatching V) :
    tailDist P T ≤ matchDist P M := by
  refine Finset.card_le_card fun e he ↦ ?_
  rw [Finset.mem_filter] at he ⊢
  refine ⟨?_, he.2⟩
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp he.1
  rw [← hM u]
  exact mk_mem_edges M u

/-- If the tail `T` of `V ∖ G` keeps every edge of `M` that misses `G`, then
`|M ∖ P| ≤ |T ∖ P| + |G|` (Paper II `subsec:repair`, gadget invariance). At most `|G|` edges of
`M` meet `G`. -/
theorem matchDist_le_tailDist_add {G : Finset V} {M : PerfectMatching V}
    {T : PerfectMatching (Gᶜ : Finset V)}
    (hT : ∀ u : (Gᶜ : Finset V), M.mate u ∈ Gᶜ → (T.mate u : V) = M.mate u)
    (P : PerfectMatching V) : matchDist P M ≤ tailDist P T + G.card := by
  have hsub : (edges M).filter (fun e ↦ e ∉ P.toGraph.edgeSet) ⊆
      (tailEdges T).filter (fun e ↦ e ∉ P.toGraph.edgeSet) ∪ G.image fun g ↦ s(g, M.mate g) := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp he.1
    rw [Finset.mem_union]
    by_cases hv : v ∈ G
    · exact Or.inr (Finset.mem_image_of_mem _ hv)
    by_cases hw : M.mate v ∈ G
    · refine Or.inr (Finset.mem_image.mpr ⟨M.mate v, hw, ?_⟩)
      rw [mate_mate, Sym2.eq_swap]
    · have hvU : v ∈ (Gᶜ : Finset V) := Finset.mem_compl.mpr hv
      refine Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨⟨v, hvU⟩, Finset.mem_univ _, ?_⟩, he.2⟩)
      rw [hT ⟨v, hvU⟩ (Finset.mem_compl.mpr hw)]
  calc matchDist P M ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ tailDist P T + G.card := Nat.add_le_add_left Finset.card_image_le _

end PerfectMatching

namespace RoundRobin.Canonical.RandomFamily

open PerfectMatching

variable {m : ℕ} [NeZero m]

/-- `R(𝒵) ≤ K` for a class `𝒵` (Paper II `subsec:repair`, gadget invariance): every perfect
matching `M` of `V_m` has some `P ∈ 𝒵` with `|M ∖ P| ≤ K`. This is the covering radius of Ku and
Aw, the form of `RepairBoundFor` with no gadget. -/
def CoverBoundFor (𝒵 : Finset (PerfectMatching (Vertex m))) (K : ℕ) : Prop :=
  ∀ M : PerfectMatching (Vertex m), ∃ P ∈ 𝒵, matchDist P M ≤ K

/-- **`N(𝒵, G) ≤ R(𝒵)`** (Paper II `subsec:repair`, gadget invariance). Complete a tail `T` to
any perfect matching `M ⊇ T`. A member of `𝒵` within `K` edges of `M` is within `K` edges of
`T`. -/
theorem repairBoundFor_of_coverBoundFor {𝒵 : Finset (PerfectMatching (Vertex m))}
    (G : Finset (Vertex m)) {K : ℕ} (h : CoverBoundFor 𝒵 K) : RepairBoundFor 𝒵 G K := by
  intro T
  obtain ⟨M, hM⟩ := exists_superset (by rw [card_vertex]; exact even_two_mul m)
    (isPartialMatching_tailEdges T)
  obtain ⟨P, hP, hd⟩ := h M
  exact ⟨P, hP, (tailDist_le_matchDist (fun u ↦
    mate_eq_of_mem hM (Finset.mem_image_of_mem _ (Finset.mem_univ u))) P).trans hd⟩

/-- **`R(𝒵) ≤ N(𝒵, G) + 6`** for a six-vertex gadget `G` (Paper II `subsec:repair`, gadget
invariance). Extend the edges of `M` that miss `G` to a tail `T`. A member of `𝒵` within `K`
edges of `T` misses at most `K` edges of `M` off `G` and the at most `6` edges that meet `G`. -/
theorem coverBoundFor_of_repairBoundFor {𝒵 : Finset (PerfectMatching (Vertex m))}
    {G : Finset (Vertex m)} (hG : G.card = 6) {K : ℕ} (h : RepairBoundFor 𝒵 G K) :
    CoverBoundFor 𝒵 (K + 6) := by
  intro M
  obtain ⟨-, hU⟩ := card_compl_gadget hG
  obtain ⟨T, hT⟩ := exists_extend_restrict M Gᶜ ⟨m - 3, by omega⟩
  obtain ⟨P, hP, hd⟩ := h T
  have hle := matchDist_le_tailDist_add hT P
  rw [hG] at hle
  exact ⟨P, hP, by omega⟩

/-- **`N(𝒵, G') ≤ N(𝒵, G) + 6`** for a six-vertex gadget `G` and any gadget `G'` (Paper II
`subsec:repair`, gadget invariance). With the same bound for `G` and `G'` exchanged,
`|N(𝒵, G) - N(𝒵, G')| ≤ 6`. -/
theorem repairBoundFor_add_six {𝒵 : Finset (PerfectMatching (Vertex m))}
    {G : Finset (Vertex m)} (hG : G.card = 6) (G' : Finset (Vertex m)) {K : ℕ}
    (h : RepairBoundFor 𝒵 G K) : RepairBoundFor 𝒵 G' (K + 6) :=
  repairBoundFor_of_coverBoundFor G' (coverBoundFor_of_repairBoundFor hG h)

/-- **`N_m(G') ≤ N_m(G) + 6`** for the round-robin zero states (Paper II `subsec:repair`, gadget
invariance), so `|N_m(G) - N_m(G')| ≤ 6` for any two six-vertex gadgets. -/
theorem repairBound_add_six {G : Finset (Vertex m)} (hG : G.card = 6) (G' : Finset (Vertex m))
    {K : ℕ} (h : RepairBound m G K) : RepairBound m G' (K + 6) :=
  (repairBoundFor_zeroStates_factor_iff G' (K + 6)).mp
    (repairBoundFor_add_six hG G' ((repairBoundFor_zeroStates_factor_iff G K).mpr h))

/-- `ρ_𝒵(T) = min_{P ∈ 𝒵} |T ∖ P|`, with `min ∅ = ⊤` (Paper II Definition `def:repair`). -/
noncomputable def repairDist (𝒵 : Finset (PerfectMatching (Vertex m))) {G : Finset (Vertex m)}
    (T : PerfectMatching (Gᶜ : Finset (Vertex m))) : ℕ∞ :=
  𝒵.inf fun P ↦ (tailDist P T : ℕ∞)

/-- The repair radius `N(𝒵, G) = max_T ρ_𝒵(T)` over the tails of `V_m ∖ G` (Paper II
Definition `def:repair`). -/
noncomputable def repairRadius (𝒵 : Finset (PerfectMatching (Vertex m))) (G : Finset (Vertex m)) :
    ℕ∞ :=
  Finset.univ.sup fun T : PerfectMatching (Gᶜ : Finset (Vertex m)) ↦ repairDist 𝒵 T

/-- The gadget-free covering radius `R(𝒵) = max_M min_{P ∈ 𝒵} |M ∖ P|` over the perfect
matchings `M` of `V_m`, with `min ∅ = ⊤` (Paper II `subsec:repair`, gadget invariance). -/
noncomputable def coverRadius (𝒵 : Finset (PerfectMatching (Vertex m))) : ℕ∞ :=
  Finset.univ.sup fun M : PerfectMatching (Vertex m) ↦ 𝒵.inf fun P ↦ (matchDist P M : ℕ∞)

/-- `N(𝒵, G) ≤ K` as a number is `RepairBoundFor 𝒵 G K` (Paper II Definition `def:repair`). -/
theorem repairRadius_le_iff {𝒵 : Finset (PerfectMatching (Vertex m))} {G : Finset (Vertex m)}
    {K : ℕ} : repairRadius 𝒵 G ≤ K ↔ RepairBoundFor 𝒵 G K := by
  simp only [repairRadius, repairDist, Finset.sup_le_iff, Finset.mem_univ, true_implies,
    Finset.inf_le_iff (ENat.natCast_lt_top K), Nat.cast_le]
  rfl

/-- `R(𝒵) ≤ K` as a number is `CoverBoundFor 𝒵 K` (Paper II `subsec:repair`, gadget
invariance). -/
theorem coverRadius_le_iff {𝒵 : Finset (PerfectMatching (Vertex m))} {K : ℕ} :
    coverRadius 𝒵 ≤ K ↔ CoverBoundFor 𝒵 K := by
  simp only [coverRadius, Finset.sup_le_iff, Finset.mem_univ, true_implies,
    Finset.inf_le_iff (ENat.natCast_lt_top K), Nat.cast_le]
  rfl

/-- Compare `x` with `y + c` in `ℕ∞` through the finite values of `y` (Paper II `subsec:repair`,
gadget invariance). -/
theorem le_add_of_forall_le_natCast {x y : ℕ∞} (c : ℕ) (h : ∀ K : ℕ, y ≤ K → x ≤ (K + c : ℕ)) :
    x ≤ y + c := by
  induction y with
  | top => simp
  | coe K => exact_mod_cast h K le_rfl

/-- **`N(𝒵, G) ≤ R(𝒵)`** as an inequality in `ℕ∞` (Paper II `subsec:repair`, gadget
invariance). -/
theorem repairRadius_le_coverRadius (𝒵 : Finset (PerfectMatching (Vertex m)))
    (G : Finset (Vertex m)) : repairRadius 𝒵 G ≤ coverRadius 𝒵 := by
  simpa using le_add_of_forall_le_natCast 0 fun K hK ↦
    repairRadius_le_iff.mpr (repairBoundFor_of_coverBoundFor G (coverRadius_le_iff.mp hK))

/-- **`R(𝒵) ≤ N(𝒵, G) + 6`** as an inequality in `ℕ∞`, for a six-vertex gadget `G` (Paper II
`subsec:repair`, gadget invariance). -/
theorem coverRadius_le_repairRadius_add (𝒵 : Finset (PerfectMatching (Vertex m)))
    {G : Finset (Vertex m)} (hG : G.card = 6) : coverRadius 𝒵 ≤ repairRadius 𝒵 G + 6 :=
  le_add_of_forall_le_natCast 6 fun _ hK ↦
    coverRadius_le_iff.mpr (coverBoundFor_of_repairBoundFor hG (repairRadius_le_iff.mp hK))

/-- **`N(𝒵, G') ≤ N(𝒵, G) + 6`** as an inequality in `ℕ∞`, for a six-vertex gadget `G` and
any gadget `G'` (Paper II `subsec:repair`, gadget invariance). For two six-vertex gadgets this
gives `|N(𝒵, G) - N(𝒵, G')| ≤ 6`. -/
theorem repairRadius_le_repairRadius_add (𝒵 : Finset (PerfectMatching (Vertex m)))
    {G : Finset (Vertex m)} (hG : G.card = 6) (G' : Finset (Vertex m)) :
    repairRadius 𝒵 G' ≤ repairRadius 𝒵 G + 6 :=
  (repairRadius_le_coverRadius 𝒵 G').trans (coverRadius_le_repairRadius_add 𝒵 hG)

end RoundRobin.Canonical.RandomFamily

end Pairing
