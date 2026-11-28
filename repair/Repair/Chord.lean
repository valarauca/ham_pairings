import Repair.ZeroState

/-!
# Chords of a common width close up under a factor

Paper II, Lemma `lem:chord` (`paper/main.tex`, ham_pairings 760493d), in the generality stated.
Fix `δ ∈ ℤ/n`, `n = 2m - 1`, with `2δ ≠ 0`, and put `e_b = {b - δ, b + δ}`.
`SumCover.blocks_baseCore` (`repair/Repair/SumCover.lean`, main 62377e4) is the case of two
distinct centers of the sum-cover core, whose chords are disjoint.

* `chord δ b` : the chord `e_b`, as a set of labels.
* `chord_add_ne`, `chord_sub_ne` : if `e_b` and `e_{b'}` are equal or disjoint, then
  `b' + δ ≠ b - δ` and `b' - δ ≠ b + δ`. For equal chords this uses that `n` is odd, so `2δ ≠ 0`
  forces `4δ ≠ 0`.
* `chord_union_reflect` : if moreover `b + b' = 2t`, then `x ↦ 2t - x` maps `e_b ∪ e_{b'}` into
  itself without fixed points. In particular `t ∉ e_b ∪ e_{b'}` (`notMem_chord_union`).
* `chord_union_closed` : `e_b ∪ e_{b'}` is closed under `F_t`.
* `blocks_of_chord` : a partial matching that contains `e_b` and `e_{b'}` blocks `F_t`.
-/

namespace Pairing

namespace RoundRobin.Canonical

open PerfectMatching

variable {m : ℕ} [NeZero m]

/-- The chord `e_b = {b - δ, b + δ}` of `ℤ/(2m - 1)` (Paper II `lem:chord`). -/
def chord (δ b : ZMod (2 * m - 1)) : Finset (ZMod (2 * m - 1)) :=
  {b - δ, b + δ}

omit [NeZero m] in
/-- `x ∈ e_b` iff `x = b - δ` or `x = b + δ` (Paper II `lem:chord`). -/
theorem mem_chord {δ b x : ZMod (2 * m - 1)} : x ∈ chord δ b ↔ x = b - δ ∨ x = b + δ := by
  rw [chord, Finset.mem_insert, Finset.mem_singleton]

/-- `2δ ≠ 0` forces `4δ ≠ 0`, since `2` is a unit modulo the odd number `2m - 1` (Paper II
`lem:chord`). -/
theorem four_mul_ne_zero_of_two_mul {δ : ZMod (2 * m - 1)} (hδ : 2 * δ ≠ 0) : 4 * δ ≠ 0 := by
  intro h
  apply hδ
  rw [← (isUnit_two (modulus_odd m)).mul_right_eq_zero]
  linear_combination h

/-- If `e_b` and `e_{b'}` are equal or disjoint, then `b' + δ ≠ b - δ` (Paper II `lem:chord`). -/
theorem chord_add_ne {δ b b' : ZMod (2 * m - 1)} (hδ : 2 * δ ≠ 0)
    (hd : chord δ b = chord δ b' ∨ Disjoint (chord δ b) (chord δ b')) : b' + δ ≠ b - δ := by
  intro h
  rcases hd with he | hd
  · have hm : b + δ ∈ chord δ b' := he ▸ mem_chord.mpr (Or.inr rfl)
    rcases mem_chord.mp hm with h1 | h1
    · exact four_mul_ne_zero_of_two_mul hδ (by linear_combination h1 + h)
    · exact hδ (by linear_combination h1 + h)
  · exact Finset.disjoint_left.mp hd (mem_chord.mpr (Or.inl rfl))
      (mem_chord.mpr (Or.inr h.symm))

/-- If `e_b` and `e_{b'}` are equal or disjoint, then `b' - δ ≠ b + δ` (Paper II `lem:chord`). -/
theorem chord_sub_ne {δ b b' : ZMod (2 * m - 1)} (hδ : 2 * δ ≠ 0)
    (hd : chord δ b = chord δ b' ∨ Disjoint (chord δ b) (chord δ b')) : b' - δ ≠ b + δ := by
  intro h
  rcases hd with he | hd
  · have hm : b - δ ∈ chord δ b' := he ▸ mem_chord.mpr (Or.inl rfl)
    rcases mem_chord.mp hm with h1 | h1
    · exact hδ (by linear_combination -h1 - h)
    · exact four_mul_ne_zero_of_two_mul hδ (by linear_combination -h1 - h)
  · exact Finset.disjoint_left.mp hd (mem_chord.mpr (Or.inr rfl))
      (mem_chord.mpr (Or.inl h.symm))

/-- **The reflection of two chords** (Paper II `lem:chord`). If `2δ ≠ 0`, `e_b` and `e_{b'}` are
equal or disjoint and `b + b' = 2t`, then `x ↦ 2t - x` maps `e_b ∪ e_{b'}` into itself without
fixed points: it swaps `b ∓ δ` with `b' ± δ`. -/
theorem chord_union_reflect {δ b b' t : ZMod (2 * m - 1)} (hδ : 2 * δ ≠ 0)
    (hd : chord δ b = chord δ b' ∨ Disjoint (chord δ b) (chord δ b')) (hbt : b + b' = 2 * t) :
    ∀ x ∈ chord δ b ∪ chord δ b', 2 * t - x ∈ chord δ b ∪ chord δ b' ∧ 2 * t - x ≠ x := by
  have h1 := chord_add_ne hδ hd
  have h2 := chord_sub_ne hδ hd
  intro x hx
  rw [Finset.mem_union, mem_chord, mem_chord] at hx
  simp only [Finset.mem_union, mem_chord]
  rcases hx with (rfl | rfl) | (rfl | rfl)
  · rw [show 2 * t - (b - δ) = b' + δ by linear_combination -hbt]
    exact ⟨Or.inr (Or.inr rfl), h1⟩
  · rw [show 2 * t - (b + δ) = b' - δ by linear_combination -hbt]
    exact ⟨Or.inr (Or.inl rfl), h2⟩
  · rw [show 2 * t - (b' - δ) = b + δ by linear_combination -hbt]
    exact ⟨Or.inl (Or.inr rfl), h2.symm⟩
  · rw [show 2 * t - (b' + δ) = b - δ by linear_combination -hbt]
    exact ⟨Or.inl (Or.inl rfl), h1.symm⟩

/-- The center `t` of `F_t` lies on neither chord (Paper II `lem:chord`). -/
theorem notMem_chord_union {δ b b' t : ZMod (2 * m - 1)} (hδ : 2 * δ ≠ 0)
    (hd : chord δ b = chord δ b' ∨ Disjoint (chord δ b) (chord δ b')) (hbt : b + b' = 2 * t) :
    t ∉ chord δ b ∪ chord δ b' := fun ht ↦
  (chord_union_reflect hδ hd hbt t ht).2 (by ring)

/-- **Lemma `lem:chord`** (Paper II). If `2δ ≠ 0`, the chords `e_b` and `e_{b'}` are equal or
disjoint and `b + b' ≡ 2t`, then `e_b ∪ e_{b'}` is closed under `F_t`. -/
theorem chord_union_closed {δ b b' t : ZMod (2 * m - 1)} (hδ : 2 * δ ≠ 0)
    (hd : chord δ b = chord δ b' ∨ Disjoint (chord δ b) (chord δ b')) (hbt : b + b' = 2 * t) :
    ∀ v ∈ (chord δ b ∪ chord δ b').image some,
      (factor m t).mate v ∈ (chord δ b ∪ chord δ b').image some := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  have hxt : x ≠ t := fun h ↦ notMem_chord_union hδ hd hbt (h ▸ hx)
  change mateFn t (some x) ∈ _
  rw [mateFn_of_ne t x hxt]
  exact Finset.mem_image_of_mem _ (chord_union_reflect hδ hd hbt x hx).1

/-- **Lemma `lem:chord`, blocking form** (Paper II). Under the hypotheses of
`chord_union_closed`, a set of edges `A` that contains `e_b` and `e_{b'}` blocks `F_t`. -/
theorem blocks_of_chord {A : Finset (Sym2 (Vertex m))} {δ b b' t : ZMod (2 * m - 1)}
    (hδ : 2 * δ ≠ 0) (hd : chord δ b = chord δ b' ∨ Disjoint (chord δ b) (chord δ b'))
    (hbt : b + b' = 2 * t) (hb : s(some (b - δ), some (b + δ)) ∈ A)
    (hb' : s(some (b' - δ), some (b' + δ)) ∈ A) : Blocks A (factor m t) := by
  refine blocks_factor A t (chord δ b ∪ chord δ b') ⟨b - δ, by simp [mem_chord]⟩ (fun x hx ↦ ?_)
    (chord_union_reflect hδ hd hbt)
  rw [Finset.mem_union, mem_chord, mem_chord] at hx
  rcases hx with (rfl | rfl) | (rfl | rfl)
  · exact ⟨b + δ, by simp [mem_chord], hb⟩
  · exact ⟨b - δ, by simp [mem_chord], by rw [Sym2.eq_swap]; exact hb⟩
  · exact ⟨b' + δ, by simp [mem_chord], hb'⟩
  · exact ⟨b' - δ, by simp [mem_chord], by rw [Sym2.eq_swap]; exact hb'⟩

end RoundRobin.Canonical

end Pairing
