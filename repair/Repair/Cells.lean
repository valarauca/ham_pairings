import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cells of an arrangement of rational hyperplanes

Paper II, Lemma `lem:cells` (`paper/main.tex`, ham_pairings 760493d), in the generality stated.
For a real number `a`, `‖a‖ = |a - round a|` is its distance to the nearest integer and
`{a} = Int.fract a` is its fractional part. The cases that Section `sec:factor` uses are
`FactorCap.not_farey_hit_of_coprime`, `LowerBound.cellWitOK7_spec`, `LowerBound.diskOK_spec` and
`LowerBound.lineWitOK_spec` (main 62377e4).

* `continuous_abs_sub_round` : `a ↦ ‖a‖` is continuous, as the norm of `a` in `ℝ/ℤ`.
* `exists_int_of_abs_sub_round_eq` : `‖a‖ = ‖b‖` forces `a - b ∈ ℤ` or `a + b ∈ ℤ`.
* `exists_int_of_fract_eq_half` : `{a} = 1/2` forces `2a ∈ ℤ`.
* `lt_iff_lt_of_isPreconnected` : two continuous functions that never agree on a preconnected set
  compare the same way at every point of it.
* `cells_const` : the lemma for continuous functions `f_i` on a topological space.
* `cells_const_linear` : the statement of the paper, for linear forms with integer coefficients on
  `ℝ^d`.
-/

namespace Pairing

namespace Cells

/-- `a ↦ ‖a‖ = |a - round a|` is continuous, since it is the norm of `a` in `ℝ/ℤ` (Paper II
`lem:cells`). -/
theorem continuous_abs_sub_round : Continuous fun a : ℝ ↦ |a - round a| := by
  have h : (fun a : ℝ ↦ |a - round a|) = fun a : ℝ ↦ ‖(a : UnitAddCircle)‖ := by
    funext a
    rw [UnitAddCircle.norm_eq]
  rw [h]
  exact continuous_norm.comp (AddCircle.continuous_mk' (1 : ℝ))

/-- If `‖a‖ = ‖b‖`, then `a - b` or `a + b` is an integer (Paper II `lem:cells`). -/
theorem exists_int_of_abs_sub_round_eq {a b : ℝ} (h : |a - round a| = |b - round b|) :
    (∃ z : ℤ, a - b = z) ∨ ∃ z : ℤ, a + b = z := by
  rcases abs_eq_abs.mp h with h | h
  · exact Or.inl ⟨round a - round b, by push_cast; linarith⟩
  · exact Or.inr ⟨round a + round b, by push_cast; linarith⟩

/-- If `{a} = 1/2`, then `2a` is an integer (Paper II `lem:cells`). -/
theorem exists_int_of_fract_eq_half {a : ℝ} (h : Int.fract a = 1 / 2) : ∃ z : ℤ, 2 * a = z := by
  refine ⟨2 * ⌊a⌋ + 1, ?_⟩
  unfold Int.fract at h
  push_cast
  linarith

/-- Two functions that are continuous and never agree on a preconnected set `S` compare the same
way at any two points of `S` (Paper II `lem:cells`). -/
theorem lt_iff_lt_of_isPreconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {F G : X → ℝ} (hF : ContinuousOn F S) (hG : ContinuousOn G S)
    (hne : ∀ z ∈ S, F z ≠ G z) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    F x < G x ↔ F y < G y := by
  have key : ∀ {x y : X}, x ∈ S → y ∈ S → F x < G x → F y < G y := by
    intro x y hx hy h
    by_contra h'
    obtain ⟨z, hz, e⟩ := hS.intermediate_value₂ hx hy hF hG h.le (not_lt.mp h')
    exact hne z hz e
  exact ⟨key hx hy, key hy hx⟩

/-- **Lemma `lem:cells` for continuous functions** (Paper II). Let `f_i` be continuous real
functions on `X`, and let `S ⊆ X` be preconnected and meet none of the sets `2 f_i ∈ ℤ` and
`f_i ± f_j ∈ ℤ`, `i ≠ j`. Then the order of the numbers `‖f_i‖` and the signs of `{f_i} - 1/2` are
the same at any two points of `S`. -/
theorem cells_const {X ι : Type*} [TopologicalSpace X] {f : ι → X → ℝ}
    (hf : ∀ i, Continuous (f i)) {S : Set X} (hS : IsPreconnected S)
    (h2 : ∀ x ∈ S, ∀ i, ∀ z : ℤ, 2 * f i x ≠ z)
    (hpm : ∀ x ∈ S, ∀ i j, i ≠ j → ∀ z : ℤ, f i x - f j x ≠ z ∧ f i x + f j x ≠ z)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (i j : ι) :
    (|f i x - round (f i x)| < |f j x - round (f j x)| ↔
        |f i y - round (f i y)| < |f j y - round (f j y)|) ∧
      (Int.fract (f i x) < 1 / 2 ↔ Int.fract (f i y) < 1 / 2) := by
  constructor
  · rcases eq_or_ne i j with rfl | hij
    · simp
    · refine lt_iff_lt_of_isPreconnected (F := fun z ↦ |f i z - round (f i z)|)
        (G := fun z ↦ |f j z - round (f j z)|) hS
        (continuous_abs_sub_round.comp (hf i)).continuousOn
        (continuous_abs_sub_round.comp (hf j)).continuousOn (fun z hz e ↦ ?_) hx hy
      rcases exists_int_of_abs_sub_round_eq e with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact (hpm z hz i j hij w).1 hw
      · exact (hpm z hz i j hij w).2 hw
  · refine lt_iff_lt_of_isPreconnected (F := fun z ↦ Int.fract (f i z)) (G := fun _ ↦ 1 / 2) hS
      (fun z hz ↦ ?_) continuousOn_const (fun z hz e ↦ ?_) hx hy
    · have hnz : f i z ≠ ⌊f i z⌋ := fun e ↦ h2 z hz i (2 * ⌊f i z⌋) (by push_cast; linarith)
      exact ((continuousAt_fract hnz).comp (hf i).continuousAt).continuousWithinAt
    · obtain ⟨w, hw⟩ := exists_int_of_fract_eq_half e
      exact h2 z hz i w hw

/-- The linear form `w ↦ ∑_l a_l w_l` on `ℝ^d` with integer coefficients `a` (Paper II
`lem:cells`). -/
def intForm {d : ℕ} (a : Fin d → ℤ) (w : Fin d → ℝ) : ℝ :=
  ∑ l, (a l : ℝ) * w l

/-- An integer linear form is continuous (Paper II `lem:cells`). -/
theorem continuous_intForm {d : ℕ} (a : Fin d → ℤ) : Continuous (intForm a) :=
  continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_apply l)

/-- **Lemma `lem:cells`** (Paper II). Let `f_1, …, f_k` be linear forms on `ℝ^d` with integer
coefficients. On each preconnected subset of `ℝ^d` that meets none of the hyperplanes
`2 f_i ∈ ℤ` and `f_i ± f_j ∈ ℤ`, `i ≠ j`, the order of the numbers `‖f_i‖` and the signs of
`{f_i} - 1/2` are constant. -/
theorem cells_const_linear {d k : ℕ} (a : Fin k → Fin d → ℤ) {S : Set (Fin d → ℝ)}
    (hS : IsPreconnected S) (h2 : ∀ w ∈ S, ∀ i, ∀ z : ℤ, 2 * intForm (a i) w ≠ z)
    (hpm : ∀ w ∈ S, ∀ i j, i ≠ j → ∀ z : ℤ,
      intForm (a i) w - intForm (a j) w ≠ z ∧ intForm (a i) w + intForm (a j) w ≠ z)
    {x y : Fin d → ℝ} (hx : x ∈ S) (hy : y ∈ S) (i j : Fin k) :
    (|intForm (a i) x - round (intForm (a i) x)| < |intForm (a j) x - round (intForm (a j) x)| ↔
        |intForm (a i) y - round (intForm (a i) y)| <
          |intForm (a j) y - round (intForm (a j) y)|) ∧
      (Int.fract (intForm (a i) x) < 1 / 2 ↔ Int.fract (intForm (a i) y) < 1 / 2) :=
  cells_const (f := fun i ↦ intForm (a i)) (fun i ↦ continuous_intForm (a i)) hS h2 hpm hx hy i j

end Cells

end Pairing
