import Repair.RandomFamily.Spectral

/-!
# The Chebyshev form of the random-family lower bound (COD-306)

Source: `results/q-second-moment-extend.md` §8, C2 and C3 (organize-archive af8925f), with the
corrected `x′ - x = (1.5 log m - log 2)/log(2m)` of `results/q-second-moment-factcheck-extend.md`,
row C2 (af8925f), as mined in `results/mine-q-second-moment.md`, item 1 (4ac01ee). The draft
statements are `mthm:random`, `prop:nonvac`, `lem:second` and `eq:familyball` of Paper II
(`wt-pairings-paper/paper/main.tex`, 9e9f998).

Families `M : ι → PerfectMatching (Vertex m)` carry the counting measure, `n = |ι|`,
`N = (2m - 1)!!`, `p = pHam m` and `x = pairX P Q`. The quantity
`η = N^(-2) ∑_(P,Q) (x^n - 1 - n(x - 1))` that `card_emptyFamilies_le` bounds `P(Z = ∅)` by is
`Var|Z|/(E|Z|)²`. Chebyshev on that one quantity gives both the nonvacuity and the repair bound,
so the Markov term `m^(-3/2)` of `nonvacuity_corollaryAPrime` disappears.

* `RandomFamily.kChebyshev` : `K′_m = ⌊(√(πm) - 1 - log(2√m))/log(2m)⌋ - 3`.
* `RandomFamily.two_mul_exp_neg_mul_pow_le_one` : for `K ≤ K′_m`,
  `2 e^(-μ)(K + 1)(2m)^(K+3) ≤ 1`.
* `RandomFamily.kAPrime_add_one_le_kChebyshev` : `K_m + 1 ≤ K′_m` for `m ≥ 16`.
* `RandomFamily.meanZeroStates`, `RandomFamily.meanZeroStates_eq` : `E|Z| = N(1 - p)^n`.
* `RandomFamily.sum_sq_sub_meanZeroStates` :
  `∑_M (|Z(M)| - E|Z|)² = #families · (E|Z|)² · η` with `η = relVar m n`.
* `RandomFamily.relVar_le_of_levelTwo` : the bound on `η` of
  `card_emptyFamilies_le_hundred_of_levelTwo`, from `relVar_le_hundred`. The definition
  `relVar` and the bounds `relVar_le_of_cGen` and `relVar_le_hundred` sit with
  `card_emptyFamilies_le_of_cGen` and `card_emptyFamilies_le_hundred`, which are proved from
  them.
* `RandomFamily.card_le_abs_sub_mul_sq_le` : Chebyshev by counting.
* `RandomFamily.chebyshev_of_relVar`, `RandomFamily.chebyshev_of_cGen`,
  `RandomFamily.chebyshev_of_levelTwo` (C2) : at least a fraction `1 - η` of the families have
  `Z(M) ≠ ∅`, `0 < |Z(M)| < 2E|Z|` and `¬RepairBoundFor (zeroStates M) G K` at every six-vertex
  gadget `G` and every `K ≤ K′_m`, one event for all `K`. At the Diaconis–Lander value this is
  `1 - (44/25)/m²`.
* `RandomFamily.concentration_of_relVar`, `RandomFamily.concentration_of_cGen`,
  `RandomFamily.concentration_of_levelTwo` (C3) : at least a fraction `1 - 4η` of the families
  have `E|Z|/2 < |Z(M)| < (3/2)E|Z|`.
-/

open Finset

namespace Pairing

namespace RoundRobin.Canonical.RandomFamily

open PerfectMatching Real

section Radius

/-- `K′_m = ⌊(√(πm) - 1 - log(2√m)) / log(2m)⌋ - 3`, the radius of the Chebyshev form of the
random-family lower bound (`q-second-moment-extend.md` §8, C2, af8925f). -/
noncomputable def kChebyshev (m : ℕ) : ℤ :=
  ⌊(√(π * m) - 1 - log (2 * √m)) / log (2 * m)⌋ - 3

/-- If `K ≤ K′_m` and `m ≥ 3`, then `(K + 3) log(2m) ≤ √(πm) - 1 - log(2√m)`
(`q-second-moment-extend.md` §8, C2, af8925f). -/
theorem add_three_mul_log_le_of_le_kChebyshev {m : ℕ} (hm : 3 ≤ m) {K : ℕ}
    (hK : (K : ℤ) ≤ kChebyshev m) :
    (K + 3) * log (2 * m) ≤ √(π * m) - 1 - log (2 * √m) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 < log (2 * (m : ℝ)) := log_pos (by linarith)
  have h : (K : ℤ) + 3 ≤ ⌊(√(π * m) - 1 - log (2 * √m)) / log (2 * m)⌋ := by
    unfold kChebyshev at hK
    omega
  rw [Int.le_floor] at h
  push_cast at h
  rwa [le_div_iff₀ hlog] at h

/-- The arithmetic of C2 (`q-second-moment-extend.md` §8, C2, closed form, af8925f). For `m ≥ 3`,
`μ ≥ √(πm) - 1` and `(K + 3) log(2m) ≤ √(πm) - 1 - log(2√m)`,
`2 e^(-μ)(K + 1)(2m)^(K+3) ≤ 2(K + 1)/(2√m) ≤ 1`, since `K + 1 ≤ √m` by `log(2m) > √π`. -/
theorem two_mul_exp_neg_mul_pow_le_one {m : ℕ} (hm : 3 ≤ m) {μ : ℝ} (hμ : √(π * m) - 1 ≤ μ)
    {K : ℕ} (hK : (K + 3) * log (2 * m) ≤ √(π * m) - 1 - log (2 * √m)) :
    2 * (exp (-μ) * (K + 1) * (2 * m) ^ (K + 3)) ≤ 1 := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hlog : 0 < log (2 * (m : ℝ)) := log_pos (by linarith)
  have hsq : 0 < √(m : ℝ) := sqrt_pos.mpr hm0
  have hsq1 : 1 ≤ √(m : ℝ) := by
    rw [le_sqrt zero_le_one (Nat.cast_nonneg _), one_pow]
    linarith
  have hl2 : 0 ≤ log (2 * √(m : ℝ)) := log_nonneg (by linarith)
  have hK1 : (K + 1 : ℝ) ≤ √m := by
    have h1 : √(π * m) < √m * log (2 * m) := by
      rw [sqrt_mul pi_pos.le, mul_comm]
      exact mul_lt_mul_of_pos_left (sqrt_pi_lt_log_two_mul hm) hsq
    have h2 : ((K : ℝ) + 3) * log (2 * m) < √m * log (2 * m) := by linarith
    have h3 := lt_of_mul_lt_mul_right h2 hlog.le
    linarith
  have hpow : (2 * m : ℝ) ^ (K + 3) = exp ((K + 3) * log (2 * m)) := by
    rw [show ((K : ℝ) + 3) = ((K + 3 : ℕ) : ℝ) by push_cast; ring, exp_nat_mul,
      exp_log (by positivity)]
  have hinv : exp (-log (2 * √(m : ℝ))) = 1 / (2 * √m) := by
    rw [exp_neg, exp_log (by positivity), one_div]
  rw [hpow]
  calc 2 * (exp (-μ) * (K + 1) * exp ((K + 3) * log (2 * m)))
      = 2 * (K + 1) * exp (-μ + (K + 3) * log (2 * m)) := by rw [exp_add]; ring
    _ ≤ 2 * √m * exp (-log (2 * √m)) :=
        mul_le_mul (by linarith) (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
    _ = 1 := by rw [hinv, mul_one_div_cancel (by positivity)]

/-- `K_m + 1 ≤ K′_m` for `m ≥ 16`, where `K_m = kAPrime m` is the radius of the corollary of
Theorem A′. The two floors differ by `(1.5 log m - log 2)/log(2m) ≥ 1`
(`q-second-moment-factcheck-extend.md`, row C2, af8925f). -/
theorem kAPrime_add_one_le_kChebyshev {m : ℕ} (hm : 16 ≤ m) : kAPrime m + 1 ≤ kChebyshev m := by
  have hm' : (16 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hlog : 0 < log (2 * (m : ℝ)) := log_pos (by linarith)
  have hl : log (2 * √(m : ℝ)) = log 2 + log m / 2 := by
    rw [log_mul (by norm_num) (sqrt_pos.mpr hm0).ne', log_sqrt hm0.le]
  have hl2 : log (2 * (m : ℝ)) = log 2 + log m := log_mul (by norm_num) hm0.ne'
  have h16 : 4 * log 2 ≤ log (m : ℝ) := by
    have e : log (16 : ℝ) = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
      push_cast
      ring
    rw [← e]
    exact log_le_log (by norm_num) hm'
  have hx : (√(π * m) - 1 - 2 * log m) / log (2 * m) + 1 ≤
      (√(π * m) - 1 - log (2 * √m)) / log (2 * m) := by
    rw [div_add_one hlog.ne', div_le_div_iff_of_pos_right hlog, hl, hl2]
    linarith
  have h := Int.floor_mono hx
  rw [Int.floor_add_one] at h
  unfold kAPrime kChebyshev
  omega

end Radius

/-- `E|Z| = N^(-n) ∑_M |Z(M)|`, the mean number of zero states of a uniform family
`M : ι → PerfectMatching (Vertex m)` (`q-second-moment-extend.md` §8, C2, af8925f). -/
noncomputable def meanZeroStates (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) [NeZero m] :
    ℝ :=
  (∑ M : ι → PerfectMatching (Vertex m), ((zeroStates M).card : ℝ)) /
    Fintype.card (ι → PerfectMatching (Vertex m))

variable {m : ℕ} [NeZero m]

/-- `p < 1` for `m ≥ 2`, from `ham_count_lt`. -/
theorem pHam_lt_one (hm : 2 ≤ m) : pHam m < 1 := by
  unfold pHam
  rw [div_lt_one (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))]
  exact_mod_cast ham_count_lt hm

/-- `E|Z| = N(1 - p)^n` with `n = |ι|` (`random-family-lb-extend.md` §1.2, Lemma 2, fc1a04f),
from `sum_card_zeroStates`. -/
theorem meanZeroStates_eq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    meanZeroStates ι m =
      (Nat.doubleFactorial (2 * m - 1) : ℝ) * (1 - pHam m) ^ Fintype.card ι := by
  have hN : (0 : ℝ) < Nat.doubleFactorial (2 * m - 1) :=
    Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have h1p : 1 - pHam m = ((Nat.doubleFactorial (2 * m - 1) : ℝ) -
      ((2 ^ (m - 1) * (m - 1).factorial : ℕ) : ℝ)) / Nat.doubleFactorial (2 * m - 1) := by
    rw [pHam, eq_div_iff hN.ne', sub_mul, div_mul_cancel₀ _ hN.ne']
    push_cast
    ring
  rw [meanZeroStates, ← Nat.cast_sum, sum_card_zeroStates, Fintype.card_fun,
    card_eq_doubleFactorial (card_vertex m), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub ham_count_le, h1p, div_pow, mul_div_assoc]

/-- `E|Z| > 0` for `m ≥ 2`. -/
theorem meanZeroStates_pos (hm : 2 ≤ m) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    0 < meanZeroStates ι m := by
  rw [meanZeroStates_eq]
  have := pHam_lt_one hm
  have hN : (0 : ℝ) < Nat.doubleFactorial (2 * m - 1) :=
    Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have h1 : 0 < 1 - pHam m := by linarith
  positivity

/-- **The variance identity** (`q-second-moment-extend.md` §8, C2, af8925f; `lem:second` of
`wt-pairings-paper/paper/main.tex`, 9e9f998). For `m ≥ 2`,
`∑_M (|Z(M)| - E|Z|)² = #families · (E|Z|)² · η`, so `η = Var|Z|/(E|Z|)²`. The inputs are
`sum_card_zeroStates`, `sum_card_zeroStates_sq`, `card_not_ham_two_add` and `sum_pairX`, as in
`card_emptyFamilies_le`. -/
theorem sum_sq_sub_meanZeroStates (hm : 2 ≤ m) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∑ M : ι → PerfectMatching (Vertex m),
        (((zeroStates M).card : ℝ) - meanZeroStates ι m) ^ 2 =
      (Fintype.card (ι → PerfectMatching (Vertex m)) : ℝ) * meanZeroStates ι m ^ 2 *
        relVar m (Fintype.card ι) := by
  set N : ℝ := ((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) with hN
  set D : ℝ := ((2 ^ (m - 1) * (m - 1).factorial : ℕ) : ℝ) with hD
  set n := Fintype.card ι
  have hlt : D < N := by
    rw [hD, hN]
    exact_mod_cast ham_count_lt hm
  have hD0 : 0 < D := by
    rw [hD]
    exact_mod_cast Nat.mul_pos (by positivity) (Nat.factorial_pos _)
  have hN0 : 0 < N := by linarith
  have hND : N - D ≠ 0 := by linarith
  have hcard : Fintype.card (PerfectMatching (Vertex m)) = Nat.doubleFactorial (2 * m - 1) :=
    card_eq_doubleFactorial (card_vertex m)
  have hfam : (Fintype.card (ι → PerfectMatching (Vertex m)) : ℝ) = N ^ n := by
    rw [Fintype.card_fun, hcard]
    push_cast
    rfl
  have hS1 : ∑ M : ι → PerfectMatching (Vertex m), ((zeroStates M).card : ℝ) =
      N * (N - D) ^ n := by
    rw [← Nat.cast_sum, sum_card_zeroStates, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub ham_count_le]
  have hbase : ∀ P Q : PerfectMatching (Vertex m),
      (#{X : PerfectMatching (Vertex m) | ¬Ham P X ∧ ¬Ham Q X} : ℝ) =
        N - 2 * D + jointCount P Q := by
    intro P Q
    have := card_not_ham_two_add P Q
    have h' : (#{X : PerfectMatching (Vertex m) | ¬Ham P X ∧ ¬Ham Q X} : ℝ) + 2 * D =
        N + jointCount P Q := by
      rw [hD, hN]
      exact_mod_cast this
    linarith
  set S2 : ℝ := ∑ M : ι → PerfectMatching (Vertex m), ((zeroStates M).card : ℝ) ^ 2
  have hS2 : S2 = ∑ P : PerfectMatching (Vertex m), ∑ Q, (N - 2 * D + jointCount P Q) ^ n := by
    simp only [S2]
    have := congrArg (Nat.cast (R := ℝ)) (sum_card_zeroStates_sq (m := m) ι)
    push_cast at this
    rw [this]
    refine sum_congr rfl fun P _ ↦ sum_congr rfl fun Q _ ↦ ?_
    rw [hbase]
  have hsplit : ∑ P : PerfectMatching (Vertex m), ∑ Q,
      (pairX P Q ^ n - 1 - n * (pairX P Q - 1)) =
        ∑ P : PerfectMatching (Vertex m), ∑ Q, pairX P Q ^ n - N ^ 2 := by
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, hcard, nsmul_eq_mul]
    rw [sum_pairX hm, ← hN]
    ring
  have hxn : ∑ P : PerfectMatching (Vertex m), ∑ Q, pairX P Q ^ n =
      S2 * N ^ n / (N - D) ^ (2 * n) := by
    have hterm : ∀ P Q : PerfectMatching (Vertex m), pairX P Q ^ n =
        (N - 2 * D + jointCount P Q) ^ n * N ^ n / (N - D) ^ (2 * n) := by
      intro P Q
      rw [pairX, ← hN, ← hD, div_pow, mul_pow, ← pow_mul]
    simp_rw [hterm]
    rw [hS2, sum_mul, sum_div]
    refine sum_congr rfl fun P _ ↦ ?_
    rw [sum_mul, sum_div]
  have hη : relVar m n = (S2 * N ^ n / (N - D) ^ (2 * n) - N ^ 2) / N ^ 2 := by
    rw [relVar, hsplit, hxn, ← hN]
  have hμ : meanZeroStates ι m = N * (N - D) ^ n / N ^ n := by
    rw [meanZeroStates, hS1, hfam]
  have hexp : ∑ M : ι → PerfectMatching (Vertex m),
      (((zeroStates M).card : ℝ) - meanZeroStates ι m) ^ 2 =
        S2 - 2 * meanZeroStates ι m *
            ∑ M : ι → PerfectMatching (Vertex m), ((zeroStates M).card : ℝ) +
          (Fintype.card (ι → PerfectMatching (Vertex m)) : ℝ) * meanZeroStates ι m ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      S2, mul_sum]
    refine congrArg₂ _ (congrArg₂ _ rfl (sum_congr rfl fun M _ ↦ by ring)) rfl
  rw [hexp, hS1, hη, hμ, hfam]
  field_simp
  ring


/-- **The bound on `η` at the Diaconis–Lander value** (`q-second-moment-extend.md` §3, §6 and
§8, af8925f; `thm:leveltwo`, `prop:cgen` and `prop:nonvac` of
`wt-pairings-paper/paper/main.tex`, 9e9f998). For `m ≥ 100`, if every eigenvalue of `H` on the
levels `≥ 2` has `|λ_ν| ≤ D/(2(m - 1)(m - 2))`, then `η ≤ (44/25)/m²` at `n = 2m - 1`. -/
theorem relVar_le_of_levelTwo (hm : 100 ≤ m)
    (hβ : LevelTwoBound (Vertex m) m (1 / (2 * ((m : ℝ) - 1) * ((m : ℝ) - 2)))) :
    relVar m (2 * m - 1) ≤ 44 / 25 / m ^ 2 := by
  have h := relVar_le_hundred hm fun B ↦ cGen_le_quarter_of_levelTwo (by omega) hβ B
  calc _ ≤ _ := h
    _ = _ := by norm_num

/-- **Chebyshev by counting** (`q-second-moment-extend.md` §8, C2, af8925f). For `m ≥ 2` and
`t ≥ 0`, the number of families `M` with `t ≤ ||Z(M)| - E|Z||`, times `t²`, is at most
`#families · (E|Z|)² · η`. -/
theorem card_le_abs_sub_mul_sq_le (hm : 2 ≤ m) (ι : Type*) [Fintype ι] [DecidableEq ι] {t : ℝ}
    (ht : 0 ≤ t) :
    (#{M : ι → PerfectMatching (Vertex m) |
        t ≤ |((zeroStates M).card : ℝ) - meanZeroStates ι m|} : ℝ) * t ^ 2 ≤
      (Fintype.card (ι → PerfectMatching (Vertex m)) : ℝ) * meanZeroStates ι m ^ 2 *
        relVar m (Fintype.card ι) := by
  rw [← sum_sq_sub_meanZeroStates hm ι, ← nsmul_eq_mul, ← sum_const]
  calc ∑ _M ∈ univ.filter fun M : ι → PerfectMatching (Vertex m) ↦
        t ≤ |((zeroStates M).card : ℝ) - meanZeroStates ι m|, t ^ 2
      ≤ ∑ M ∈ univ.filter fun M : ι → PerfectMatching (Vertex m) ↦
          t ≤ |((zeroStates M).card : ℝ) - meanZeroStates ι m|,
          (((zeroStates M).card : ℝ) - meanZeroStates ι m) ^ 2 :=
        sum_le_sum fun M hM ↦ by
          rw [← sq_abs (((zeroStates M).card : ℝ) - meanZeroStates ι m)]
          exact pow_le_pow_left₀ ht (mem_filter.mp hM).2 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- **Chebyshev at the mean** (`q-second-moment-extend.md` §8, C2, af8925f). For `m ≥ 2`, at
most a fraction `η` of the families fail `0 < |Z(M)| < 2E|Z|`. -/
theorem card_not_window_le (hm : 2 ≤ m) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (#{M : ι → PerfectMatching (Vertex m) |
        ¬(0 < (zeroStates M).card ∧ ((zeroStates M).card : ℝ) < 2 * meanZeroStates ι m)} : ℝ) ≤
      (Fintype.card (ι → PerfectMatching (Vertex m)) : ℝ) * relVar m (Fintype.card ι) := by
  have hμ := meanZeroStates_pos hm ι
  have hsub : (univ.filter fun M : ι → PerfectMatching (Vertex m) ↦
      ¬(0 < (zeroStates M).card ∧ ((zeroStates M).card : ℝ) < 2 * meanZeroStates ι m)) ⊆
        univ.filter fun M : ι → PerfectMatching (Vertex m) ↦
          meanZeroStates ι m ≤ |((zeroStates M).card : ℝ) - meanZeroStates ι m| := by
    intro M hM
    simp only [mem_filter, mem_univ, true_and, not_and_or, not_lt] at hM ⊢
    rcases hM with h | h
    · rw [Nat.le_zero.mp h, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hμ]
    · rw [abs_of_nonneg (by linarith)]
      linarith
  have h1 := card_le_abs_sub_mul_sq_le hm ι hμ.le
  have h2 : (#{M : ι → PerfectMatching (Vertex m) |
      ¬(0 < (zeroStates M).card ∧ ((zeroStates M).card : ℝ) < 2 * meanZeroStates ι m)} : ℝ) ≤
        #{M : ι → PerfectMatching (Vertex m) |
          meanZeroStates ι m ≤ |((zeroStates M).card : ℝ) - meanZeroStates ι m|} := by
    exact_mod_cast card_le_card hsub
  have hμ2 : 0 < meanZeroStates ι m ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_right h2 hμ2.le
  have h4 : (#{M : ι → PerfectMatching (Vertex m) |
      ¬(0 < (zeroStates M).card ∧ ((zeroStates M).card : ℝ) < 2 * meanZeroStates ι m)} : ℝ) *
        meanZeroStates ι m ^ 2 ≤
      (Fintype.card (ι → PerfectMatching (Vertex m)) : ℝ) * relVar m (Fintype.card ι) *
        meanZeroStates ι m ^ 2 := by
    linarith
  exact le_of_mul_le_mul_right h4 hμ2

/-- **The ball count on the Chebyshev event** (`q-second-moment-extend.md` §8, C2, af8925f;
`eq:familyball` of `wt-pairings-paper/paper/main.tex`, 9e9f998). Let `m ≥ 3`, `|ι| = 2m - 1` and
`(K + 3) log(2m) ≤ √(πm) - 1 - log(2√m)`. If `|Z(M)| < 2E|Z|`, then `N(M, G) ≥ K + 1` at every
six-vertex gadget `G`. By `doubleFactorial_le_card_zeroStates_mul`, `N(M, G) ≤ K` would give
`N ≤ |Z(M)| D3 S_K(m) < 2N(1 - p)^n D3 S_K(m) ≤ 2N e^(-μ)(K + 1)(2m)^(K+3) ≤ N`. -/
theorem not_repairBoundFor_of_card_lt (hm : 3 ≤ m) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 2 * m - 1) {K : ℕ}
    (hK : (K + 3) * log (2 * m) ≤ √(π * m) - 1 - log (2 * √m))
    {M : ι → PerfectMatching (Vertex m)}
    (hM : ((zeroStates M).card : ℝ) < 2 * meanZeroStates ι m) {G : Finset (Vertex m)}
    (hG : G.card = 6) : ¬RepairBoundFor (zeroStates M) G K := by
  intro hR
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (0 : ℝ) < Nat.doubleFactorial (2 * m - 1) :=
    Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have e2 : (((2 * m - 1) * (2 * m - 3) * (2 * m - 5) : ℕ) : ℝ) =
      (2 * m - 1) * (2 * m - 3) * (2 * m - 5) := by
    push_cast [Nat.cast_sub (show 1 ≤ 2 * m by omega), Nat.cast_sub (show 3 ≤ 2 * m by omega),
      Nat.cast_sub (show 5 ≤ 2 * m by omega)]
    ring
  have h : (Nat.doubleFactorial (2 * m - 1) : ℝ) ≤
      ((zeroStates M).card : ℝ) *
        ((((2 * m - 1) * (2 * m - 3) * (2 * m - 5) : ℕ) : ℝ) * (ballBound m K : ℝ)) := by
    exact_mod_cast doubleFactorial_le_card_zeroStates_mul M hG hR
  rw [e2] at h
  set X : ℝ := (2 * m - 1) * (2 * m - 3) * (2 * m - 5) * (ballBound m K : ℝ) with hX
  have hX0 : 0 < X :=
    pos_of_mul_pos_right (hN.trans_le h) (Nat.cast_nonneg _)
  have h1 : (0 : ℝ) ≤ 2 * m - 1 := by linarith
  have h3 : (0 : ℝ) ≤ 2 * m - 3 := by linarith
  have h5 : (0 : ℝ) ≤ 2 * m - 5 := by linarith
  have hD3n : (0 : ℝ) ≤ (2 * m - 1) * (2 * m - 3) * (2 * m - 5) :=
    mul_nonneg (mul_nonneg h1 h3) h5
  have hD3 : (2 * m - 1) * (2 * m - 3) * (2 * m - 5) ≤ ((2 * m) ^ 3 : ℝ) := by
    calc (2 * m - 1) * (2 * m - 3) * (2 * m - 5) ≤ (2 * m : ℝ) * (2 * m) * (2 * m) :=
          mul_le_mul (mul_le_mul (by linarith) (by linarith) h3 (by linarith)) (by linarith) h5
            (by positivity)
      _ = (2 * m) ^ 3 := by ring
  have hS : (ballBound m K : ℝ) ≤ (K + 1) * (2 * m) ^ K := by exact_mod_cast ballBound_le K
  have hμ : √(π * m) - 1 ≤ (2 * m - 1 : ℝ) * pHam m := by
    have h1 : √π ≤ 2 := (sqrt_le_left (by norm_num)).mpr (by have := pi_le_four; linarith)
    have h2 : 1 ≤ √(m : ℝ) := by
      rw [le_sqrt zero_le_one (Nat.cast_nonneg _), one_pow]
      linarith
    have h3 : √π / (2 * √m) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith [(sub_le_mul_pHam (m := m)).1]
  have hpow : (1 - pHam m) ^ Fintype.card ι ≤ exp (-((2 * m - 1 : ℝ) * pHam m)) := by
    rw [hι]
    exact (one_sub_pHam_pow_le_sqrt (m := m)).1
  have hp0 : 0 ≤ 1 - pHam m := sub_nonneg.mpr pHam_le_one
  have hkey : 2 * ((1 - pHam m) ^ Fintype.card ι * X) ≤ 1 := by
    refine le_trans ?_ (two_mul_exp_neg_mul_pow_le_one hm hμ hK)
    rw [hX]
    calc 2 * ((1 - pHam m) ^ Fintype.card ι *
          ((2 * m - 1) * (2 * m - 3) * (2 * m - 5) * (ballBound m K : ℝ)))
        ≤ 2 * (exp (-((2 * m - 1 : ℝ) * pHam m)) * ((2 * m) ^ 3 * ((K + 1) * (2 * m) ^ K))) := by
          gcongr
      _ = 2 * (exp (-((2 * m - 1 : ℝ) * pHam m)) * (K + 1) * (2 * m) ^ (K + 3)) := by ring
  rw [meanZeroStates_eq] at hM
  have hlt : ((zeroStates M).card : ℝ) * X <
      2 * ((Nat.doubleFactorial (2 * m - 1) : ℝ) * (1 - pHam m) ^ Fintype.card ι) * X :=
    mul_lt_mul_of_pos_right hM hX0
  have : (Nat.doubleFactorial (2 * m - 1) : ℝ) < Nat.doubleFactorial (2 * m - 1) := by
    calc (Nat.doubleFactorial (2 * m - 1) : ℝ) ≤ _ := h
      _ < _ := hlt
      _ = (Nat.doubleFactorial (2 * m - 1) : ℝ) * (2 * ((1 - pHam m) ^ Fintype.card ι * X)) := by
          ring
      _ ≤ (Nat.doubleFactorial (2 * m - 1) : ℝ) * 1 := mul_le_mul_of_nonneg_left hkey hN.le
      _ = _ := mul_one _
  exact lt_irrefl _ this

open Classical in
/-- **C2, the Chebyshev form, in terms of `η`** (`q-second-moment-extend.md` §8, C2, af8925f,
with the closed form corrected in `q-second-moment-factcheck-extend.md`, row C2, af8925f). For
`m ≥ 3` and `|ι| = 2m - 1`, at least a fraction `1 - η` of the families
`M : ι → PerfectMatching (Vertex m)` have `Z(M) ≠ ∅`, `0 < |Z(M)| < 2E|Z|` and
`¬RepairBoundFor (zeroStates M) G K`, that is `N(M, G) ≥ K + 1`, at every six-vertex gadget
`G` and every `K ≤ K′_m` at once. There is no Markov term. -/
theorem chebyshev_of_relVar (hm : 3 ≤ m) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 2 * m - 1) :
    (Fintype.card (ι → PerfectMatching (Vertex m)) : ℝ) * (1 - relVar m (2 * m - 1)) ≤
      (#{M : ι → PerfectMatching (Vertex m) | zeroStates M ≠ ∅ ∧ 0 < (zeroStates M).card ∧
        ((zeroStates M).card : ℝ) < 2 * meanZeroStates ι m ∧
        ∀ K : ℕ, (K : ℤ) ≤ kChebyshev m →
          ∀ G : Finset (Vertex m), G.card = 6 → ¬RepairBoundFor (zeroStates M) G K} : ℝ) := by
  have e : (univ.filter fun M : ι → PerfectMatching (Vertex m) ↦ zeroStates M ≠ ∅ ∧
      0 < (zeroStates M).card ∧ ((zeroStates M).card : ℝ) < 2 * meanZeroStates ι m ∧
      ∀ K : ℕ, (K : ℤ) ≤ kChebyshev m →
        ∀ G : Finset (Vertex m), G.card = 6 → ¬RepairBoundFor (zeroStates M) G K) =
        univ.filter fun M : ι → PerfectMatching (Vertex m) ↦
          0 < (zeroStates M).card ∧ ((zeroStates M).card : ℝ) < 2 * meanZeroStates ι m := by
    refine filter_congr fun M _ ↦ ⟨fun h ↦ ⟨h.2.1, h.2.2.1⟩, fun h ↦ ?_⟩
    exact ⟨nonempty_iff_ne_empty.mp (card_pos.mp h.1), h.1, h.2,
      fun K hK G hG ↦ not_repairBoundFor_of_card_lt hm ι hι
        (add_three_mul_log_le_of_le_kChebyshev hm hK) h.2 hG⟩
  have hsum : (#{M : ι → PerfectMatching (Vertex m) |
      0 < (zeroStates M).card ∧ ((zeroStates M).card : ℝ) < 2 * meanZeroStates ι m} : ℝ) +
      #{M : ι → PerfectMatching (Vertex m) |
        ¬(0 < (zeroStates M).card ∧ ((zeroStates M).card : ℝ) < 2 * meanZeroStates ι m)} =
        Fintype.card (ι → PerfectMatching (Vertex m)) := by
    exact_mod_cast card_filter_add_card_filter_not (s := univ)
      fun M : ι → PerfectMatching (Vertex m) ↦
        0 < (zeroStates M).card ∧ ((zeroStates M).card : ℝ) < 2 * meanZeroStates ι m
  have hbad := card_not_window_le (m := m) (by omega) ι
  rw [hι] at hbad
  rw [e]
  linarith

open Classical in
/-- **C2, the Chebyshev form** (`q-second-moment-extend.md` §8, C2, af8925f). For `m ≥ 100`,
`|ι| = 2m - 1` and `cGen B ≤ c/m²` for every `B`, at least a fraction
`1 - (7c + 1/100)/m²` of the families have `Z(M) ≠ ∅`, `0 < |Z(M)| < 2E|Z|` and
`¬RepairBoundFor (zeroStates M) G K` at every six-vertex gadget `G` and every `K ≤ K′_m`. This
is the twin of `nonvacuity_corollaryAPrime` (`repair/Repair/RandomFamily/Nonvacuity.lean`,
main 62377e4) without the term `m^(-3/2)` and with `K′_m` in place of `K_m`. -/
theorem chebyshev_of_cGen (hm : 100 ≤ m) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 2 * m - 1) {c : ℝ}
    (hc : ∀ B : PerfectMatching (Vertex m), cGen B ≤ c / m ^ 2) :
    (Fintype.card (ι → PerfectMatching (Vertex m)) : ℝ) * (1 - (7 * c + 1 / 100) / m ^ 2) ≤
      (#{M : ι → PerfectMatching (Vertex m) | zeroStates M ≠ ∅ ∧ 0 < (zeroStates M).card ∧
        ((zeroStates M).card : ℝ) < 2 * meanZeroStates ι m ∧
        ∀ K : ℕ, (K : ℤ) ≤ kChebyshev m →
          ∀ G : Finset (Vertex m), G.card = 6 → ¬RepairBoundFor (zeroStates M) G K} : ℝ) := by
  refine le_trans ?_ (chebyshev_of_relVar (by omega) ι hι)
  exact mul_le_mul_of_nonneg_left (by linarith [relVar_le_hundred hm hc]) (Nat.cast_nonneg _)

open Classical in
/-- **C2, the Chebyshev form of Theorem 4, at the Diaconis–Lander value**
(`q-second-moment-extend.md` §8, C2, af8925f; `results/mine-q-second-moment.md`, item 1,
4ac01ee; `mthm:random` of `wt-pairings-paper/paper/main.tex`, 9e9f998). For `m ≥ 100`,
`|ι| = 2m - 1`, if every eigenvalue of `H` on the levels `≥ 2` has
`|λ_ν| ≤ D/(2(m - 1)(m - 2))`, then at least a fraction `1 - (44/25)/m²` of the families
`M : ι → PerfectMatching (Vertex m)` have `Z(M) ≠ ∅`, `0 < |Z(M)| < 2E|Z|` and
`¬RepairBoundFor (zeroStates M) G K` at every six-vertex gadget `G` and every `K ≤ K′_m`. This
is the twin of `nonvacuity_corollaryAPrime_of_levelTwo`
(`repair/Repair/RandomFamily/Spectral.lean`, main 62377e4) without the term `m^(-3/2)`. -/
theorem chebyshev_of_levelTwo (hm : 100 ≤ m) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 2 * m - 1)
    (hβ : LevelTwoBound (Vertex m) m (1 / (2 * ((m : ℝ) - 1) * ((m : ℝ) - 2)))) :
    (Fintype.card (ι → PerfectMatching (Vertex m)) : ℝ) * (1 - 44 / 25 / m ^ 2) ≤
      (#{M : ι → PerfectMatching (Vertex m) | zeroStates M ≠ ∅ ∧ 0 < (zeroStates M).card ∧
        ((zeroStates M).card : ℝ) < 2 * meanZeroStates ι m ∧
        ∀ K : ℕ, (K : ℤ) ≤ kChebyshev m →
          ∀ G : Finset (Vertex m), G.card = 6 → ¬RepairBoundFor (zeroStates M) G K} : ℝ) := by
  refine le_trans ?_ (chebyshev_of_relVar (by omega) ι hι)
  exact mul_le_mul_of_nonneg_left (by linarith [relVar_le_of_levelTwo hm hβ]) (Nat.cast_nonneg _)

/-- **C3, concentration, in terms of `η`** (`q-second-moment-extend.md` §8, C3, af8925f). For
`m ≥ 2`, at least a fraction `1 - 4η` of the families `M : ι → PerfectMatching (Vertex m)` have
`E|Z|/2 < |Z(M)| < (3/2)E|Z|`, with `η = relVar m |ι|`. This is Chebyshev at half the mean. -/
theorem concentration_of_relVar (hm : 2 ≤ m) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Fintype.card (ι → PerfectMatching (Vertex m)) : ℝ) * (1 - 4 * relVar m (Fintype.card ι)) ≤
      (#{M : ι → PerfectMatching (Vertex m) | meanZeroStates ι m / 2 < (zeroStates M).card ∧
        ((zeroStates M).card : ℝ) < 3 / 2 * meanZeroStates ι m} : ℝ) := by
  have hμ := meanZeroStates_pos hm ι
  have hsub : (univ.filter fun M : ι → PerfectMatching (Vertex m) ↦
      ¬(meanZeroStates ι m / 2 < (zeroStates M).card ∧
        ((zeroStates M).card : ℝ) < 3 / 2 * meanZeroStates ι m)) ⊆
        univ.filter fun M : ι → PerfectMatching (Vertex m) ↦
          meanZeroStates ι m / 2 ≤ |((zeroStates M).card : ℝ) - meanZeroStates ι m| := by
    intro M hM
    simp only [mem_filter, mem_univ, true_and, not_and_or, not_lt] at hM ⊢
    rcases hM with h | h
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  have h1 := card_le_abs_sub_mul_sq_le hm ι (t := meanZeroStates ι m / 2) (by positivity)
  have h2 : (#{M : ι → PerfectMatching (Vertex m) |
      ¬(meanZeroStates ι m / 2 < (zeroStates M).card ∧
        ((zeroStates M).card : ℝ) < 3 / 2 * meanZeroStates ι m)} : ℝ) ≤
        #{M : ι → PerfectMatching (Vertex m) |
          meanZeroStates ι m / 2 ≤ |((zeroStates M).card : ℝ) - meanZeroStates ι m|} := by
    exact_mod_cast card_le_card hsub
  have hμ2 : 0 < meanZeroStates ι m ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (meanZeroStates ι m / 2))
  have h4 : (#{M : ι → PerfectMatching (Vertex m) |
      ¬(meanZeroStates ι m / 2 < (zeroStates M).card ∧
        ((zeroStates M).card : ℝ) < 3 / 2 * meanZeroStates ι m)} : ℝ) *
        meanZeroStates ι m ^ 2 ≤
      (4 * ((Fintype.card (ι → PerfectMatching (Vertex m)) : ℝ) * relVar m (Fintype.card ι))) *
        meanZeroStates ι m ^ 2 := by
    nlinarith
  have hbad := le_of_mul_le_mul_right h4 hμ2
  have hsum : (#{M : ι → PerfectMatching (Vertex m) | meanZeroStates ι m / 2 < (zeroStates M).card ∧
      ((zeroStates M).card : ℝ) < 3 / 2 * meanZeroStates ι m} : ℝ) +
      #{M : ι → PerfectMatching (Vertex m) |
        ¬(meanZeroStates ι m / 2 < (zeroStates M).card ∧
          ((zeroStates M).card : ℝ) < 3 / 2 * meanZeroStates ι m)} =
        Fintype.card (ι → PerfectMatching (Vertex m)) := by
    exact_mod_cast card_filter_add_card_filter_not (s := univ)
      fun M : ι → PerfectMatching (Vertex m) ↦ meanZeroStates ι m / 2 < (zeroStates M).card ∧
        ((zeroStates M).card : ℝ) < 3 / 2 * meanZeroStates ι m
  linarith

/-- **C3, concentration** (`q-second-moment-extend.md` §8, C3, af8925f). For `m ≥ 100`,
`|ι| = 2m - 1` and `cGen B ≤ c/m²` for every `B`, at least a fraction
`1 - 4(7c + 1/100)/m²` of the families have `E|Z|/2 < |Z(M)| < (3/2)E|Z|`. -/
theorem concentration_of_cGen (hm : 100 ≤ m) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 2 * m - 1) {c : ℝ}
    (hc : ∀ B : PerfectMatching (Vertex m), cGen B ≤ c / m ^ 2) :
    (Fintype.card (ι → PerfectMatching (Vertex m)) : ℝ) * (1 - 4 * ((7 * c + 1 / 100) / m ^ 2)) ≤
      (#{M : ι → PerfectMatching (Vertex m) | meanZeroStates ι m / 2 < (zeroStates M).card ∧
        ((zeroStates M).card : ℝ) < 3 / 2 * meanZeroStates ι m} : ℝ) := by
  refine le_trans ?_ (concentration_of_relVar (by omega) ι)
  rw [hι]
  exact mul_le_mul_of_nonneg_left (by linarith [relVar_le_hundred hm hc]) (Nat.cast_nonneg _)

/-- **C3, concentration, at the Diaconis–Lander value** (`q-second-moment-extend.md` §8, C3,
af8925f; `results/mine-q-second-moment.md`, item 1, 4ac01ee). For `m ≥ 100` and
`|ι| = 2m - 1`, if every eigenvalue of `H` on the levels `≥ 2` has
`|λ_ν| ≤ D/(2(m - 1)(m - 2))`, then at least a fraction `1 - 4 (44/25)/m²` of the families
`M : ι → PerfectMatching (Vertex m)` have `E|Z|/2 < |Z(M)| < (3/2)E|Z|`. -/
theorem concentration_of_levelTwo (hm : 100 ≤ m) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = 2 * m - 1)
    (hβ : LevelTwoBound (Vertex m) m (1 / (2 * ((m : ℝ) - 1) * ((m : ℝ) - 2)))) :
    (Fintype.card (ι → PerfectMatching (Vertex m)) : ℝ) * (1 - 4 * (44 / 25 / m ^ 2)) ≤
      (#{M : ι → PerfectMatching (Vertex m) | meanZeroStates ι m / 2 < (zeroStates M).card ∧
        ((zeroStates M).card : ℝ) < 3 / 2 * meanZeroStates ι m} : ℝ) := by
  refine le_trans ?_ (concentration_of_relVar (by omega) ι)
  rw [hι]
  exact mul_le_mul_of_nonneg_left (by linarith [relVar_le_of_levelTwo hm hβ]) (Nat.cast_nonneg _)

end RoundRobin.Canonical.RandomFamily

end Pairing
