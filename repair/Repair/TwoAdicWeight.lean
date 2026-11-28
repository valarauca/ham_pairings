import Clifford.QuadraticForm
import Repair.TriplyEven

/-!
# The 2-adic weight law of the fingerprint code (COD-313)

Let `|V| = 2m`, let `C_m` be the fingerprint code (`W V` read in `𝔽₂^𝓜`), `wt(u) = #{P | u(P) = 1}`
and `Q` the Hamiltonian-pair quadratic form (`hamQuad`, `existsUnique_quadraticForm`, ham-spin
c7b3809). This file proves the step of `results/parity-apps-contra.md` §§4.2–4.3 (organize-archive
d6e5620), checked in `results/parity-apps-factcheck-contra.md` §3 (d6e5620), in the form planned in
`results/mine-parity-apps.md` item (a) (organize-archive 1130fbd).

* The star restriction. For a union `A` of edges of `R`, `starW` is the pullback along
  `X ↦ X ∪ R'` (`glue`, `comp_glue_mem_W`, ham_pairings main 253909e), and `edgeStarW R v` is the
  case `A = V ∖ {v, R(v)}`. `edgeStarW_rowW` : `y(φ(P)) = 0` if `v R(v) ∈ P` and
  `y(φ(P)) = φ(P/e)` otherwise, with `P/e = contract R P A`. Clifford.Brauer's `cup` and
  `boundary` (ham-spin c7b3809) would serve, but that module is not built in the shared package,
  so the edge case is derived here from `glue` and `contract`.
* `glue_contract_compl_pair`, `rowW_glue_contract_compl_pair` : `(P/vw) ∪ vw = (P(v) w) P`, whose
  fingerprint is `(1 + Γ_vw) φ(P)`.
* `fpForm_edgeStarW` : `⟨y_e f, y_e g⟩ = ⟨f, (1 + Γ_e) g⟩`, so the star restriction is adjoint to
  the edge-star inclusion `L_e ≅ W_(m-1)`.
* `sum_one_add_Γ` : `Σ_(w ≠ v) (1 + Γ_vw) = (m - 1) · 1` on `W V`. Pair the vertices `w ≠ v, P(v)`
  along `P` and use `Γ_vw + Γ_(v P(w)) = Γ_(w P(w))` (`Γ_add_Γ_add_Γ`, ham-spin c7b3809).
* (i) `sum_fpForm_edgeStarW`, `sum_H_contract` : the contraction-sum identity
  `Σ_x H[P/vx, R/vx] = (m - 1) H[P, R]` over `𝔽₂`, the terms with `vx ∈ P ∪ R` being `0`.
* (ii) `starQuad`, `starQuad_eq_of_even`, `starQuad_eq_zero_of_odd` :
  `Q̂(u) = Σ_(x ≠ v) Q_(m-1)(y_vx(u))` equals `Q` for even `m` and `0` for odd `m`, for any forms
  `q_x` with polar form `fpForm` vanishing on fingerprints. `exists_quad_family` : such `q_x` exist
  for `m ≥ 5`.
* (iii) `card_eq_sum_card_edgeStarW` : `wt_m(u) = Σ_x wt_(m-1)(y_vx(u))`. `WeightLaw V` is
  `wt ≡ 8Q (mod 16)` on `W V`. `card_modEq_starQuad` : the law at `m - 1` gives `wt ≡ 8Q̂`.
  `weightLaw_of_even` lifts it to even `m`, and `sixteen_dvd_card_of_odd` turns it into `16 ∣ wt`
  at odd `m`.
* The `m = 5` base `WeightLawFive` is carried as a hypothesis, stated on `Fin 10` with
  `hamQuad 0 1 2`. `weightLawFive_iff` : it is exactly `WeightLaw (Fin 10)`, and
  `weightLaw_of_card_eq_ten` transports it to every `|V| = 10`. Given it,
  `weightLaw_of_card_eq_twelve` and `card_modEq_hamQuad_of_card_eq_twelve` : `wt ≡ 8Q (mod 16)` at
  `m = 6`, and `sixteen_dvd_card_apply_eq_one`, `sixteen_dvd_card_fpForm_eq_one` : `16 ∣ wt` for
  every `m ≥ 7`.
-/

namespace Pairing.PerfectMatching

open Equiv Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem add_self_W (f : W V) : f + f = 0 := by
  rw [← two_smul F₂ f, show (2 : F₂) = 0 by decide, zero_smul]

section Restriction

/-- The star restriction `W V → W A` along `X ↦ X ∪ R'` (`glue`, ham-spin c7b3809), for a nonempty
union `A` of edges of `R`. It lands in `W A` by `comp_glue_mem_W` (ham_pairings main 253909e). -/
noncomputable def starW (R : PerfectMatching V) (A : Finset V) (hA : ∀ v ∈ A, R.mate v ∈ A)
    (hA0 : A.Nonempty) : W V →ₗ[F₂] W A :=
  LinearMap.codRestrict (W A) ((LinearMap.funLeft F₂ F₂ (glue R A hA)).comp (W V).subtype)
    fun f ↦ comp_glue_mem_W R A hA hA0 f.2

/-- `starW` evaluates through `glue` (ham-spin c7b3809). -/
theorem coe_starW_apply (R : PerfectMatching V) (A : Finset V) (hA : ∀ v ∈ A, R.mate v ∈ A)
    (hA0 : A.Nonempty) (f : W V) (X : PerfectMatching A) :
    (starW R A hA hA0 f : PerfectMatching A → F₂) X =
      (f : PerfectMatching V → F₂) (glue R A hA X) :=
  rfl

/-- The restriction of a fingerprint is `0` when `P ∪ R'` has a closed cycle
(`H_glue_of_hasClosedCycle`, ham-spin c7b3809). -/
theorem starW_rowW_of_hasClosedCycle (R : PerfectMatching V) (A : Finset V)
    (hA : ∀ v ∈ A, R.mate v ∈ A) (hA0 : A.Nonempty) {P : PerfectMatching V}
    (hC : HasClosedCycle R P A) : starW R A hA hA0 (rowW P) = 0 := by
  apply Subtype.ext
  funext X
  rw [coe_starW_apply, coe_rowW, H_comm]
  exact H_glue_of_hasClosedCycle R P A hA hC hA0 X

/-- Otherwise the restriction of `φ(P)` is the fingerprint of `κ_P = contract R P A hA`
(`H_glue`, ham-spin c7b3809). -/
theorem starW_rowW_of_not_hasClosedCycle (R : PerfectMatching V) (A : Finset V)
    (hA : ∀ v ∈ A, R.mate v ∈ A) (hA0 : A.Nonempty) {P : PerfectMatching V}
    (hC : ¬HasClosedCycle R P A) : starW R A hA hA0 (rowW P) = rowW (contract R P A hA) := by
  apply Subtype.ext
  funext X
  rw [coe_starW_apply, coe_rowW, H_comm, coe_rowW, H_glue R P A hA hC X, H_comm]

/-- `V ∖ {v, w}` is nonempty once `|V| ≥ 3`, as `comp_glue_mem_W` (ham_pairings main 253909e)
requires. -/
theorem compl_pair_nonempty (hV : 2 < Fintype.card V) (v w : V) :
    (({v, w} : Finset V)ᶜ).Nonempty := by
  refine card_pos.mp ?_
  rw [card_compl]
  have := card_le_two (a := v) (b := w)
  omega

/-- The star restriction `y_e : W V → W (V ∖ {v, R(v)})` at the edge `e = v R(v)` of `R`
(`results/parity-apps-contra.md` §4.1, organize-archive d6e5620). It does not depend on `R` off
`e`. -/
noncomputable def edgeStarW (R : PerfectMatching V) (v : V) (hV : 2 < Fintype.card V) :
    W V →ₗ[F₂] W (({v, R.mate v} : Finset V)ᶜ : Finset V) :=
  starW R _ (mate_mem_compl_pair rfl) (compl_pair_nonempty hV v (R.mate v))

/-- `edgeStarW R v` evaluates through `glue` (ham-spin c7b3809). -/
theorem coe_edgeStarW_apply (R : PerfectMatching V) (v : V) (hV : 2 < Fintype.card V) (f : W V)
    (X : PerfectMatching (({v, R.mate v} : Finset V)ᶜ : Finset V)) :
    (edgeStarW R v hV f : PerfectMatching _ → F₂) X =
      (f : PerfectMatching V → F₂) (glue R _ (mate_mem_compl_pair rfl) X) :=
  rfl

/-- For an edge `vw` of `R`, `P ∪ R'` has a closed cycle off `V ∖ {v, w}` exactly when `vw ∈ P`
(`HasClosedCycle`, ham-spin c7b3809). -/
theorem hasClosedCycle_compl_pair_iff {R : PerfectMatching V} {v w : V} (hR : R.mate v = w)
    (P : PerfectMatching V) : HasClosedCycle R P ({v, w} : Finset V)ᶜ ↔ P.mate v = w := by
  have hRw : R.mate w = v := by rw [← hR, mate_mate]
  constructor
  · rintro ⟨C, ⟨x, hx⟩, hdisj, -, hP⟩
    have hnot : ∀ y ∈ C, y = v ∨ y = w := fun y hy ↦ by
      have := disjoint_left.mp hdisj hy
      simpa only [mem_compl, mem_insert, mem_singleton, not_not] using this
    rcases hnot x hx with rfl | rfl
    · rcases hnot _ (hP x hx) with h | h
      · exact absurd h (P.mate_ne x)
      · exact h
    · rcases hnot _ (hP x hx) with h | h
      · rw [← h, mate_mate]
      · exact absurd h (P.mate_ne x)
  · intro h
    have hPw : P.mate w = v := by rw [← h, mate_mate]
    refine ⟨{v, w}, ⟨v, mem_insert_self v _⟩, disjoint_compl_right, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rw [hR]
        simp
      · rw [mem_singleton.mp hx, hRw]
        simp
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rw [h]
        simp
      · rw [mem_singleton.mp hx, hPw]
        simp

/-- For an edge `vw` of `R` not in `P`, gluing `vw` back to the contraction `P/vw`
(`contract`, `glue`, ham-spin c7b3809) gives `(P(v) w) P`: the path `p v w q` of `P ∪ R'` becomes
the edges `vw` and `pq`. -/
theorem glue_contract_compl_pair {R P : PerfectMatching V} {v w : V} (hR : R.mate v = w)
    (hP : P.mate v ≠ w) :
    glue R _ (mate_mem_compl_pair hR) (contract R P _ (mate_mem_compl_pair hR)) =
      swap (P.mate v) w • P := by
  have hA := mate_mem_compl_pair hR
  have hvw : v ≠ w := fun h ↦ R.mate_ne v (hR.trans h.symm)
  have hRw : R.mate w = v := by rw [← hR, mate_mate]
  have hpv : P.mate v ≠ v := P.mate_ne v
  have hqv : P.mate w ≠ v := fun h ↦ hP (by rw [← h, mate_mate])
  have hpq : P.mate w ≠ P.mate v := fun h ↦ hvw (P.mate.injective h).symm
  have hmem : ∀ x : V, x ∈ ({v, w} : Finset V)ᶜ ↔ x ≠ v ∧ x ≠ w := by
    intro x
    simp only [mem_compl, mem_insert, mem_singleton, not_or]
  have hstep : ∀ (a : (({v, w} : Finset V)ᶜ : Finset V)) (c d : V), P.mate a = c →
      c ∉ ({v, w} : Finset V)ᶜ → R.mate c = d → P.mate d ∈ ({v, w} : Finset V)ᶜ →
      ((contract R P _ hA).mate a : V) = P.mate d := by
    intro a c d hc hcA hd hm
    have h1 : exitIdx R P _ hA a = 1 := by
      unfold exitIdx
      rw [Nat.find_eq_iff]
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rwa [oddPt, evenPt_succ, oddPt, evenPt_zero, hc, hd]
      · obtain rfl : k = 0 := by omega
        rwa [oddPt, evenPt_zero, hc]
    rw [contract_mate, coe_contractFun, h1, oddPt, evenPt_succ, oddPt, evenPt_zero, hc, hd]
  ext x
  rw [smul_mate, swap_inv]
  by_cases hxv : x = v
  · subst hxv
    rw [glue_mate_of_notMem R _ hA _ (by simp), hR, swap_apply_of_ne_of_ne hpv.symm hvw,
      swap_apply_left]
  by_cases hxw : x = w
  · subst hxw
    rw [glue_mate_of_notMem R _ hA _ (by simp), hRw, swap_apply_right, mate_mate,
      swap_apply_of_ne_of_ne hpv.symm hvw]
  have hx : x ∈ ({v, w} : Finset V)ᶜ := (hmem x).mpr ⟨hxv, hxw⟩
  rw [glue_mate_of_mem R _ hA _ hx]
  by_cases hPx : P.mate x ∈ ({v, w} : Finset V)ᶜ
  · rw [contract_mate_of_mem R P _ hA ⟨x, hx⟩ hPx]
    have hxp : x ≠ P.mate v := fun h ↦ ((hmem _).mp hPx).1 (by rw [h, mate_mate])
    have h1 : P.mate x ≠ P.mate v := fun h ↦ hxv (P.mate.injective h)
    rw [swap_apply_of_ne_of_ne hxp hxw, swap_apply_of_ne_of_ne h1 ((hmem _).mp hPx).2]
  · have hPx' : P.mate x = v ∨ P.mate x = w := by
      by_contra hcon
      push Not at hcon
      exact hPx ((hmem _).mpr hcon)
    rcases hPx' with h | h
    · have hx' : x = P.mate v := by rw [← h, mate_mate]
      rw [hstep ⟨x, hx⟩ v w h (by simp) hR ((hmem _).mpr ⟨hqv, P.mate_ne w⟩), hx',
        swap_apply_left, swap_apply_of_ne_of_ne hpq (P.mate_ne w)]
    · have hx' : x = P.mate w := by rw [← h, mate_mate]
      rw [hstep ⟨x, hx⟩ w v h (by simp) hRw ((hmem _).mpr ⟨hpv, hP⟩), hx',
        swap_apply_of_ne_of_ne hpq (P.mate_ne w), mate_mate, swap_apply_right]

/-- `φ((P/vw) ∪ vw) = (1 + Γ_vw) φ(P)` for an edge `vw` of `R` not in `P`. By
`glue_contract_compl_pair` the left side is `Γ_(P(v) w) φ(P)`, and
`Γ_(P(v) w) = Γ_(v P(v)) + Γ_vw` (`Γ_add_Γ_add_Γ`, ham-spin c7b3809) with
`Γ_(v P(v)) φ(P) = φ(P)`. -/
theorem rowW_glue_contract_compl_pair {R P : PerfectMatching V} {v w : V} (hR : R.mate v = w)
    (hP : P.mate v ≠ w) :
    rowW (glue R _ (mate_mem_compl_pair hR) (contract R P _ (mate_mem_compl_pair hR))) =
      (1 + Γ v w) (rowW P) := by
  have hvw : v ≠ w := fun h ↦ R.mate_ne v (hR.trans h.symm)
  have hR4 := Γ_add_Γ_add_Γ (P.mate_ne v).symm hP hvw
  have hΓ : Γ (P.mate v) w = Γ v (P.mate v) + Γ v w := by
    calc Γ (P.mate v) w = Γ (P.mate v) w + (Γ v (P.mate v) + Γ (P.mate v) w + Γ v w) := by
          rw [hR4, add_zero]
      _ = Γ v (P.mate v) + Γ v w + (Γ (P.mate v) w + Γ (P.mate v) w) := by abel
      _ = Γ v (P.mate v) + Γ v w := by rw [end_add_self, add_zero]
  have hfix : Γ v (P.mate v) (rowW P) = rowW P := by
    rw [Γ, ρW_rowW, swap_mate_smul]
  rw [glue_contract_compl_pair hR hP, ← ρW_rowW]
  change Γ (P.mate v) w (rowW P) = _
  rw [hΓ, LinearMap.add_apply, hfix, LinearMap.add_apply, Module.End.one_apply]

/-- `(1 + Γ_vw) φ(P) = 0` when `vw ∈ P` (`swap_mate_smul`, ham-spin c7b3809). -/
theorem one_add_Γ_rowW_of_mate_eq {P : PerfectMatching V} {v w : V} (hP : P.mate v = w) :
    (1 + Γ v w) (rowW P) = 0 := by
  rw [LinearMap.add_apply, Module.End.one_apply, ← hP, Γ, ρW_rowW, swap_mate_smul, add_self_W]

/-- The restriction at an edge `vw` of `R` is adjoint to `1 + Γ_vw`:
`⟨y_e f, y_e g⟩ = ⟨f, (1 + Γ_e) g⟩` (`fpForm`, `Γ`, ham-spin c7b3809). On fingerprints both sides
are `0` when `vw ∈ P ∪ Q`, and otherwise `H[P/e, Q/e] = H[(Q/e) ∪ e, P]` (`H_glue`). -/
theorem fpForm_starW_compl_pair {R : PerfectMatching V} {v w : V} (hR : R.mate v = w)
    (hA0 : (({v, w} : Finset V)ᶜ).Nonempty) (f g : W V) :
    fpForm (starW R _ (mate_mem_compl_pair hR) hA0 f) (starW R _ (mate_mem_compl_pair hR) hA0 g) =
      fpForm f ((1 + Γ v w) g) := by
  set A : Finset V := ({v, w} : Finset V)ᶜ
  have hA := mate_mem_compl_pair hR
  set y := starW R A hA hA0
  have key : (fpForm (V := A)).compl₁₂ y y = (fpForm (V := V)).compl₂ (1 + Γ v w) := by
    refine LinearMap.ext_on_range span_rowW fun P ↦ LinearMap.ext_on_range span_rowW fun Q ↦ ?_
    simp only [LinearMap.compl₁₂_apply, LinearMap.compl₂_apply]
    by_cases hP : P.mate v = w
    · have h0 : y (rowW P) = 0 :=
        starW_rowW_of_hasClosedCycle R A hA hA0 ((hasClosedCycle_compl_pair_iff hR P).mpr hP)
      rw [h0, map_zero, LinearMap.zero_apply, ← fpForm_one_add_Γ_left,
        one_add_Γ_rowW_of_mate_eq hP, map_zero, LinearMap.zero_apply]
    by_cases hQ : Q.mate v = w
    · have h0 : y (rowW Q) = 0 :=
        starW_rowW_of_hasClosedCycle R A hA hA0 ((hasClosedCycle_compl_pair_iff hR Q).mpr hQ)
      rw [h0, map_zero, one_add_Γ_rowW_of_mate_eq hQ, map_zero]
    have hCP := mt (hasClosedCycle_compl_pair_iff hR P).mp hP
    have hCQ := mt (hasClosedCycle_compl_pair_iff hR Q).mp hQ
    rw [starW_rowW_of_not_hasClosedCycle R A hA hA0 hCP,
      starW_rowW_of_not_hasClosedCycle R A hA hA0 hCQ, ← rowW_glue_contract_compl_pair hR hQ,
      fpForm_rowW, fpForm_rowW, H_comm P, H_glue R P A hA hCP, H_comm]
  exact LinearMap.congr_fun₂ key f g

/-- `fpForm_starW_compl_pair` for `edgeStarW R v`: `⟨y_e f, y_e g⟩ = ⟨f, (1 + Γ_(v R(v))) g⟩`
(`fpForm`, `Γ`, ham-spin c7b3809). -/
theorem fpForm_edgeStarW (R : PerfectMatching V) (v : V) (hV : 2 < Fintype.card V) (f g : W V) :
    fpForm (edgeStarW R v hV f) (edgeStarW R v hV g) = fpForm f ((1 + Γ v (R.mate v)) g) :=
  fpForm_starW_compl_pair rfl _ f g

/-- `y_e(φ(P)) = 0` if `e = v R(v) ∈ P`, and `y_e(φ(P)) = φ(P/e)` otherwise, as in
`results/parity-apps-contra.md` §4.3 (organize-archive d6e5620). -/
theorem edgeStarW_rowW (R : PerfectMatching V) (v : V) (hV : 2 < Fintype.card V)
    (P : PerfectMatching V) :
    edgeStarW R v hV (rowW P) =
      if P.mate v = R.mate v then 0 else rowW (contract R P _ (mate_mem_compl_pair rfl)) := by
  split_ifs with h
  · exact starW_rowW_of_hasClosedCycle R _ _ _ ((hasClosedCycle_compl_pair_iff rfl P).mpr h)
  · exact starW_rowW_of_not_hasClosedCycle R _ _ _ (mt (hasClosedCycle_compl_pair_iff rfl P).mp h)

end Restriction

section ContractionSum

omit [Fintype V] [DecidableEq V] in
/-- A sum over a union `T` of `2n` vertices closed under `P`, whose terms pair along `P` to `c`. -/
private theorem sum_eq_nsmul_of_pair {M : Type*} [AddCommMonoid M] (P : PerfectMatching V)
    (g : V → M) (c : M) (n : ℕ) (T : Finset V) (hT : #T = 2 * n)
    (hcl : ∀ w ∈ T, P.mate w ∈ T) (hg : ∀ w ∈ T, g w + g (P.mate w) = c) :
    ∑ w ∈ T, g w = n • c := by
  classical
  induction n generalizing T with
  | zero =>
    obtain rfl : T = ∅ := card_eq_zero.mp (by omega)
    rw [sum_empty, zero_smul]
  | succ n ih =>
    obtain ⟨w, hw⟩ : T.Nonempty := card_pos.mp (by omega)
    have hpw : P.mate w ∈ T.erase w := mem_erase.mpr ⟨P.mate_ne w, hcl w hw⟩
    have hT' : #((T.erase w).erase (P.mate w)) = 2 * n := by
      rw [card_erase_of_mem hpw, card_erase_of_mem hw]
      omega
    have hcl' : ∀ x ∈ (T.erase w).erase (P.mate w), P.mate x ∈ (T.erase w).erase (P.mate w) := by
      intro x hx
      simp only [mem_erase] at hx ⊢
      exact ⟨fun h ↦ hx.2.1 (P.mate.injective h), fun h ↦ hx.1 (by rw [← h, mate_mate]),
        hcl x hx.2.2⟩
    have hg' : ∀ x ∈ (T.erase w).erase (P.mate w), g x + g (P.mate x) = c :=
      fun x hx ↦ hg x (mem_of_mem_erase (mem_of_mem_erase hx))
    rw [← add_sum_erase T g hw, ← add_sum_erase _ g hpw, ih _ hT' hcl' hg', ← add_assoc, hg w hw,
      succ_nsmul, add_comm c]

/-- `Σ_(w ≠ v) (1 + Γ_vw) φ(P) = (m - 1) φ(P)` for `|V| = 2m`. The term `w = P(v)` is `0`, and the
other `w` pair along `P` with `(1 + Γ_vw) + (1 + Γ_(v P(w))) = Γ_(w P(w))` (`Γ_add_Γ_add_Γ`,
ham-spin c7b3809), which fixes `φ(P)`. -/
theorem sum_one_add_Γ_rowW {m : ℕ} (hV : Fintype.card V = 2 * m) (v : V)
    (P : PerfectMatching V) :
    ∑ w ∈ univ.erase v, (1 + Γ v w) (rowW P) = ((m - 1 : ℕ) : F₂) • rowW P := by
  have hp : P.mate v ∈ univ.erase v := mem_erase.mpr ⟨P.mate_ne v, mem_univ _⟩
  have hT : #((univ.erase v).erase (P.mate v)) = 2 * (m - 1) := by
    rw [card_erase_of_mem hp, card_erase_of_mem (mem_univ v), card_univ, hV]
    omega
  have hcl : ∀ w ∈ (univ.erase v).erase (P.mate v),
      P.mate w ∈ (univ.erase v).erase (P.mate v) := by
    intro w hw
    simp only [mem_erase, mem_univ, and_true] at hw ⊢
    exact ⟨fun h ↦ hw.2 (P.mate.injective h), fun h ↦ hw.1 (by rw [← h, mate_mate])⟩
  have hg : ∀ w ∈ (univ.erase v).erase (P.mate v),
      (1 + Γ v w) (rowW P) + (1 + Γ v (P.mate w)) (rowW P) = rowW P := by
    intro w hw
    simp only [mem_erase, mem_univ, and_true] at hw
    have hR4 := Γ_add_Γ_add_Γ (Ne.symm hw.2) (P.mate_ne w).symm
      (fun h ↦ hw.1 (by rw [h, mate_mate]))
    have hfix : Γ w (P.mate w) (rowW P) = rowW P := by rw [Γ, ρW_rowW, swap_mate_smul]
    have e : (1 + Γ v w) + (1 + Γ v (P.mate w)) = Γ w (P.mate w) := by
      calc (1 + Γ v w) + (1 + Γ v (P.mate w)) = (1 + 1) + (Γ v w + Γ v (P.mate w)) := by abel
        _ = Γ v w + Γ v (P.mate w) := by rw [end_add_self (1 : Module.End F₂ (W V)), zero_add]
        _ = Γ v w + Γ v (P.mate w) + (Γ w (P.mate w) + Γ w (P.mate w)) := by
          rw [end_add_self (Γ w (P.mate w)), add_zero]
        _ = Γ w (P.mate w) + (Γ v w + Γ w (P.mate w) + Γ v (P.mate w)) := by abel
        _ = Γ w (P.mate w) := by rw [hR4, add_zero]
    rw [← LinearMap.add_apply, e, hfix]
  rw [← add_sum_erase _ _ hp, one_add_Γ_rowW_of_mate_eq rfl, zero_add,
    sum_eq_nsmul_of_pair P _ (rowW P) (m - 1) _ hT hcl hg, Nat.cast_smul_eq_nsmul F₂]

/-- `Σ_(w ≠ v) (1 + Γ_vw) = (m - 1) · 1` on `W V` for `|V| = 2m` (`Γ`, ham-spin c7b3809), from
`sum_one_add_Γ_rowW` on the spanning fingerprints (`span_rowW`). -/
theorem sum_one_add_Γ {m : ℕ} (hV : Fintype.card V = 2 * m) (v : V) :
    ∑ w ∈ univ.erase v, (1 + Γ v w) = ((m - 1 : ℕ) : F₂) • (1 : Module.End F₂ (W V)) := by
  refine LinearMap.ext_on_range span_rowW fun P ↦ ?_
  rw [LinearMap.sum_apply, sum_one_add_Γ_rowW hV v P, LinearMap.smul_apply, Module.End.one_apply]

/-- (i) The contraction-sum identity of `results/parity-apps-contra.md` §4.3 (organize-archive
d6e5620) in bilinear form. For `|V| = 2m`, a vertex `v` and matchings `R_w ∋ vw`,
`Σ_(w ≠ v) ⟨y_vw f, y_vw g⟩ = (m - 1) ⟨f, g⟩` (`fpForm`, ham-spin c7b3809). It is
`fpForm_edgeStarW` summed with `sum_one_add_Γ`. -/
theorem sum_fpForm_edgeStarW {m : ℕ} (hV : Fintype.card V = 2 * m) (h3 : 2 < Fintype.card V)
    (v : V) (R : V → PerfectMatching V) (hR : ∀ w ∈ univ.erase v, (R w).mate v = w)
    (f g : W V) :
    ∑ w ∈ univ.erase v, fpForm (edgeStarW (R w) v h3 f) (edgeStarW (R w) v h3 g) =
      ((m - 1 : ℕ) : F₂) * fpForm f g := by
  have e : ∀ w ∈ univ.erase v, fpForm (edgeStarW (R w) v h3 f) (edgeStarW (R w) v h3 g) =
      fpForm f ((1 + Γ v w) g) := fun w hw ↦ by rw [fpForm_edgeStarW, hR w hw]
  rw [sum_congr rfl e, ← map_sum, ← LinearMap.sum_apply, sum_one_add_Γ hV v, LinearMap.smul_apply,
    Module.End.one_apply, map_smul, smul_eq_mul]

/-- (i) The contraction-sum identity `Σ_x H[P/vx, R/vx] = (m - 1) H[P, R]` over `𝔽₂` of
`results/mine-parity-apps.md` item (a) (organize-archive 1130fbd), for `|V| = 2m`. Here
`P/vx = contract (E x) P` for any matching `E x ∋ vx` (`contract`, ham-spin c7b3809), and the
terms with `vx ∈ P` or `vx ∈ Q` are `0`, since there `y_vx(φ(P))` or `y_vx(φ(Q))` vanishes. -/
theorem sum_H_contract {m : ℕ} (hV : Fintype.card V = 2 * m) (hm : 2 ≤ m) (v : V)
    (E : V → PerfectMatching V) (hE : ∀ x ∈ univ.erase v, (E x).mate v = x)
    (P Q : PerfectMatching V) :
    ∑ x ∈ univ.erase v, (if P.mate v = x ∨ Q.mate v = x then 0 else
        H (contract (E x) P (({v, (E x).mate v} : Finset V)ᶜ) (mate_mem_compl_pair rfl))
          (contract (E x) Q (({v, (E x).mate v} : Finset V)ᶜ) (mate_mem_compl_pair rfl))) =
      ((m - 1 : ℕ) : F₂) * H P Q := by
  have h3 : 2 < Fintype.card V := by omega
  rw [← fpForm_rowW, ← sum_fpForm_edgeStarW hV h3 v E hE]
  refine sum_congr rfl fun x hx ↦ ?_
  have hx' := hE x hx
  by_cases hP : P.mate v = x
  · rw [ite_eq_left (Or.inl hP), edgeStarW_rowW, ite_eq_left (hP.trans hx'.symm), map_zero,
      LinearMap.zero_apply]
  by_cases hQ : Q.mate v = x
  · rw [ite_eq_left (Or.inr hQ), edgeStarW_rowW _ _ _ Q, ite_eq_left (hQ.trans hx'.symm),
      map_zero]
  rw [ite_eq_right (not_or.mpr ⟨hP, hQ⟩), edgeStarW_rowW, edgeStarW_rowW,
    ite_eq_right fun h ↦ hP (h.trans hx'), ite_eq_right fun h ↦ hQ (h.trans hx'), fpForm_rowW]

end ContractionSum

section StarQuad

/-- `Q̂(u) = Σ_(w ≠ v) q_w(y_vw(u))` of `results/parity-apps-contra.md` §4.3 (organize-archive
d6e5620), for a family `q_w` of quadratic forms on `W (V ∖ {v, R_w(v)})` and the star restrictions
`y_vw = edgeStarW (R w) v`. -/
noncomputable def starQuad (h3 : 2 < Fintype.card V) (v : V) (R : V → PerfectMatching V)
    (q : ∀ w, QuadraticForm F₂ (W (({v, (R w).mate v} : Finset V)ᶜ : Finset V))) :
    QuadraticForm F₂ (W V) :=
  ∑ w ∈ univ.erase v, (q w).comp (edgeStarW (R w) v h3)

/-- `Q̂(u) = Σ_(w ≠ v) q_w(y_vw(u))` (`results/parity-apps-contra.md` §4.3, organize-archive
d6e5620). -/
theorem starQuad_apply (h3 : 2 < Fintype.card V) (v : V) (R : V → PerfectMatching V)
    (q : ∀ w, QuadraticForm F₂ (W (({v, (R w).mate v} : Finset V)ᶜ : Finset V))) (u : W V) :
    starQuad h3 v R q u = ∑ w ∈ univ.erase v, q w (edgeStarW (R w) v h3 u) := by
  rw [starQuad, ← QuadraticMap.evalAddMonoidHom_apply, map_sum]
  rfl

/-- The polar form of `Q̂` is `Σ_(w ≠ v) ⟨y_vw f, y_vw g⟩` when every `q_w` has polar form `fpForm`
(ham-spin c7b3809). -/
theorem polar_starQuad (h3 : 2 < Fintype.card V) (v : V) (R : V → PerfectMatching V)
    (q : ∀ w, QuadraticForm F₂ (W (({v, (R w).mate v} : Finset V)ᶜ : Finset V)))
    (hq : ∀ w ∈ univ.erase v, QuadraticMap.polarBilin (q w) = fpForm) (f g : W V) :
    QuadraticMap.polar (starQuad h3 v R q) f g =
      ∑ w ∈ univ.erase v, fpForm (edgeStarW (R w) v h3 f) (edgeStarW (R w) v h3 g) := by
  simp only [QuadraticMap.polar, starQuad_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun w hw ↦ ?_
  rw [← hq w hw, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, map_add]

/-- `polarBilin Q̂ = (m - 1) · fpForm` for `|V| = 2m` and matchings `R_w ∋ vw`, by the
contraction-sum identity `sum_fpForm_edgeStarW`. This is `B̂ = (m - 1)⟨,⟩` of
`results/parity-apps-contra.md` §4.3 (organize-archive d6e5620). -/
theorem polarBilin_starQuad {m : ℕ} (hV : Fintype.card V = 2 * m) (h3 : 2 < Fintype.card V)
    (v : V) (R : V → PerfectMatching V) (hR : ∀ w ∈ univ.erase v, (R w).mate v = w)
    (q : ∀ w, QuadraticForm F₂ (W (({v, (R w).mate v} : Finset V)ᶜ : Finset V)))
    (hq : ∀ w ∈ univ.erase v, QuadraticMap.polarBilin (q w) = fpForm) :
    QuadraticMap.polarBilin (starQuad h3 v R q) = ((m - 1 : ℕ) : F₂) • fpForm :=
  LinearMap.ext₂ fun f g ↦ by
    rw [QuadraticMap.polarBilin_apply_apply, polar_starQuad h3 v R q hq,
      sum_fpForm_edgeStarW hV h3 v R hR, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]

/-- `Q̂(φ(P)) = 0` when every `q_w` vanishes on fingerprints, since each `y_vw(φ(P))` is `0` or a
fingerprint (`edgeStarW_rowW`; `results/parity-apps-contra.md` §4.3, organize-archive d6e5620). -/
theorem starQuad_rowW (h3 : 2 < Fintype.card V) (v : V) (R : V → PerfectMatching V)
    (q : ∀ w, QuadraticForm F₂ (W (({v, (R w).mate v} : Finset V)ᶜ : Finset V)))
    (hq0 : ∀ w ∈ univ.erase v, ∀ X, q w (rowW X) = 0) (P : PerfectMatching V) :
    starQuad h3 v R q (rowW P) = 0 := by
  rw [starQuad_apply]
  refine sum_eq_zero fun w hw ↦ ?_
  rw [edgeStarW_rowW]
  split_ifs
  · exact QuadraticMap.map_zero _
  · exact hq0 w hw _

/-- (ii), even case, of `results/parity-apps-contra.md` §4.3 (organize-archive d6e5620). For
`|V| = 2m` with `m` even, matchings `R_w ∋ vw` and forms `q_w` on `W (V ∖ {v, w})` with polar form
`fpForm` vanishing on fingerprints, `Q̂ = Q` for the form `Q` of `existsUnique_quadraticForm`
(ham-spin c7b3809). The polar form of `Q̂` is `(m - 1) fpForm = fpForm`. -/
theorem starQuad_eq_of_even {m : ℕ} (hV : Fintype.card V = 2 * m) (h3 : 2 < Fintype.card V)
    (heven : Even m) (v : V) (R : V → PerfectMatching V)
    (hR : ∀ w ∈ univ.erase v, (R w).mate v = w)
    (q : ∀ w, QuadraticForm F₂ (W (({v, (R w).mate v} : Finset V)ᶜ : Finset V)))
    (hq : ∀ w ∈ univ.erase v, QuadraticMap.polarBilin (q w) = fpForm)
    (hq0 : ∀ w ∈ univ.erase v, ∀ X, q w (rowW X) = 0) {Q : QuadraticForm F₂ (W V)}
    (hQ : QuadraticMap.polarBilin Q = fpForm) (hQ0 : ∀ P, Q (rowW P) = 0) :
    starQuad h3 v R q = Q := by
  have h1 : ((m - 1 : ℕ) : F₂) = 1 := by
    obtain ⟨k, rfl⟩ := heven
    exact ZMod.natCast_eq_one_iff_odd.mpr ⟨k - 1, by omega⟩
  refine quadraticForm_eq_of_polarBilin ?_ hQ (starQuad_rowW h3 v R q hq0) hQ0
  rw [polarBilin_starQuad hV h3 v R hR q hq, h1, one_smul]

/-- (ii), odd case, of `results/parity-apps-contra.md` §4.3 (organize-archive d6e5620). For
`|V| = 2m` with `m` odd and `q_w` as in `starQuad_eq_of_even`, `Q̂ = 0`. Its polar form is
`(m - 1) fpForm = 0`, so `Q̂` is additive, and it vanishes on the spanning fingerprints. -/
theorem starQuad_eq_zero_of_odd {m : ℕ} (hV : Fintype.card V = 2 * m) (h3 : 2 < Fintype.card V)
    (hodd : Odd m) (v : V) (R : V → PerfectMatching V)
    (hR : ∀ w ∈ univ.erase v, (R w).mate v = w)
    (q : ∀ w, QuadraticForm F₂ (W (({v, (R w).mate v} : Finset V)ᶜ : Finset V)))
    (hq : ∀ w ∈ univ.erase v, QuadraticMap.polarBilin (q w) = fpForm)
    (hq0 : ∀ w ∈ univ.erase v, ∀ X, q w (rowW X) = 0) :
    starQuad h3 v R q = 0 := by
  have h0 : ((m - 1 : ℕ) : F₂) = 0 := by
    obtain ⟨k, rfl⟩ := hodd
    exact ZMod.natCast_eq_zero_iff_even.mpr ⟨k, by omega⟩
  have hpol := polarBilin_starQuad hV h3 v R hR q hq
  rw [h0, zero_smul] at hpol
  have hadd : ∀ f g : W V, starQuad h3 v R q (f + g) = starQuad h3 v R q f + starQuad h3 v R q g :=
    fun f g ↦ by
      rw [QuadraticMap.map_add (starQuad h3 v R q) f g, ← QuadraticMap.polarBilin_apply_apply, hpol,
        LinearMap.zero_apply, LinearMap.zero_apply, add_zero]
  ext u
  rw [zero_apply]
  have hu : u ∈ Submodule.span F₂ (Set.range (rowW (V := V))) := by
    rw [span_rowW]
    exact Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨P, rfl⟩ := hf
    exact starQuad_rowW h3 v R q hq0 P
  | zero => exact QuadraticMap.map_zero _
  | add f g _ _ hf hg => rw [hadd, hf, hg, add_zero]
  | smul c f _ hf => rw [QuadraticMap.map_smul, hf, smul_zero]

end StarQuad

section Weight

/-- `|V ∖ {v, R(v)}| = 2(m - 1)` for `|V| = 2m`, the size of the star of
`results/parity-apps-contra.md` §4.1 (organize-archive d6e5620). -/
theorem card_compl_pair_mate {m : ℕ} (hV : Fintype.card V = 2 * m) (R : PerfectMatching V)
    (v : V) : #(({v, R.mate v} : Finset V)ᶜ) = 2 * (m - 1) := by
  rw [card_compl, card_pair (R.mate_ne v).symm, hV]
  omega

/-- For `|V| = 2m` and `v ∈ V` there are matchings `R_w ∋ vw` for every `w ≠ v`: conjugate one
matching `P` (`card_eq_doubleFactorial`, ham-spin c7b3809) by `(P(v) w)`. -/
theorem exists_mate_eq_family {m : ℕ} (hV : Fintype.card V = 2 * m) (v : V) :
    ∃ R : V → PerfectMatching V, ∀ w ∈ univ.erase v, (R w).mate v = w := by
  have hpos : 0 < Fintype.card (PerfectMatching V) := by
    rw [card_eq_doubleFactorial hV]
    exact Nat.doubleFactorial_pos _
  obtain ⟨P⟩ := Fintype.card_pos_iff.mp hpos
  refine ⟨fun w ↦ swap (P.mate v) w • P, fun w hw ↦ ?_⟩
  have hwv : v ≠ w := (ne_of_mem_erase hw).symm
  rw [smul_mate, swap_inv, swap_apply_of_ne_of_ne (P.mate_ne v).symm hwv, swap_apply_left]

/-- `wt_m(u) = Σ_(w ≠ v) wt_(m-1)(y_vw(u))` for matchings `R_w ∋ vw` (`card_eq_sum_card_mate`,
`card_filter_mate_eq`, ham_pairings main 253909e). -/
theorem card_eq_sum_card_edgeStarW (h3 : 2 < Fintype.card V) (v : V) (R : V → PerfectMatching V)
    (hR : ∀ w ∈ univ.erase v, (R w).mate v = w) (u : W V) :
    #{P | (u : PerfectMatching V → F₂) P = 1} =
      ∑ w ∈ univ.erase v, #{X | (edgeStarW (R w) v h3 u :
        PerfectMatching (({v, (R w).mate v} : Finset V)ᶜ : Finset V) → F₂) X = 1} := by
  rw [card_eq_sum_card_mate v]
  refine sum_congr rfl fun w hw ↦ ?_
  conv_lhs => rw [← hR w hw]
  exact card_filter_mate_eq (R w) rfl _

private theorem sum_modEq {ι : Type*} (s : Finset ι) {f g : ι → ℕ} {n : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD n]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD n] := by
  unfold Nat.ModEq
  rw [sum_nat_mod, sum_congr rfl fun i hi ↦ (h i hi : f i % n = g i % n), ← sum_nat_mod]

private theorem sum_eight_mul_val_modEq {ι : Type*} (s : Finset ι) (a : ι → F₂) :
    ∑ i ∈ s, 8 * (a i).val ≡ 8 * (∑ i ∈ s, a i).val [MOD 16] := by
  rw [← mul_sum]
  refine Nat.ModEq.mul_left' 8 (n := 2) ?_
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum]
  simp only [ZMod.natCast_zmod_val]

/-- `wt ≡ 8Q (mod 16)` on `W V`: for every quadratic form `Q` with polar form `fpForm` vanishing on
fingerprints (`existsUnique_quadraticForm`, ham-spin c7b3809), every `u ∈ W V` has
`#{P | u(P) = 1} ≡ 8 Q(u) (mod 16)`. This is Theorem 4.2 of `results/parity-apps-contra.md`
(organize-archive d6e5620) at one `V`. -/
def WeightLaw (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ Q : QuadraticForm F₂ (W V), QuadraticMap.polarBilin Q = fpForm → (∀ P, Q (rowW P) = 0) →
    ∀ u : W V, #{P | (u : PerfectMatching V → F₂) P = 1} ≡ 8 * (Q u).val [MOD 16]

/-- The step `m - 1 → m` of `results/parity-apps-contra.md` Theorem 4.2 (organize-archive
d6e5620): if `wt ≡ 8 q_w (mod 16)` on each `W (V ∖ {v, w})`, then `wt ≡ 8 Q̂ (mod 16)` on `W V`,
since `wt_m(u) = Σ_w wt_(m-1)(y_vw(u))` and `8a mod 16` depends only on `a mod 2`. -/
theorem card_modEq_starQuad (h3 : 2 < Fintype.card V) (v : V) (R : V → PerfectMatching V)
    (hR : ∀ w ∈ univ.erase v, (R w).mate v = w)
    (q : ∀ w, QuadraticForm F₂ (W (({v, (R w).mate v} : Finset V)ᶜ : Finset V)))
    (hlaw : ∀ w ∈ univ.erase v, ∀ y : W (({v, (R w).mate v} : Finset V)ᶜ : Finset V),
      #{X | (y : PerfectMatching (({v, (R w).mate v} : Finset V)ᶜ : Finset V) → F₂) X = 1} ≡
        8 * (q w y).val [MOD 16]) (u : W V) :
    #{P | (u : PerfectMatching V → F₂) P = 1} ≡ 8 * (starQuad h3 v R q u).val [MOD 16] := by
  rw [card_eq_sum_card_edgeStarW h3 v R hR, starQuad_apply]
  exact (sum_modEq _ fun w hw ↦ hlaw w hw _).trans (sum_eight_mul_val_modEq _ _)

/-- The forms `q_w = Q_(m-1)` of `starQuad` exist on the stars `W (V ∖ {v, R_w(v)})` for `|V| = 2m`
with `m ≥ 5` (`existsUnique_quadraticForm`, ham-spin c7b3809). -/
theorem exists_quad_family {m : ℕ} (hV : Fintype.card V = 2 * m) (hm : 5 ≤ m) (v : V)
    (R : V → PerfectMatching V) :
    ∃ q : ∀ w, QuadraticForm F₂ (W (({v, (R w).mate v} : Finset V)ᶜ : Finset V)),
      (∀ w, QuadraticMap.polarBilin (q w) = fpForm) ∧ ∀ w X, q w (rowW X) = 0 := by
  have h : ∀ w, ∃ Q : QuadraticForm F₂ (W (({v, (R w).mate v} : Finset V)ᶜ : Finset V)),
      QuadraticMap.polarBilin Q = fpForm ∧ ∀ X, Q (rowW X) = 0 := fun w ↦
    (existsUnique_quadraticForm (m := m - 1)
      (by rw [Fintype.card_coe, card_compl_pair_mate hV]) (by omega)).exists
  choose q hq hq0 using h
  exact ⟨q, hq, hq0⟩

/-- Theorem 4.2 of `results/parity-apps-contra.md` (organize-archive d6e5620), lifting step at even
`m`. For `|V| = 2m` with `m ≥ 6` even, `wt ≡ 8Q (mod 16)` on every `W A` with `|A| = 2(m - 1)`
gives it on `W V`, by `card_modEq_starQuad` and `Q̂ = Q` (`starQuad_eq_of_even`). -/
theorem weightLaw_of_even {m : ℕ} (hV : Fintype.card V = 2 * m) (hm : 5 ≤ m) (heven : Even m)
    (hlaw : ∀ A : Finset V, #A = 2 * (m - 1) → WeightLaw A) : WeightLaw V := by
  intro Q hQ hQ0 u
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h3 : 2 < Fintype.card V := by omega
  obtain ⟨R, hR⟩ := exists_mate_eq_family hV v
  obtain ⟨q, hq, hq0⟩ := exists_quad_family hV hm v R
  have h := card_modEq_starQuad h3 v R hR q
    (fun w _ ↦ hlaw _ (card_compl_pair_mate hV (R w) v) (q w) (hq w) (hq0 w)) u
  rwa [starQuad_eq_of_even hV h3 heven v R hR q (fun w _ ↦ hq w) (fun w _ ↦ hq0 w) hQ hQ0] at h

/-- Theorem 4.2 of `results/parity-apps-contra.md` (organize-archive d6e5620), step at odd `m`.
For `|V| = 2m` with `m ≥ 5` odd, `wt ≡ 8Q (mod 16)` on every `W A` with `|A| = 2(m - 1)` gives
`16 ∣ wt` on `W V`, by `card_modEq_starQuad` and `Q̂ = 0` (`starQuad_eq_zero_of_odd`). -/
theorem sixteen_dvd_card_of_odd {m : ℕ} (hV : Fintype.card V = 2 * m) (hm : 5 ≤ m) (hodd : Odd m)
    (hlaw : ∀ A : Finset V, #A = 2 * (m - 1) → WeightLaw A) (u : W V) :
    16 ∣ #{P | (u : PerfectMatching V → F₂) P = 1} := by
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h3 : 2 < Fintype.card V := by omega
  obtain ⟨R, hR⟩ := exists_mate_eq_family hV v
  obtain ⟨q, hq, hq0⟩ := exists_quad_family hV hm v R
  have h := card_modEq_starQuad h3 v R hR q
    (fun w _ ↦ hlaw _ (card_compl_pair_mate hV (R w) v) (q w) (hq w) (hq0 w)) u
  rw [starQuad_eq_zero_of_odd hV h3 hodd v R hR q (fun w _ ↦ hq w) (fun w _ ↦ hq0 w),
    zero_apply, ZMod.val_zero, mul_zero] at h
  exact Nat.modEq_zero_iff_dvd.mp h

end Weight

section Base

variable {V' : Type*} [Fintype V'] [DecidableEq V']

/-- `wCongr e` (ham-spin c7b3809) is an isometry of the fingerprint pairings, since
`H[congr e P, congr e Q] = H[P, Q]` (`H_congr`). -/
theorem fpForm_wCongr (e : V ≃ V') (f g : W V) : fpForm (wCongr e f) (wCongr e g) = fpForm f g := by
  have key : (fpForm (V := V')).compl₁₂ (wCongr e).toLinearMap (wCongr e).toLinearMap =
      fpForm (V := V) := by
    refine LinearMap.ext_on_range span_rowW fun P ↦ LinearMap.ext_on_range span_rowW fun Q ↦ ?_
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, wCongr_rowW, fpForm_rowW, H_congr]
  exact LinearMap.congr_fun₂ key f g

/-- `wCongr e` (ham-spin c7b3809) preserves weights. -/
theorem card_wCongr_apply_eq_one (e : V ≃ V') (u : W V) :
    #{P | (wCongr e u : PerfectMatching V' → F₂) P = 1} =
      #{P | (u : PerfectMatching V → F₂) P = 1} :=
  card_equiv (congr e).symm fun P ↦ by
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    rfl

/-- The `m = 5` base of `results/parity-apps-contra.md` Theorem 4.2 (organize-archive d6e5620),
carried as a hypothesis: on `W (Fin 10)`, `#{P | u(P) = 1} ≡ 8 Q(u) (mod 16)` with
`Q = hamQuad 0 1 2` (ham-spin c7b3809). It is an exact computation on all `2^16` vectors in
`results/parity-apps-factcheck-contra.md` §3 (d6e5620), with no paper proof.
`results/mine-parity-apps.md` item (a) (organize-archive 1130fbd) reduces it, through `Q̂_5 = 0`
(`starQuad_eq_zero_of_odd`) and the `m = 4` weights (`48` on fingerprints, `56` on other nonzero
vectors, not in Lean), to `#{x | y_vx(u) ∈ S_30} ≡ Q_5(u) (mod 2)` with `S_30` the singular
non-fingerprints of `W_4`. `weightLawFive_iff` : it is
exactly `WeightLaw (Fin 10)`. -/
def WeightLawFive : Prop :=
  ∀ u : W (Fin 10),
    #{P | (u : PerfectMatching (Fin 10) → F₂) P = 1} ≡ 8 * (hamQuad 0 1 2 u).val [MOD 16]

/-- `WeightLawFive` is the weight law on `W (Fin 10)`, by uniqueness of `Q`
(`existsUnique_quadraticForm`, ham-spin c7b3809). -/
theorem weightLawFive_iff : WeightLawFive ↔ WeightLaw (Fin 10) :=
  ⟨fun h5 Q hQ hQ0 u ↦ by
      rw [quadraticForm_eq_of_polarBilin hQ (polarBilin_hamQuad (by decide) (by decide)
        (by decide)) hQ0 (hamQuad_rowW (by simp) 0 1 2)]
      exact h5 u,
    fun h u ↦ h _ (polarBilin_hamQuad (by decide) (by decide) (by decide))
      (hamQuad_rowW (by simp) 0 1 2) u⟩

/-- `WeightLawFive` gives `WeightLaw V` for every `|V| = 10`, transported along `wCongr`
(ham-spin c7b3809) and the uniqueness of `Q` (`quadraticForm_eq_of_polarBilin`). -/
theorem weightLaw_of_card_eq_ten (h5 : WeightLawFive) (hV : Fintype.card V = 10) :
    WeightLaw V := by
  intro Q hQ hQ0 u
  set e := Fintype.equivFinOfCardEq hV
  have hpol : QuadraticMap.polarBilin
      ((hamQuad (0 : Fin 10) 1 2).comp (wCongr e).toLinearMap) = fpForm :=
    LinearMap.ext₂ fun f g ↦ by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
      simp only [QuadraticMap.comp_apply, map_add]
      rw [← QuadraticMap.polar, ← QuadraticMap.polarBilin_apply_apply,
        polarBilin_hamQuad (by decide) (by decide) (by decide)]
      exact fpForm_wCongr e f g
  have hzero : ∀ P, (hamQuad (0 : Fin 10) 1 2).comp (wCongr e).toLinearMap (rowW P) = 0 := by
    intro P
    rw [QuadraticMap.comp_apply, LinearEquiv.coe_coe, wCongr_rowW]
    exact hamQuad_rowW (by simp) _ _ _ _
  rw [quadraticForm_eq_of_polarBilin hQ hpol hQ0 hzero, QuadraticMap.comp_apply,
    LinearEquiv.coe_coe, ← card_wCongr_apply_eq_one e u]
  exact h5 _

/-- (iii) at `m = 6`, Theorem 4.2 part 2 of `results/parity-apps-contra.md` (organize-archive
d6e5620), given the `m = 5` base `WeightLawFive`: `wt ≡ 8Q (mod 16)` on `W V` for `|V| = 12`. -/
theorem weightLaw_of_card_eq_twelve (h5 : WeightLawFive) (hV : Fintype.card V = 12) :
    WeightLaw V :=
  weightLaw_of_even (m := 6) hV (by norm_num) (by decide) fun A hA ↦
    weightLaw_of_card_eq_ten h5 (by rw [Fintype.card_coe, hA])

/-- (iii) at `m = 6` for `Q = hamQuad v x y` (ham-spin c7b3809): given `WeightLawFive`, for
`|V| = 12` and distinct `v, x, y`, every `u ∈ W V` has
`#{P | u(P) = 1} ≡ 8 Q(u) (mod 16)`. So the parity of the number of Hamiltonian pairs of a list
is bit `3` of `#{P | X(P) odd}` (`results/parity-apps-contra.md` §4.2, organize-archive d6e5620). -/
theorem card_modEq_hamQuad_of_card_eq_twelve (h5 : WeightLawFive) (hV : Fintype.card V = 12)
    {v x y : V} (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) (u : W V) :
    #{P | (u : PerfectMatching V → F₂) P = 1} ≡ 8 * (hamQuad v x y u).val [MOD 16] :=
  weightLaw_of_card_eq_twelve h5 hV _ (polarBilin_hamQuad hvx hvy hxy)
    (hamQuad_rowW (by omega) v x y) u

/-- `16 ∣ wt` on `W V` for `|V| = 14`, given `WeightLawFive`: the step `6 → 7` with `Q̂ = 0`
(`sixteen_dvd_card_of_odd`; `results/parity-apps-contra.md` §4.3, organize-archive d6e5620). -/
theorem sixteen_dvd_card_of_card_eq_fourteen (h5 : WeightLawFive) (hV : Fintype.card V = 14)
    (u : W V) : 16 ∣ #{P | (u : PerfectMatching V → F₂) P = 1} :=
  sixteen_dvd_card_of_odd (m := 7) hV (by norm_num) (by decide)
    (fun A hA ↦ weightLaw_of_card_eq_twelve h5 (by rw [Fintype.card_coe, hA])) u

/-- (iii) Theorem 4.2 part 3 of `results/parity-apps-contra.md` (organize-archive d6e5620), given
`WeightLawFive`, in function form. On `|V| = 2n` with `n ≥ 7`, every `f ∈ W V` takes the value `1`
on a multiple of sixteen matchings. The base `n = 7` is `sixteen_dvd_card_of_card_eq_fourteen`,
and the step is the induction of `eight_dvd_card_apply_eq_one` (ham_pairings main 253909e). -/
theorem sixteen_dvd_card_apply_eq_one (h5 : WeightLawFive) {n : ℕ} (hV : Fintype.card V = 2 * n)
    (hn : 7 ≤ n) {f : PerfectMatching V → F₂} (hf : f ∈ W V) : 16 ∣ #{Q | f Q = 1} := by
  induction n, hn using Nat.le_induction generalizing V with
  | base => exact sixteen_dvd_card_of_card_eq_fourteen h5 (hV.trans (by norm_num)) ⟨f, hf⟩
  | succ n hn ih =>
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rw [card_eq_sum_card_mate v]
    refine dvd_sum fun w hw ↦ ?_
    have hvw : v ≠ w := (ne_of_mem_erase hw).symm
    by_cases hR : ∃ R : PerfectMatching V, R.mate v = w
    · obtain ⟨R, hR⟩ := hR
      have hA : #({v, w} : Finset V)ᶜ = 2 * n := by
        rw [card_compl, card_pair hvw, hV]
        omega
      rw [card_filter_mate_eq R hR]
      exact ih (by rw [Fintype.card_coe, hA])
        (comp_glue_mem_W R _ _ (card_pos.mp (by omega)) hf)
    · rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun Q _ h ↦ hR ⟨Q, h.2⟩)]
      exact dvd_zero 16

/-- (iii) `16` divides every weight of the fingerprint code `C_n` for `|V| = 2n` and every
`n ≥ 7`, given `WeightLawFive` (`results/parity-apps-contra.md` Theorem 4.2 part 3,
organize-archive d6e5620). Weights are `#{Q | ⟨u, φ(Q)⟩ = 1}` (`fpForm`, `rowW`, ham-spin
c7b3809). -/
theorem sixteen_dvd_card_fpForm_eq_one (h5 : WeightLawFive) {n : ℕ}
    (hV : Fintype.card V = 2 * n) (hn : 7 ≤ n) (u : W V) :
    16 ∣ #{Q | fpForm u (rowW Q) = 1} := by
  simp only [fpForm_rowW_right]
  exact sixteen_dvd_card_apply_eq_one h5 hV hn u.2

end Base

end Pairing.PerfectMatching
