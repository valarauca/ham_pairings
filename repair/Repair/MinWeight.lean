import Repair.DensityGlue
import Repair.TriplyEven

/-!
# The minimum weight of the fingerprint code (COD-305)

Let `|V| = 2n` with `n ≥ 1`. Each `u ∈ W V` gives the codeword `c_u = (⟨u, φ(Q)⟩)_Q` of the
fingerprint code `C_n`, with `φ(Q) = rowW Q` and `⟨u, φ(Q)⟩ = u(Q)` (`fpForm_rowW_right`, ham-spin
c7b3809). This file proves Proposition 1 of `results/outside-applications-contra.md` §1.2
(organize-archive 8a04fbd): every nonzero codeword has weight at least
`d_n = 2^(n-1) (n-1)!`, and the words of weight `d_n` are exactly the rows `c_(φ(P))`. The step
`φ(P) ↦ φ_(n-1)(P ∖ e)` that `results/outside-applications-factcheck-contra.md` §A (8a04fbd)
flags is not used. The recursion reads each part of the weight directly on `V ∖ {v, w}`
(`card_filter_mate_eq`, `comp_glue_mem_W`, ham_pairings main 253909e). The summary is
`results/mine-outside-applications.md` §(a) (674549e).

* Edge stars. `L_e = edgeStar e = ker(1 + Γ_e)` (ham-spin c7b3809).
  `mem_edgeStar_of_forall_apply_eq_zero` : if `u` vanishes on every matching through `ij`, then
  `u ∈ L_(ij)`. The proof writes `(1 + Γ_ij) φ(Q) = Γ_(aj) φ(Q) = φ((a j) Q)` for `a = Q(i) ≠ j`
  (`Γ_eq_add`), a row through `ij`, and uses that `1 + Γ_ij` is self-adjoint and `fpForm` is
  nondegenerate. `orthogonal_edgeStar` : `L_e^⊥ = L_e`, so `L_e` is Lagrangian.
  `edgeStar_inf_edgeStar_eq_bot` : `L_(vx) ∩ L_(vy) = 0`, from `Γ_xv Γ_vy + Γ_vy Γ_xv = 1`
  (`Γ_anticomm_of_adj`, which is T1 `one_add_ρW_add_sq` for `(x v)(v y)`).
* `matchingStar_edgeSet_le_span_rowW` : `L_P ≤ ⟨φ(P)⟩`. For an edge `x x'` of `P` and a base
  vertex `o`, `y = (1 + Γ_(xx'))(Γ_(xo) y)` on `L_P`, so `L_P` lies in the span of the rows
  agreeing with `P` on more and more vertices.
* `le_card_apply_eq_one`, `le_card_fpForm_eq_one` : `d_n ≤ wt(c_u)` for `u ≠ 0`. Fix `v`. The
  weight splits over the `2n - 1` edges `vw` (`card_eq_sum_card_mate`), each part is `0` or a
  nonzero weight of `C_(n-1)`, and at most one part is `0`, since a zero part puts `u` in
  `L_(vw)`. So `wt(c_u) ≥ (2n - 2) d_(n-1) = d_n`.
* `card_fpForm_rowW_eq_one` : `wt(c_(φ(P))) = d_n` (`card_ham_eq`, ham_pairings main 253909e).
  `exists_eq_rowW_of_card_fpForm_le`, `card_fpForm_eq_one_eq_iff` : `wt(c_u) = d_n` iff
  `u = φ(P)` for some `P`. Equality leaves one zero part at every vertex `v`, an edge `v μ(v)`
  with `u ∈ L_(v μ(v))`. Uniqueness makes `μ` an involution, hence a perfect matching `P` with
  `u ∈ L_P = ⟨φ(P)⟩`.
-/

namespace Pairing.PerfectMatching

open Equiv Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem f2_eq_one_of_ne_zero' : ∀ a : F₂, a ≠ 0 → a = 1 := by
  decide

private theorem f2_eq_zero_of_ne_one' : ∀ a : F₂, a ≠ 1 → a = 0 := by
  decide

private theorem W_add_self' (x : W V) : x + x = 0 := by
  rw [← two_smul F₂ x, show (2 : F₂) = 0 by decide, zero_smul]

section Star

omit [Fintype V] in
private theorem swap_smul_mate_eq {i j : V} (hij : i ≠ j) (Q : PerfectMatching V) :
    (swap (Q.mate i) j • Q).mate i = j := by
  rw [smul_mate, swap_inv, swap_apply_of_ne_of_ne (Q.mate_ne i).symm hij, swap_apply_left]

private theorem Γ_rowW_of_mate_eq {i j : V} {Q : PerfectMatching V} (hQ : Q.mate i = j) :
    Γ i j (rowW Q) = rowW Q := by
  subst hQ
  rw [Γ, ρW_rowW, swap_mate_smul]

private theorem one_add_Γ_rowW_of_mate_eq {i j : V} {Q : PerfectMatching V} (hQ : Q.mate i = j) :
    (1 + Γ i j) (rowW Q) = 0 := by
  rw [LinearMap.add_apply, Module.End.one_apply, Γ_rowW_of_mate_eq hQ, W_add_self']

private theorem one_add_Γ_rowW {i j : V} (hij : i ≠ j) {Q : PerfectMatching V}
    (hQ : Q.mate i ≠ j) : (1 + Γ i j) (rowW Q) = rowW (swap (Q.mate i) j • Q) := by
  rw [Γ_eq_add (Q.mate_ne i).symm hQ hij, LinearMap.add_apply, LinearMap.add_apply,
    Module.End.one_apply, Γ_rowW_of_mate_eq (Q := Q) (i := i) rfl, ← add_assoc, W_add_self',
    zero_add, Γ, ρW_rowW]

private theorem Γ_Γ (i j : V) (f : W V) : Γ i j (Γ i j f) = f := by
  rw [← Module.End.mul_apply, Γ_mul_self, Module.End.one_apply]

private theorem fpForm_Γ_left (i j : V) (f g : W V) :
    fpForm (Γ i j f) g = fpForm f (Γ i j g) := by
  have h := fpForm_ρW (swap i j) (Γ i j f) g
  change fpForm (Γ i j (Γ i j f)) (Γ i j g) = fpForm (Γ i j f) g at h
  rw [Γ_Γ] at h
  exact h.symm

private theorem fpForm_one_add_Γ_left (i j : V) (f g : W V) :
    fpForm ((1 + Γ i j) f) g = fpForm f ((1 + Γ i j) g) := by
  simp only [LinearMap.add_apply, Module.End.one_apply, map_add, fpForm_Γ_left]

/-- `L_(ij)^⊥ ≤ L_(ij)` in codeword form, for `i ≠ j` (`edgeStar`, ham-spin c7b3809): if
`u ∈ W V` vanishes on every matching through `ij`, then `u ∈ L_(ij)`. This is the step
"`w_e = 0` iff `w ∈ L_e`" of `results/outside-applications-contra.md` §1.2 Proposition 1
(organize-archive 8a04fbd). -/
theorem mem_edgeStar_of_forall_apply_eq_zero {i j : V} (hij : i ≠ j) {u : W V}
    (h : ∀ Q : PerfectMatching V, Q.mate i = j → (u : PerfectMatching V → F₂) Q = 0) :
    u ∈ edgeStar s(i, j) := by
  have hz : (fpForm u).comp (1 + Γ i j) = 0 := by
    refine LinearMap.ext_on_range span_rowW fun Q ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    by_cases hQ : Q.mate i = j
    · rw [one_add_Γ_rowW_of_mate_eq hQ, map_zero]
    · rw [one_add_Γ_rowW hij hQ, fpForm_rowW_right]
      exact h _ (swap_smul_mate_eq hij Q)
  rw [edgeStar_mk, LinearMap.mem_ker]
  refine fpForm_nondegenerate.1 _ fun g ↦ ?_
  rw [fpForm_one_add_Γ_left]
  exact LinearMap.congr_fun hz g

/-- The edge star `L_(ij)` (`edgeStar`, ham-spin c7b3809) is Lagrangian for the fingerprint
pairing, `L_(ij)^⊥ = L_(ij)`, when a third vertex `k` exists
(`results/outside-applications-contra.md` §1.2, organize-archive 8a04fbd). The inclusion `≤` is
`mem_edgeStar_of_forall_apply_eq_zero`. For `≥`, every `x ∈ L_(ij)` is `(1 + Γ_ij)(Γ_jk x)` by
`Γ_anticomm_of_adj`, and `1 + Γ_ij` is self-adjoint. -/
theorem orthogonal_edgeStar {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    fpForm.orthogonal (edgeStar s(i, j)) = edgeStar s(i, j) := by
  refine le_antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · refine mem_edgeStar_of_forall_apply_eq_zero hij fun Q hQ ↦ ?_
    rw [← fpForm_rowW_right, fpForm_comm]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp hu _
      (mem_edgeStar_mk.mpr (Γ_rowW_of_mate_eq hQ))
  · rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro x hx
    have hx' := mem_edgeStar_mk.mp hx
    have hu' : (1 + Γ i j) u = 0 := by
      rw [← LinearMap.mem_ker, ← edgeStar_mk]
      exact hu
    have e : x = (1 + Γ i j) (Γ j k x) := by
      have h := LinearMap.congr_fun (Γ_anticomm_of_adj hij hjk hik) x
      rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hx',
        Module.End.one_apply] at h
      rw [LinearMap.add_apply, Module.End.one_apply]
      exact h.symm.trans (add_comm _ _)
    rw [e, fpForm_one_add_Γ_left, hu', map_zero]

/-- Incident edge stars meet in `0`: `L_(vx) ∩ L_(vy) = 0` for distinct `v, x, y` (`edgeStar`,
ham-spin c7b3809). A common vector `u` satisfies `u = (Γ_xv Γ_vy + Γ_vy Γ_xv) u = u + u = 0`
(`Γ_anticomm_of_adj`, ham-spin c7b3809), the three-cycle identity `1 + τ + τ² = 0` of
`results/outside-applications-contra.md` §1.2 (organize-archive 8a04fbd). -/
theorem edgeStar_inf_edgeStar_eq_bot {v x y : V} (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    edgeStar s(v, x) ⊓ edgeStar s(v, y) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun u hu ↦ ?_
  rw [Submodule.mem_inf, mem_edgeStar_mk, mem_edgeStar_mk] at hu
  have h := LinearMap.congr_fun (Γ_anticomm_of_adj hvx.symm hvy hxy) u
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hu.2, Γ_comm x v, hu.1,
    hu.2, Module.End.one_apply, W_add_self'] at h
  exact h.symm

/-- The rows `φ(Q)` of the matchings `Q` that agree with `P` on `S`. -/
private def agreeSpan (P : PerfectMatching V) (S : Finset V) : Submodule F₂ (W V) :=
  Submodule.span F₂ (rowW '' {Q | ∀ s ∈ S, Q.mate s = P.mate s})

private theorem agreeSpan_empty (P : PerfectMatching V) : agreeSpan P ∅ = ⊤ := by
  rw [agreeSpan, eq_top_iff, ← span_rowW]
  refine Submodule.span_mono ?_
  rintro _ ⟨Q, rfl⟩
  exact ⟨Q, fun s hs ↦ by simp at hs, rfl⟩

private theorem agreeSpan_insert_of_mate_mem (P : PerfectMatching V) {S : Finset V} {x : V}
    (hx : P.mate x ∈ S) : agreeSpan P (insert x S) = agreeSpan P S := by
  unfold agreeSpan
  congr 2
  ext Q
  simp only [Set.mem_ofPred_eq, mem_insert, forall_eq_or_imp, and_iff_right_iff_imp]
  intro h
  have h1 := congrArg Q.mate (h _ hx)
  rw [mate_mate, mate_mate] at h1
  exact h1.symm

private theorem Γ_mem_agreeSpan (P : PerfectMatching V) {S : Finset V} {a b : V} (ha : a ∉ S)
    (hb : b ∉ S) (ha' : P.mate a ∉ S) (hb' : P.mate b ∉ S) {y : W V}
    (hy : y ∈ agreeSpan P S) : Γ a b y ∈ agreeSpan P S := by
  have hle : agreeSpan P S ≤ (agreeSpan P S).comap (Γ a b) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨Q, hQ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Submodule.subset_span ⟨swap a b • Q, fun s hs ↦ ?_, ?_⟩
    · have hsa : s ≠ a := fun h ↦ ha (h ▸ hs)
      have hsb : s ≠ b := fun h ↦ hb (h ▸ hs)
      rw [smul_mate, swap_inv, swap_apply_of_ne_of_ne hsa hsb, hQ s hs]
      refine swap_apply_of_ne_of_ne (fun h ↦ ha' ?_) (fun h ↦ hb' ?_)
      · rw [← h, mate_mate]
        exact hs
      · rw [← h, mate_mate]
        exact hs
    · rw [Γ, ρW_rowW]
  exact hle hy

private theorem one_add_Γ_mem_agreeSpan (P : PerfectMatching V) {S : Finset V} {x : V}
    (hx : x ∉ S) (hx' : P.mate x ∉ S) {y : W V} (hy : y ∈ agreeSpan P S) :
    (1 + Γ x (P.mate x)) y ∈ agreeSpan P (insert x S) := by
  have hle : agreeSpan P S ≤ (agreeSpan P (insert x S)).comap (1 + Γ x (P.mate x)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨Q, hQ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    by_cases hQx : Q.mate x = P.mate x
    · rw [one_add_Γ_rowW_of_mate_eq hQx]
      exact zero_mem _
    rw [one_add_Γ_rowW (P.mate_ne x).symm hQx]
    refine Submodule.subset_span ⟨_, fun s hs ↦ ?_, rfl⟩
    rcases mem_insert.mp hs with rfl | hs
    · exact swap_smul_mate_eq (P.mate_ne _).symm Q
    have hQs : Q.mate s = P.mate s := hQ s hs
    have h1 : s ≠ Q.mate x := by
      intro h
      have h2 : P.mate s = x := by rw [← hQs, h, mate_mate]
      apply hx'
      rw [← h2, mate_mate]
      exact hs
    have h2 : s ≠ P.mate x := fun h ↦ hx' (h ▸ hs)
    have h3 : P.mate s ≠ Q.mate x := fun h ↦ hx (Q.mate.injective (hQs.trans h) ▸ hs)
    have h4 : P.mate s ≠ P.mate x := fun h ↦ hx (P.mate.injective h ▸ hs)
    rw [smul_mate, swap_inv, swap_apply_of_ne_of_ne h1 h2, hQs, swap_apply_of_ne_of_ne h3 h4]
  exact hle hy

/-- `L_P ≤ ⟨φ(P)⟩` for every perfect matching `P` of a nonempty `V` (`matchingStar`, `rowW`,
ham-spin c7b3809), the last step of `results/outside-applications-contra.md` §1.2
Proposition 1 (organize-archive 8a04fbd). Fix `o`. For an edge `x x'` of `P` away from `o`,
every `y ∈ L_P` is `(1 + Γ_(xx'))(Γ_(xo) y)` (`Γ_anticomm_of_adj`). `Γ_(xo)` preserves the span
of the rows agreeing with `P` on a set `S` avoiding `o, P(o), x, x'`, and `1 + Γ_(xx')` sends it
into the span for `S ∪ {x}`. At `S = V ∖ {o, P(o)}` only `φ(P)` is left. -/
theorem matchingStar_edgeSet_le_span_rowW [Nonempty V] (P : PerfectMatching V) :
    matchingStar P.toGraph.edgeSet ≤ F₂ ∙ rowW P := by
  obtain ⟨o⟩ := ‹Nonempty V›
  have hY : ∀ S : Finset V, o ∉ S → P.mate o ∉ S →
      matchingStar P.toGraph.edgeSet ≤ agreeSpan P S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      rw [agreeSpan_empty]
      exact le_top
    | insert x S hxS ih =>
      intro ho hb y hy
      rw [mem_insert, not_or] at ho hb
      have hyS := ih ho.2 hb.2 hy
      by_cases hx' : P.mate x ∈ S
      · rwa [agreeSpan_insert_of_mate_mem P hx']
      have hxo : x ≠ o := fun h ↦ ho.1 h.symm
      have hx'o : P.mate x ≠ o := fun h ↦ hb.1 (by rw [← h, mate_mate])
      have hyx : Γ x (P.mate x) y = y :=
        mem_edgeStar_mk.mp (mem_matchingStar.mp hy _ (by simp [SimpleGraph.mem_edgeSet]))
      have e : y = (1 + Γ x (P.mate x)) (Γ x o y) := by
        have h := LinearMap.congr_fun (Γ_anticomm_of_adj (P.mate_ne x) hxo hx'o) y
        rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, Γ_comm (P.mate x) x,
          hyx, Module.End.one_apply] at h
        rw [LinearMap.add_apply, Module.End.one_apply]
        exact h.symm.trans (add_comm _ _)
      rw [e]
      refine one_add_Γ_mem_agreeSpan P hxS hx' ?_
      exact Γ_mem_agreeSpan P hxS ho.2 hx' hb.2 hyS
  have hS : agreeSpan P ((univ.erase o).erase (P.mate o)) ≤ F₂ ∙ rowW P := by
    unfold agreeSpan
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have hQo : Q.mate o = P.mate o := by
      by_contra h
      have h1 := hQ _ (mem_erase.mpr ⟨h, mem_erase.mpr ⟨Q.mate_ne o, mem_univ _⟩⟩)
      rw [mate_mate] at h1
      have h2 := congrArg P.mate h1
      rw [mate_mate] at h2
      exact h h2.symm
    have hQP : Q = P := by
      ext v
      by_cases hvo : v = o
      · rw [hvo, hQo]
      by_cases hvb : v = P.mate o
      · rw [hvb, mate_mate, ← hQo, mate_mate]
      exact hQ v (mem_erase.mpr ⟨hvb, mem_erase.mpr ⟨hvo, mem_univ _⟩⟩)
    rw [hQP]
    exact Submodule.mem_span_singleton_self _
  exact (hY _ (by simp) (by simp)).trans hS

end Star

section Weight

private theorem forall_apply_eq_zero_of_card_eq_zero {f : PerfectMatching V → F₂} {v w : V}
    (h : #{Q | f Q = 1 ∧ Q.mate v = w} = 0) (Q : PerfectMatching V) (hQ : Q.mate v = w) :
    f Q = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff] at h
  exact f2_eq_zero_of_ne_one' _ fun h1 ↦ h (mem_univ Q) ⟨h1, hQ⟩

private theorem card_filter_card_eq_zero_le_one {f : PerfectMatching V → F₂} (hf : f ∈ W V)
    (hf0 : f ≠ 0) (v : V) : #{w ∈ univ.erase v | #{Q | f Q = 1 ∧ Q.mate v = w} = 0} ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  rw [mem_filter, mem_erase] at hx hy
  by_contra hxy
  have hu : (⟨f, hf⟩ : W V) ∈ edgeStar s(v, x) ⊓ edgeStar s(v, y) :=
    Submodule.mem_inf.mpr ⟨
      mem_edgeStar_of_forall_apply_eq_zero hx.1.1.symm (forall_apply_eq_zero_of_card_eq_zero hx.2),
      mem_edgeStar_of_forall_apply_eq_zero hy.1.1.symm (forall_apply_eq_zero_of_card_eq_zero hy.2)⟩
  rw [edgeStar_inf_edgeStar_eq_bot hx.1.1.symm hy.1.1.symm hxy, Submodule.mem_bot] at hu
  exact hf0 (congrArg Subtype.val hu)

private theorem mul_le_card_apply_eq_one {n d : ℕ} (hV : Fintype.card V = 2 * (n + 1))
    (ih : ∀ A : Finset V, #A = 2 * n → ∀ {g : PerfectMatching A → F₂}, g ∈ W A → g ≠ 0 →
      d ≤ #{X | g X = 1})
    (hn : 1 ≤ n) {f : PerfectMatching V → F₂} (hf : f ∈ W V) (v : V) :
    (2 * n + 1 - #{w ∈ univ.erase v | #{Q | f Q = 1 ∧ Q.mate v = w} = 0}) * d ≤
      #{Q | f Q = 1} := by
  have hs : #(univ.erase v) = 2 * n + 1 := by
    rw [card_erase_of_mem (mem_univ v), card_univ, hV]
    omega
  have hsplit := card_filter_add_card_filter_not (s := univ.erase v)
    (fun w ↦ #{Q | f Q = 1 ∧ Q.mate v = w} = 0)
  rw [card_eq_sum_card_mate v]
  calc (2 * n + 1 - #{w ∈ univ.erase v | #{Q | f Q = 1 ∧ Q.mate v = w} = 0}) * d
      = #{w ∈ univ.erase v | ¬#{Q | f Q = 1 ∧ Q.mate v = w} = 0} * d := by
        rw [← hs, ← hsplit, Nat.add_sub_cancel_left]
    _ = ∑ w ∈ univ.erase v with ¬#{Q | f Q = 1 ∧ Q.mate v = w} = 0, d := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ w ∈ univ.erase v with ¬#{Q | f Q = 1 ∧ Q.mate v = w} = 0,
          #{Q | f Q = 1 ∧ Q.mate v = w} := by
        refine sum_le_sum fun w hw ↦ ?_
        obtain ⟨hw, ht⟩ := mem_filter.mp hw
        have hvw : v ≠ w := (ne_of_mem_erase hw).symm
        obtain ⟨R, hR⟩ := card_ne_zero.mp ht
        have hRv : R.mate v = w := (mem_filter.mp hR).2.2
        have hA : #({v, w} : Finset V)ᶜ = 2 * n := by
          rw [card_compl, card_pair hvw, hV]
          omega
        rw [card_filter_mate_eq R hRv] at ht ⊢
        refine ih _ hA (comp_glue_mem_W R _ _ (card_pos.mp (by omega)) hf) fun hg ↦ ht ?_
        rw [card_eq_zero, filter_eq_empty_iff]
        intro X _ h1
        have h0 : f (glue R _ (mate_mem_compl_pair hRv) X) = 0 := congrFun hg X
        rw [h0] at h1
        exact zero_ne_one h1
    _ ≤ ∑ w ∈ univ.erase v, #{Q | f Q = 1 ∧ Q.mate v = w} :=
        sum_le_sum_of_subset (filter_subset _ _)

private theorem two_pow_mul_factorial_eq {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n * n.factorial = 2 * n * (2 ^ (n - 1) * (n - 1).factorial) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
  ring

/-- Proposition 1 of `results/outside-applications-contra.md` §1.2 (organize-archive 8a04fbd),
lower bound, in function form. On `|V| = 2n` with `n ≥ 1`, every nonzero `f ∈ W V` takes the
value `1` on at least `2^(n-1) (n-1)!` matchings. Fix `v`. The weight splits over the edges `vw`
(`card_eq_sum_card_mate`), and each nonzero part is a weight of `C_(n-1)` on `V ∖ {v, w}`
(`card_filter_mate_eq`, `comp_glue_mem_W`, ham_pairings main 253909e). A zero part puts `f` in
`L_(vw)` (`mem_edgeStar_of_forall_apply_eq_zero`), so at most one part is zero
(`edgeStar_inf_edgeStar_eq_bot`), and `wt f ≥ (2n - 2) d_(n-1) = d_n`. -/
theorem le_card_apply_eq_one {n : ℕ} (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    {f : PerfectMatching V → F₂} (hf : f ∈ W V) (hf0 : f ≠ 0) :
    2 ^ (n - 1) * (n - 1).factorial ≤ #{Q | f Q = 1} := by
  induction n, hn using Nat.le_induction generalizing V with
  | base =>
    obtain ⟨Q, hQ⟩ : ∃ Q, f Q ≠ 0 := by
      by_contra! h
      exact hf0 (funext h)
    rw [Nat.sub_self, pow_zero, Nat.factorial_zero, mul_one]
    exact card_pos.mpr ⟨Q, mem_filter.mpr ⟨mem_univ _, f2_eq_one_of_ne_zero' _ hQ⟩⟩
  | succ n hn ih =>
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have h1 := mul_le_card_apply_eq_one hV
      (fun A hA g hg hg0 ↦ ih (by rw [Fintype.card_coe, hA]) hg hg0) hn hf v
    have h2 := card_filter_card_eq_zero_le_one hf hf0 v
    rw [Nat.add_sub_cancel, two_pow_mul_factorial_eq hn]
    exact (Nat.mul_le_mul_right _ (by omega)).trans h1

/-- Proposition 1 of `results/outside-applications-contra.md` §1.2 (organize-archive 8a04fbd),
lower bound: the fingerprint code `C_n = {(⟨u, φ(Q)⟩)_Q : u ∈ W V}` has minimum weight at least
`2^(n-1) (n-1)!` for `|V| = 2n` and `n ≥ 1` (`fpForm`, `rowW`, ham-spin c7b3809). -/
theorem le_card_fpForm_eq_one {n : ℕ} (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n) {u : W V}
    (hu : u ≠ 0) : 2 ^ (n - 1) * (n - 1).factorial ≤ #{Q | fpForm u (rowW Q) = 1} := by
  simp only [fpForm_rowW_right]
  exact le_card_apply_eq_one hV hn u.2 fun h ↦ hu (Submodule.coe_eq_zero.mp h)

/-- The rows are codewords of weight `2^(n-1) (n-1)!`: on `|V| = 2n` with `n ≥ 1`,
`⟨φ(P), φ(Q)⟩ = H[P, Q] = 1` (`fpForm_rowW`, ham-spin c7b3809) for exactly `2^(n-1) (n-1)!`
matchings `Q` (`card_ham_eq`, ham_pairings main 253909e). -/
theorem card_fpForm_rowW_eq_one {n : ℕ} (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    (P : PerfectMatching V) :
    #{Q | fpForm (rowW P) (rowW Q) = 1} = 2 ^ (n - 1) * (n - 1).factorial := by
  rw [← card_ham_eq (by omega) hV P]
  congr 1
  ext Q
  simp only [mem_filter, mem_univ, true_and, fpForm_rowW]
  exact (H_eq_one_iff P Q).trans (ham_comm P Q)

private theorem exists_forall_apply_eq_zero {n : ℕ} (hV : Fintype.card V = 2 * (n + 1))
    (hn : 1 ≤ n) {f : PerfectMatching V → F₂} (hf : f ∈ W V)
    (hle : #{Q | f Q = 1} ≤ 2 ^ n * n.factorial) (v : V) :
    ∃ w, v ≠ w ∧ ∀ Q : PerfectMatching V, Q.mate v = w → f Q = 0 := by
  have h1 := mul_le_card_apply_eq_one hV
    (fun A hA g hg hg0 ↦ le_card_apply_eq_one (by rw [Fintype.card_coe, hA]) hn hg hg0) hn hf v
  have hpos : 0 < 2 ^ (n - 1) * (n - 1).factorial := by positivity
  have h2 := Nat.le_of_mul_le_mul_right
    (h1.trans (hle.trans (two_pow_mul_factorial_eq hn).le)) hpos
  obtain ⟨w, hw⟩ := card_pos.mp (by omega :
    0 < #{w ∈ univ.erase v | #{Q | f Q = 1 ∧ Q.mate v = w} = 0})
  obtain ⟨hw, hz⟩ := mem_filter.mp hw
  exact ⟨w, (ne_of_mem_erase hw).symm, forall_apply_eq_zero_of_card_eq_zero hz⟩

/-- The equality case of Proposition 1 of `results/outside-applications-contra.md` §1.2
(organize-archive 8a04fbd). On `|V| = 2n` with `n ≥ 1`, a nonzero `u ∈ W V` whose codeword has
weight at most `2^(n-1) (n-1)!` is a row `φ(P)` (`rowW`, ham-spin c7b3809). For `n = 1`,
`dim W V = 1`. For `n ≥ 2`, every vertex `v` has an edge `v μ(v)` with `u ∈ L_(v μ(v))`, unique by
`edgeStar_inf_edgeStar_eq_bot`, so `μ` is a perfect matching `P` with
`u ∈ L_P ≤ ⟨φ(P)⟩` (`matchingStar_edgeSet_le_span_rowW`). -/
theorem exists_eq_rowW_of_card_fpForm_le {n : ℕ} (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n)
    {u : W V} (hu : u ≠ 0)
    (hle : #{Q | fpForm u (rowW Q) = 1} ≤ 2 ^ (n - 1) * (n - 1).factorial) :
    ∃ P, u = rowW P := by
  simp only [fpForm_rowW_right] at hle
  have hu' : (u : PerfectMatching V → F₂) ≠ 0 := fun h ↦ hu (Submodule.coe_eq_zero.mp h)
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q, (u : PerfectMatching V → F₂) Q ≠ 0 := by
    by_contra! h
    exact hu' (funext h)
  have hscalar : ∀ P : PerfectMatching V, u ∈ F₂ ∙ rowW P → u = rowW P := by
    intro P hP
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hP
    have hc1 : c = 1 := by
      refine f2_eq_one_of_ne_zero' c fun h0 ↦ hu ?_
      rw [← hc, h0, zero_smul]
    rw [← hc, hc1, one_smul]
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · have hn1 : n = 1 := by omega
    subst hn1
    refine ⟨Q₀, hscalar Q₀ (Submodule.mem_span_singleton.mpr ?_)⟩
    refine (finrank_eq_one_iff_of_nonzero' (rowW Q₀) (rowW_ne_zero hV le_rfl Q₀)).mp ?_ u
    rw [finrank_W_eq_of_card hV le_rfl]
    rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [Nat.add_sub_cancel] at hle
  have hex : ∀ v, ∃ w, v ≠ w ∧ u ∈ edgeStar s(v, w) := fun v ↦ by
    obtain ⟨w, hvw, hw⟩ := exists_forall_apply_eq_zero hV hm u.2 hle v
    exact ⟨w, hvw, mem_edgeStar_of_forall_apply_eq_zero hvw hw⟩
  choose μ hμ using hex
  have huniq : ∀ v w, v ≠ w → u ∈ edgeStar s(v, w) → w = μ v := by
    intro v w hvw hw
    by_contra h
    exact hu ((Submodule.eq_bot_iff _).mp (edgeStar_inf_edgeStar_eq_bot hvw (hμ v).1 h) u
      (Submodule.mem_inf.mpr ⟨hw, (hμ v).2⟩))
  have hinv : Function.Involutive μ := fun v ↦
    (huniq (μ v) v (hμ v).1.symm (by rw [Sym2.eq_swap]; exact (hμ v).2)).symm
  let P : PerfectMatching V := ⟨hinv.toPerm μ, hinv, fun v ↦ (hμ v).1.symm⟩
  have hP : u ∈ matchingStar P.toGraph.edgeSet := by
    rw [mem_matchingStar]
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, toGraph_adj] at he
      subst he
      exact (hμ a).2
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact ⟨P, hscalar P (matchingStar_edgeSet_le_span_rowW P hP)⟩

/-- Proposition 1 of `results/outside-applications-contra.md` §1.2 (organize-archive 8a04fbd),
equality case: on `|V| = 2n` with `n ≥ 1`, the codeword `c_u = (⟨u, φ(Q)⟩)_Q` of `u ∈ W V` has
weight exactly `2^(n-1) (n-1)!` iff `u = φ(P)` for some perfect matching `P` (`fpForm`, `rowW`,
ham-spin c7b3809). With `le_card_fpForm_eq_one`, the minimum words of `C_n` are exactly the
rows. -/
theorem card_fpForm_eq_one_eq_iff {n : ℕ} (hV : Fintype.card V = 2 * n) (hn : 1 ≤ n) (u : W V) :
    #{Q | fpForm u (rowW Q) = 1} = 2 ^ (n - 1) * (n - 1).factorial ↔ ∃ P, u = rowW P := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hu : u = 0
    · subst hu
      have h0 : #{Q | fpForm (0 : W V) (rowW Q) = 1} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro Q _ h1
        rw [map_zero, LinearMap.zero_apply] at h1
        exact absurd h1 zero_ne_one
      have hpos : 0 < 2 ^ (n - 1) * (n - 1).factorial := by positivity
      rw [h0] at h
      exact absurd h.symm hpos.ne'
    · exact exists_eq_rowW_of_card_fpForm_le hV hn hu h.le
  · rintro ⟨P, rfl⟩
    exact card_fpForm_rowW_eq_one hV hn P

end Weight

end Pairing.PerfectMatching
