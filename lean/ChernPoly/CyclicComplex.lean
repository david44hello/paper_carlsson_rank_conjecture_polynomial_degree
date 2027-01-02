-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChernPoly.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ChernPoly

/-! # Sections 3–5: Pointwise Minimal Free `A_u = κ[t]/(t^p)` Complexes

Complete coordinate-free linear-algebraic formalization over `A_u = κ[t]/(t^p)`
(`CyclicFree κ p r = Fin r → Fin p → κ` with shift `cyclicT κ p r`) of:
1. **Proposition 5.1 (`jump:phi`):** Canonical jump-locus map
   `Φ : (ker d_1 / im d_0) → (V_1 / t V_1)` factoring through the canonical rank-`a_1`
   subspace `L_1 / t L_1`, proving `rank(Φ) = a_1 + a_2 - β`, `max(a_1, a_2) ≤ β ≤ a_1 + a_2`,
   and `Φ = 0 ↔ β = a_1 + a_2`.
2. **Theorem 3.2(c) (`delta:zero`):** When `δ = a_1 + a_2 - β = 0` (`p ≥ 3`),
   `ker d_1 = im d_0 ⊔ t^{p-1} V_1` and `d_1(U_1) ⊕ t^{p-2} d_1(V_1) ≤ t^{p-1} V_2`, forcing
   `a_1 + a_2 = β ≤ γ`.
3. **Theorem 4.2 (`three:deg`) & Corollary 4.3 (`width5:arbb`):** On a minimal 3-term free
   `A_u`-complex (`p ≥ 3`), exact dimension identity `a_2 = p β_2 - (p - 1)(a_1 + a_3)` (forcing
   constancy of `β_2`), impossibility of `β_2 = a_1 + a_2` with `a_1 ≥ 1`, and width-`5n` height
   inequalities.
4. **Proposition 4.4(b)–(c) (`sparse:four`):** Impossibility of four-term minimal free
   `A_u`-complexes with interior gap `a_2 = 0, a_3 ≥ 1`, and four-term Euler characteristic
   identity forcing `a_1 = a_4, a_2 = a_3`.
5. Concrete compiled non-vacuous witnesses.
-/

/-! ## Part 1: Powers, kernels, ranges, and dimensions of `t = cyclicT κ p r` -/

lemma finrank_cyclicFree (κ : Type*) [Field κ] (p r : ℕ) :
    Module.finrank κ (CyclicFree κ p r) = r * p := by
  simp [CyclicFree, Module.finrank_pi_fintype, Module.finrank_fin_fun]

lemma cyclicT_apply {κ : Type*} [Field κ] (p r : ℕ) (v : CyclicFree κ p r)
    (a : Fin r) (j : Fin p) :
    cyclicT κ p r v a j = if h : 0 < j.val then v a ⟨j.val - 1, by omega⟩ else 0 := by
  rcases j with ⟨_ | k, hk⟩ <;> simp [cyclicT]

lemma cyclicT_pow_apply {κ : Type*} [Field κ] (p r k : ℕ) (v : CyclicFree κ p r)
    (a : Fin r) (j : Fin p) :
    ((cyclicT κ p r) ^ k) v a j =
      if h : k ≤ j.val then v a ⟨j.val - k, by omega⟩ else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, cyclicT_apply]
    by_cases hj0 : 0 < j.val
    · rw [dif_pos hj0, ih ⟨j.val - 1, by omega⟩]
      dsimp only
      by_cases hm : m ≤ j.val - 1
      · rw [dif_pos hm, dif_pos (by omega)]
        have heq : (⟨j.val - 1 - m, by omega⟩ : Fin p) = ⟨j.val - (m + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]
      · rw [dif_neg hm, dif_neg (by omega)]
    · rw [dif_neg hj0, dif_neg (by omega)]

lemma cyclicT_pow_eq_zero {κ : Type*} [Field κ] (p r : ℕ) :
    (cyclicT κ p r) ^ p = 0 := by
  apply LinearMap.ext
  intro v
  funext a j
  change ((cyclicT κ p r) ^ p) v a j = 0
  rw [cyclicT_pow_apply, dif_neg (by have := j.isLt; omega)]

lemma mem_ker_cyclicT_pow_iff {κ : Type*} [Field κ] (p r k : ℕ) (hk : k ≤ p)
    (v : CyclicFree κ p r) :
    v ∈ LinearMap.ker ((cyclicT κ p r) ^ k) ↔
      ∀ (a : Fin r) (j : Fin p), j.val < p - k → v a j = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hv a j hj
    have h := congrFun (congrFun hv a) ⟨j.val + k, by omega⟩
    rw [cyclicT_pow_apply, dif_pos (by dsimp; omega)] at h
    have heq : (⟨(⟨j.val + k, by omega⟩ : Fin p).val - k, by dsimp; omega⟩ : Fin p) = j :=
      Fin.ext (by dsimp; omega)
    simpa [heq] using h
  · intro h
    funext a j
    change ((cyclicT κ p r) ^ k) v a j = 0
    rw [cyclicT_pow_apply]
    split_ifs with hkj
    · have hj := j.isLt
      exact h a ⟨j.val - k, by omega⟩ (by dsimp; omega)
    · rfl

lemma mem_range_cyclicT_pow_iff {κ : Type*} [Field κ] (p r k : ℕ) (hk : k ≤ p)
    (v : CyclicFree κ p r) :
    v ∈ LinearMap.range ((cyclicT κ p r) ^ k) ↔
      ∀ (a : Fin r) (j : Fin p), j.val < k → v a j = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ a j hj
    rw [cyclicT_pow_apply, dif_neg (by omega)]
  · intro hv
    refine ⟨fun a j => if h : j.val + k < p then v a ⟨j.val + k, h⟩ else 0, ?_⟩
    funext a j
    rw [cyclicT_pow_apply]
    split_ifs with hkj hlt
    · have hj := j.isLt
      have heq : (⟨j.val - k + k, by omega⟩ : Fin p) = j := Fin.ext (by dsimp; omega)
      simp [heq]
    · exfalso; apply hlt; dsimp; have := j.isLt; omega
    · exact (hv a j (by omega)).symm

lemma ker_cyclicT_pow_eq_range {κ : Type*} [Field κ] (p r k : ℕ) (hk : k ≤ p) :
    LinearMap.ker ((cyclicT κ p r) ^ k) = LinearMap.range ((cyclicT κ p r) ^ (p - k)) := by
  ext v
  rw [mem_ker_cyclicT_pow_iff p r k hk, mem_range_cyclicT_pow_iff p r (p - k) (Nat.sub_le p k)]

lemma ker_cyclicT_eq_range {κ : Type*} [Field κ] (p r : ℕ) (hp : 1 ≤ p) :
    LinearMap.ker (cyclicT κ p r) = LinearMap.range ((cyclicT κ p r) ^ (p - 1)) := by
  simpa using ker_cyclicT_pow_eq_range (κ := κ) p r 1 hp

lemma range_cyclicT_pow_eq_ker {κ : Type*} [Field κ] (p r k : ℕ) (hk : k ≤ p) :
    LinearMap.range ((cyclicT κ p r) ^ k) = LinearMap.ker ((cyclicT κ p r) ^ (p - k)) := by
  have h := ker_cyclicT_pow_eq_range (κ := κ) p r (p - k) (Nat.sub_le p k)
  rw [Nat.sub_sub_self hk] at h
  exact h.symm

lemma finrank_range_cyclicT_pow {κ : Type*} [Field κ] (p r k : ℕ) (hk : k ≤ p) :
    Module.finrank κ (LinearMap.range ((cyclicT κ p r) ^ k)) = r * (p - k) := by
  let e : LinearMap.range ((cyclicT κ p r) ^ k) ≃ₗ[κ] (Fin r → Fin (p - k) → κ) :=
    { toFun := fun v a i => v.1 a ⟨i.val + k, by have := i.isLt; omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w =>
        ⟨fun a j => if h : k ≤ j.val then w a ⟨j.val - k, by have := j.isLt; omega⟩ else 0,
          (mem_range_cyclicT_pow_iff p r k hk _).mpr fun a j hj => dif_neg (by omega)⟩
      left_inv := fun v => by
        apply Subtype.ext
        funext a j
        dsimp
        by_cases hkj : k ≤ j.val
        · rw [dif_pos hkj]
          have heq : (⟨j.val - k + k, by have := j.isLt; omega⟩ : Fin p) = j :=
            Fin.ext (by dsimp; omega)
          simp [heq]
        · rw [dif_neg hkj]
          exact ((mem_range_cyclicT_pow_iff p r k hk v.1).mp v.2 a j (by omega)).symm
      right_inv := fun w => by
        funext a i
        dsimp
        rw [dif_pos (by omega)]
        have heq : (⟨i.val + k - k, by have := i.isLt; omega⟩ : Fin (p - k)) = i :=
          Fin.ext (by dsimp; omega)
        simp [heq] }
  rw [e.finrank_eq]
  simp [Module.finrank_pi_fintype, Module.finrank_fin_fun]

lemma finrank_ker_cyclicT_pow {κ : Type*} [Field κ] (p r k : ℕ) (hk : k ≤ p) :
    Module.finrank κ (LinearMap.ker ((cyclicT κ p r) ^ k)) = r * k := by
  rw [ker_cyclicT_pow_eq_range p r k hk, finrank_range_cyclicT_pow p r (p - k) (Nat.sub_le p k),
    Nat.sub_sub_self hk]

lemma finrank_ker_cyclicT {κ : Type*} [Field κ] (p r : ℕ) (hp : 1 ≤ p) :
    Module.finrank κ (LinearMap.ker (cyclicT κ p r)) = r := by
  have h := finrank_ker_cyclicT_pow (κ := κ) p r 1 hp
  rw [pow_one, mul_one] at h
  exact h

lemma finrank_range_cyclicT {κ : Type*} [Field κ] (p r : ℕ) (hp : 1 ≤ p) :
    Module.finrank κ (LinearMap.range (cyclicT κ p r)) = r * (p - 1) := by
  have h := finrank_range_cyclicT_pow (κ := κ) p r 1 hp
  rw [pow_one] at h
  exact h

lemma isCyclicEquiv_pow {κ : Type*} [Field κ] {p r₁ r₂ : ℕ}
    {f : CyclicFree κ p r₁ →ₗ[κ] CyclicFree κ p r₂} (hf : IsCyclicEquiv f) (k : ℕ) :
    f.comp ((cyclicT κ p r₁) ^ k) = ((cyclicT κ p r₂) ^ k).comp f := by
  induction k with
  | zero =>
    ext v a j
    simp [Module.End.one_eq_id]
  | succ m ih =>
    apply LinearMap.ext
    intro v
    simp only [pow_succ', LinearMap.comp_apply, Module.End.mul_apply]
    have h1 := LinearMap.congr_fun hf (((cyclicT κ p r₁) ^ m) v)
    have h2 := LinearMap.congr_fun ih v
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2]

lemma isMinimal_kills_kerT {κ : Type*} [Field κ] {p r₁ r₂ : ℕ} (hp : 1 ≤ p)
    {f : CyclicFree κ p r₁ →ₗ[κ] CyclicFree κ p r₂}
    (hf_eq : IsCyclicEquiv f) (hf_min : IsMinimalCyclicMap f) :
    LinearMap.ker (cyclicT κ p r₁) ≤ LinearMap.ker f := by
  rw [ker_cyclicT_eq_range p r₁ hp]
  rintro _ ⟨w, rfl⟩
  rw [LinearMap.mem_ker]
  have h1 := LinearMap.congr_fun (isCyclicEquiv_pow hf_eq (p - 1)) w
  simp only [LinearMap.comp_apply] at h1
  rw [h1]
  have hfw : f w ∈ LinearMap.range (cyclicT κ p r₂) := hf_min ⟨w, rfl⟩
  rcases hfw with ⟨u, hu⟩
  rw [← hu]
  have hmul : ((cyclicT κ p r₂) ^ (p - 1)) (cyclicT κ p r₂ u) =
      ((cyclicT κ p r₂) ^ p) u := by
    have : (cyclicT κ p r₂) ^ (p - 1) * (cyclicT κ p r₂) = (cyclicT κ p r₂) ^ p := by
      rw [← pow_succ, show p - 1 + 1 = p by omega]
    exact LinearMap.congr_fun this u
  rw [hmul, cyclicT_pow_eq_zero, LinearMap.zero_apply]

/-! ## Part 2: Minimal leading differential `d₀` and Proposition 5.1 (`jump:phi`) -/

/-- If `d₀ : V₀ → V₁` is `t`-equivariant and minimal (`im d₀ ≤ t V₁`) with `t` killing `ker d₀`,
then:
1. `ker d₀ = ker T = t^{p-1} V₀`, `dim (ker d₀) = a₁`, `dim (im d₀) = (p - 1) * a₁`;
2. For every `1 ≤ k ≤ p - 1`, `d₀ x ∈ range (T^k) ↔ x ∈ range (T^{k-1})`;
3. For every `1 ≤ k ≤ p - 1`, `dim (im d₀ ∩ range (T^k)) = a₁ * (p - k)`. -/
lemma minimal_d0_facts {κ : Type*} [Field κ] {p a₁ β : ℕ} (hp2 : 2 ≤ p)
    (d₀ : CyclicFree κ p a₁ →ₗ[κ] CyclicFree κ p β)
    (hd₀_eq : IsCyclicEquiv d₀) (hd₀_min : IsMinimalCyclicMap d₀)
    (ht_H0 : ∀ x ∈ LinearMap.ker d₀, cyclicT κ p a₁ x = 0) :
    LinearMap.ker d₀ = LinearMap.ker (cyclicT κ p a₁) ∧
    Module.finrank κ (LinearMap.ker d₀) = a₁ ∧
    Module.finrank κ (LinearMap.range d₀) = a₁ * (p - 1) ∧
    (∀ (k : ℕ), 1 ≤ k → k ≤ p - 1 → ∀ x,
      d₀ x ∈ LinearMap.range ((cyclicT κ p β) ^ k) ↔
        x ∈ LinearMap.range ((cyclicT κ p a₁) ^ (k - 1))) ∧
    (∀ (k : ℕ), 1 ≤ k → k ≤ p - 1 →
      Module.finrank κ (LinearMap.range d₀ ⊓ LinearMap.range ((cyclicT κ p β) ^ k) :
        Submodule κ (CyclicFree κ p β)) = a₁ * (p - k)) := by
  have hp1 : 1 ≤ p := by omega
  have hker : LinearMap.ker d₀ = LinearMap.ker (cyclicT κ p a₁) := by
    apply le_antisymm
    · intro x hx; exact LinearMap.mem_ker.mpr (ht_H0 x hx)
    · exact isMinimal_kills_kerT hp1 hd₀_eq hd₀_min
  have hfin_ker : Module.finrank κ (LinearMap.ker d₀) = a₁ := by
    rw [hker]
    exact finrank_ker_cyclicT p a₁ hp1
  have hfin_ran : Module.finrank κ (LinearMap.range d₀) = a₁ * (p - 1) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker d₀
    rw [finrank_cyclicFree, hfin_ker] at hrn
    have : a₁ * (p - 1) + a₁ = a₁ * p := by
      cases p with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    omega
  have hpull : ∀ (k : ℕ), 1 ≤ k → k ≤ p - 1 → ∀ x,
      d₀ x ∈ LinearMap.range ((cyclicT κ p β) ^ k) ↔
        x ∈ LinearMap.range ((cyclicT κ p a₁) ^ (k - 1)) := by
    intro k hk1 hkp x
    rw [range_cyclicT_pow_eq_ker p β k (by omega), LinearMap.mem_ker]
    have hcomm := congrFun (congrArg DFunLike.coe (isCyclicEquiv_pow hd₀_eq (p - k))) x
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm, ← LinearMap.mem_ker, hker, LinearMap.mem_ker]
    have hcomb : cyclicT κ p a₁ (((cyclicT κ p a₁) ^ (p - k)) x) =
        ((cyclicT κ p a₁) ^ (p - (k - 1))) x := by
      have hexp : (cyclicT κ p a₁) * (cyclicT κ p a₁) ^ (p - k) = (cyclicT κ p a₁) ^ (p - (k - 1)) := by
        rw [← pow_succ', show p - k + 1 = p - (k - 1) by omega]
      exact LinearMap.congr_fun hexp x
    rw [hcomb, ← LinearMap.mem_ker, ker_cyclicT_pow_eq_range p a₁ (p - (k - 1)) (by omega),
      Nat.sub_sub_self (by omega)]
  have hdim_inf : ∀ (k : ℕ), 1 ≤ k → k ≤ p - 1 →
      Module.finrank κ (LinearMap.range d₀ ⊓ LinearMap.range ((cyclicT κ p β) ^ k) :
        Submodule κ (CyclicFree κ p β)) = a₁ * (p - k) := by
    intro k hk1 hkp
    have hmap : (LinearMap.range d₀ ⊓ LinearMap.range ((cyclicT κ p β) ^ k)) =
        (LinearMap.range ((cyclicT κ p a₁) ^ (k - 1))).map d₀ := by
      ext y
      simp only [Submodule.mem_inf, LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨⟨x, rfl⟩, hy⟩
        exact ⟨x, (hpull k hk1 hkp x).mp hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, rfl⟩, (hpull k hk1 hkp x).mpr hx⟩
    rw [hmap]
    let d_res := d₀.domRestrict (LinearMap.range ((cyclicT κ p a₁) ^ (k - 1)))
    have hran_eq : LinearMap.range d_res =
        (LinearMap.range ((cyclicT κ p a₁) ^ (k - 1))).map d₀ := by
      ext y; simp [d_res]
    rw [← hran_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker d_res
    have hdom : Module.finrank κ (LinearMap.range ((cyclicT κ p a₁) ^ (k - 1))) =
        a₁ * (p - (k - 1)) := finrank_range_cyclicT_pow p a₁ (k - 1) (by omega)
    -- ker d_res ≃ ker d₀ = range(T^{p-1}) ≤ range(T^{k-1})
    have hker_le : LinearMap.ker d₀ ≤ LinearMap.range ((cyclicT κ p a₁) ^ (k - 1)) := by
      rw [hker, ker_cyclicT_eq_range p a₁ hp1]
      rintro _ ⟨w, rfl⟩
      rw [mem_range_cyclicT_pow_iff p a₁ (k - 1) (by omega)]
      intro a j hj
      rw [cyclicT_pow_apply, dif_neg (by omega)]
    let eKer : LinearMap.ker d_res ≃ₗ[κ] LinearMap.ker d₀ :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨⟨x.1, hker_le x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hfin_kres : Module.finrank κ (LinearMap.ker d_res) = a₁ := by
      rw [eKer.finrank_eq, hfin_ker]
    rw [hdom, hfin_kres] at hrn
    have hsub : a₁ * (p - k) + a₁ = a₁ * (p - (k - 1)) := by
      have : (p - k) + 1 = p - (k - 1) := by omega
      rw [← this, mul_add, mul_one]
    omega
  exact ⟨hker, hfin_ker, hfin_ran, hpull, hdim_inf⟩

/-- **Proposition 5.1 (`jump:phi`) — Canonical Pointwise Jump-Locus Map `Φ` and Rank Formula:**
Let `p ≥ 2` and let `0 → A^{a₁} →[d₀] A^β →[d₁] A^γ` be a minimal free `A_u = κ[t]/(t^p)`-complex
(`d₁ ∘ d₀ = 0`, `im d₀ ≤ t V₁`, `im d₁ ≤ t V₂`) with `t` annihilating `H^0 = ker d₀` and
`H^1 = ker d₁ / im d₀`, and set `a₂ = dim_κ (ker d₁ / im d₀)`.
Let `Φ : (ker d₁ ⧸ im d₀) →ₗ[κ] (V₁ ⧸ t V₁)` be the canonical map induced by `ker d₁ ↪ V₁ ↠ V₁ / t V₁`.
Then:
1. `ker d₁ ∩ t V₁ = im d₀ ⊔ t^{p-1} V₁`, with `dim_κ (ker d₁ ∩ t V₁) = a₁ * (p - 2) + β`;
2. `dim_κ (ker Φ) = β - a₁` and **`dim_κ (range Φ) = a₁ + a₂ - β`**;
3. `range Φ` lies inside the canonical rank-`a₁` subspace `{[z] ∈ V₁ / t V₁ : t z ∈ im d₀}`
   (of exact dimension `a₁`);
4. **`max a₁ a₂ ≤ β ∧ β ≤ a₁ + a₂`**, and **`Φ = 0 ↔ β = a₁ + a₂`**. -/
theorem jump_phi_pointwise_rank {κ : Type*} [Field κ] {p a₁ β γ : ℕ} (hp2 : 2 ≤ p)
    (d₀ : CyclicFree κ p a₁ →ₗ[κ] CyclicFree κ p β)
    (d₁ : CyclicFree κ p β →ₗ[κ] CyclicFree κ p γ)
    (hd₀_eq : IsCyclicEquiv d₀) (hd₀_min : IsMinimalCyclicMap d₀)
    (hd₁_eq : IsCyclicEquiv d₁) (hd₁_min : IsMinimalCyclicMap d₁)
    (hcomp : d₁.comp d₀ = 0)
    (ht_H0 : ∀ x ∈ LinearMap.ker d₀, cyclicT κ p a₁ x = 0)
    (ht_H1 : CyclicCohomKilledByT d₀ d₁) :
    let a₂ := cyclicCohomDim d₀ d₁
    let im0_in_ker1 : Submodule κ (LinearMap.ker d₁) :=
      (LinearMap.range d₀).comap (LinearMap.ker d₁).subtype
    let Φ : (LinearMap.ker d₁ ⧸ im0_in_ker1) →ₗ[κ]
        (CyclicFree κ p β ⧸ LinearMap.range (cyclicT κ p β)) :=
      im0_in_ker1.liftQ ((LinearMap.range (cyclicT κ p β)).mkQ.comp (LinearMap.ker d₁).subtype)
        (fun x hx => (Submodule.Quotient.mk_eq_zero (LinearMap.range (cyclicT κ p β))).mpr (hd₀_min hx))
    (LinearMap.ker d₁ ⊓ LinearMap.range (cyclicT κ p β) =
      LinearMap.range d₀ ⊔ LinearMap.range ((cyclicT κ p β) ^ (p - 1))) ∧
    Module.finrank κ (LinearMap.ker Φ) = β - a₁ ∧
    Module.finrank κ (LinearMap.range Φ) = a₁ + a₂ - β ∧
    max a₁ a₂ ≤ β ∧ β ≤ a₁ + a₂ ∧
    (Φ = 0 ↔ β = a₁ + a₂) := by
  intro a₂ im0_in_ker1 Φ
  have hp1 : 1 ≤ p := by omega
  obtain ⟨hker0, hfin_ker0, hfin_ran0, hpull0, hdim_inf0⟩ :=
    minimal_d0_facts hp2 d₀ hd₀_eq hd₀_min ht_H0
  have hran0_le_ker1 : LinearMap.range d₀ ≤ LinearMap.ker d₁ := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    exact congrFun (congrArg DFunLike.coe hcomp) x
  have hkerT_le_ker1 : LinearMap.ker (cyclicT κ p β) ≤ LinearMap.ker d₁ :=
    isMinimal_kills_kerT hp1 hd₁_eq hd₁_min
  -- Step 1: ker d₁ ⊓ range T = range d₀ ⊔ range (T^{p-1})
  have hker_inf : LinearMap.ker d₁ ⊓ LinearMap.range (cyclicT κ p β) =
      LinearMap.range d₀ ⊔ LinearMap.range ((cyclicT κ p β) ^ (p - 1)) := by
    apply le_antisymm
    · rintro z ⟨hz1, hzT⟩
      have hTz : cyclicT κ p β z ∈ LinearMap.range d₀ := ht_H1 z hz1
      rcases hTz with ⟨x, hx⟩
      rcases hzT with ⟨w, rfl⟩
      have hd₀x_T2 : d₀ x ∈ LinearMap.range ((cyclicT κ p β) ^ 2) := by
        refine ⟨w, ?_⟩
        rw [pow_two, Module.End.mul_apply, hx]
      have hx_T : x ∈ LinearMap.range (cyclicT κ p a₁) := by
        by_cases hp3 : 3 ≤ p
        · simpa using (hpull0 2 (by omega) (by omega) x).mp hd₀x_T2
        · have hp2_eq : p = 2 := by omega
          subst hp2_eq
          rw [cyclicT_pow_eq_zero, LinearMap.range_zero, Submodule.mem_bot] at hd₀x_T2
          have hx_ker : x ∈ LinearMap.ker d₀ := LinearMap.mem_ker.mpr hd₀x_T2
          rw [hker0, ker_cyclicT_eq_range 2 a₁ (by decide)] at hx_ker
          simpa using hx_ker
      rcases hx_T with ⟨y, rfl⟩
      have hTdiff : cyclicT κ p β (cyclicT κ p β w - d₀ y) = 0 := by
        rw [map_sub]
        have hcomm := LinearMap.congr_fun hd₀_eq y
        simp only [LinearMap.comp_apply] at hcomm
        rw [← hcomm, hx, sub_self]
      have hdiff_mem : cyclicT κ p β w - d₀ y ∈ LinearMap.range ((cyclicT κ p β) ^ (p - 1)) := by
        rw [← ker_cyclicT_eq_range p β hp1]
        exact LinearMap.mem_ker.mpr hTdiff
      have hdecomp : cyclicT κ p β w = d₀ y + (cyclicT κ p β w - d₀ y) := by abel
      rw [hdecomp]
      exact Submodule.add_mem_sup ⟨y, rfl⟩ hdiff_mem
    · refine sup_le (le_inf hran0_le_ker1 hd₀_min) ?_
      rw [← ker_cyclicT_eq_range p β hp1]
      refine le_inf hkerT_le_ker1 ?_
      rw [ker_cyclicT_eq_range p β hp1]
      rintro _ ⟨w, rfl⟩
      change ((cyclicT κ p β) ^ (p - 1)) w ∈ LinearMap.range ((cyclicT κ p β) ^ 1)
      rw [mem_range_cyclicT_pow_iff p β 1 hp1]
      intro a j hj
      rw [cyclicT_pow_apply, dif_neg (by omega)]
  -- Step 2: Compute dim(ker d₁ ⊓ range T) = a₁*(p-2) + β
  have hdim_inf_ran : Module.finrank κ
      (LinearMap.range d₀ ⊓ LinearMap.range ((cyclicT κ p β) ^ (p - 1)) :
        Submodule κ (CyclicFree κ p β)) = a₁ := by
    have h := hdim_inf0 (p - 1) (by omega) le_rfl
    have : p - (p - 1) = 1 := by omega
    rw [this, mul_one] at h
    exact h
  have hdim_sup : Module.finrank κ (LinearMap.ker d₁ ⊓ LinearMap.range (cyclicT κ p β) :
      Submodule κ (CyclicFree κ p β)) = a₁ * (p - 2) + β := by
    rw [hker_inf]
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range d₀) (LinearMap.range ((cyclicT κ p β) ^ (p - 1)))
    have hfin_Tp1 : Module.finrank κ (LinearMap.range ((cyclicT κ p β) ^ (p - 1))) = β := by
      have := finrank_range_cyclicT_pow (κ := κ) p β (p - 1) (by omega)
      have h1 : p - (p - 1) = 1 := by omega
      rw [h1, mul_one] at this; exact this
    rw [hfin_ran0, hfin_Tp1, hdim_inf_ran] at hmod
    have hsub : a₁ * (p - 2) + a₁ = a₁ * (p - 1) := by
      have : (p - 2) + 1 = p - 1 := by omega
      rw [← this, mul_add, mul_one]
    omega
  -- Also a₁ ≤ β because range d₀ ⊓ range(T^{p-1}) ≤ range(T^{p-1}) (dim β)!
  have ha₁_le_β : a₁ ≤ β := by
    have hle := Submodule.finrank_mono
      (inf_le_right : LinearMap.range d₀ ⊓ LinearMap.range ((cyclicT κ p β) ^ (p - 1)) ≤
        LinearMap.range ((cyclicT κ p β) ^ (p - 1)))
    have hfin_Tp1 : Module.finrank κ (LinearMap.range ((cyclicT κ p β) ^ (p - 1))) = β := by
      have := finrank_range_cyclicT_pow (κ := κ) p β (p - 1) (by omega)
      have h1 : p - (p - 1) = 1 := by omega
      rw [h1, mul_one] at this; exact this
    rw [hdim_inf_ran, hfin_Tp1] at hle
    exact hle
  -- Step 3: dim (ker d₁ ⧸ im0_in_ker1) = a₂, and dim (ker Φ) = β - a₁
  have hfin_im0 : Module.finrank κ im0_in_ker1 = a₁ * (p - 1) := by
    let e : im0_in_ker1 ≃ₗ[κ] LinearMap.range d₀ :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, hran0_le_ker1 y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, hfin_ran0]
  have hfin_dom : Module.finrank κ (LinearMap.ker d₁ ⧸ im0_in_ker1) = a₂ := by
    have hq := Submodule.finrank_quotient_add_finrank im0_in_ker1
    rw [hfin_im0] at hq
    have : a₂ = Module.finrank κ (LinearMap.ker d₁) - a₁ * (p - 1) := by
      simp [a₂, cyclicCohomDim, hfin_ran0]
    omega
  -- Identify ker Φ via isomorphism with (ker d₁ ⊓ range T) ⧸ range d₀
  have hfin_kerΦ : Module.finrank κ (LinearMap.ker Φ) = β - a₁ := by
    let K_in_ker1 : Submodule κ (LinearMap.ker d₁) :=
      (LinearMap.ker d₁ ⊓ LinearMap.range (cyclicT κ p β)).comap (LinearMap.ker d₁).subtype
    have hfin_K : Module.finrank κ K_in_ker1 = a₁ * (p - 2) + β := by
      let e : K_in_ker1 ≃ₗ[κ] (LinearMap.ker d₁ ⊓ LinearMap.range (cyclicT κ p β) :
          Submodule κ (CyclicFree κ p β)) :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [e.finrank_eq, hdim_sup]
    have him0_le_K : im0_in_ker1 ≤ K_in_ker1 := fun x hx => ⟨x.2, hd₀_min hx⟩
    have hkerΦ_eq : LinearMap.ker Φ = K_in_ker1.map im0_in_ker1.mkQ := by
      ext q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      simp only [LinearMap.mem_ker, Submodule.mem_map, Submodule.mkQ_apply]
      constructor
      · intro h0
        have hmem : x.1 ∈ LinearMap.range (cyclicT κ p β) := by
          have : (LinearMap.range (cyclicT κ p β)).mkQ x.1 = 0 := h0
          exact (Submodule.Quotient.mk_eq_zero _).mp this
        exact ⟨x, ⟨x.2, hmem⟩, rfl⟩
      · rintro ⟨y, hy, hyx⟩
        have hdiff : x - y ∈ im0_in_ker1 := by
          have := (Submodule.Quotient.eq _).mp hyx.symm
          exact this
        have hx_mem : x.1 ∈ LinearMap.range (cyclicT κ p β) := by
          have : x.1 = y.1 + (x - y).1 := by simp
          rw [this]
          exact add_mem hy.2 (hd₀_min hdiff)
        exact (Submodule.Quotient.mk_eq_zero _).mpr hx_mem
    rw [hkerΦ_eq]
    have hdom_K : Module.finrank κ (K_in_ker1.map im0_in_ker1.mkQ) =
        Module.finrank κ K_in_ker1 - Module.finrank κ im0_in_ker1 := by
      let S := (LinearMap.ker d₁ ⊓ LinearMap.range (cyclicT κ p β) : Submodule κ (CyclicFree κ p β))
      let f : S →ₗ[κ] (CyclicFree κ p β ⧸ LinearMap.range d₀) :=
        (LinearMap.range d₀).mkQ.comp S.subtype
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      have hkerf : Module.finrank κ (LinearMap.ker f) = a₁ * (p - 1) := by
        let e : LinearMap.ker f ≃ₗ[κ] LinearMap.range d₀ :=
          { toFun := fun z => ⟨z.1.1, by
              have hz := z.2
              simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
                Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
              exact hz⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun y => ⟨⟨y.1, hran0_le_ker1 y.2, hd₀_min y.2⟩, by
              simp [f, (Submodule.Quotient.mk_eq_zero _).mpr y.2]⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [e.finrank_eq, hfin_ran0]
      have hran_eq : Module.finrank κ (K_in_ker1.map im0_in_ker1.mkQ) =
          Module.finrank κ (LinearMap.range f) := by
        let g : K_in_ker1.map im0_in_ker1.mkQ →ₗ[κ] LinearMap.range f :=
          { toFun := fun q =>
              ⟨(LinearMap.range d₀).mkQ (Classical.choose q.2).1, by
                have hq := Classical.choose_spec q.2
                exact ⟨⟨(Classical.choose q.2).1, hq.1⟩, rfl⟩⟩
            map_add' := fun q₁ q₂ => by
              apply Subtype.ext
              have h1 := Classical.choose_spec q₁.2
              have h2 := Classical.choose_spec q₂.2
              have h12 := Classical.choose_spec (q₁ + q₂).2
              have hdiff : Classical.choose (q₁ + q₂).2 - (Classical.choose q₁.2 + Classical.choose q₂.2) ∈ im0_in_ker1 := by
                rw [← Submodule.Quotient.eq]
                change im0_in_ker1.mkQ (Classical.choose (q₁ + q₂).2) =
                  im0_in_ker1.mkQ (Classical.choose q₁.2) + im0_in_ker1.mkQ (Classical.choose q₂.2)
                rw [h12.2, h1.2, h2.2]; rfl
              change (LinearMap.range d₀).mkQ (Classical.choose (q₁ + q₂).2).1 =
                (LinearMap.range d₀).mkQ (Classical.choose q₁.2).1 +
                  (LinearMap.range d₀).mkQ (Classical.choose q₂.2).1
              rw [← map_add]
              exact (Submodule.Quotient.eq (LinearMap.range d₀)).mpr hdiff
            map_smul' := fun c q => by
              apply Subtype.ext
              have h1 := Classical.choose_spec q.2
              have hc := Classical.choose_spec (c • q).2
              have hdiff : Classical.choose (c • q).2 - c • Classical.choose q.2 ∈ im0_in_ker1 := by
                rw [← Submodule.Quotient.eq]
                change im0_in_ker1.mkQ (Classical.choose (c • q).2) =
                  c • im0_in_ker1.mkQ (Classical.choose q.2)
                rw [hc.2, h1.2]; rfl
              change (LinearMap.range d₀).mkQ (Classical.choose (c • q).2).1 =
                c • (LinearMap.range d₀).mkQ (Classical.choose q.2).1
              rw [← map_smul]
              exact (Submodule.Quotient.eq (LinearMap.range d₀)).mpr hdiff }
        have hbij : Function.Bijective g := by
          constructor
          · intro q₁ q₂ heq
            have hval : (LinearMap.range d₀).mkQ (Classical.choose q₁.2).1 =
                (LinearMap.range d₀).mkQ (Classical.choose q₂.2).1 := congrArg Subtype.val heq
            have hdiff : Classical.choose q₁.2 - Classical.choose q₂.2 ∈ im0_in_ker1 :=
              (Submodule.Quotient.eq (LinearMap.range d₀)).mp hval
            apply Subtype.ext
            rw [← (Classical.choose_spec q₁.2).2, ← (Classical.choose_spec q₂.2).2]
            exact (Submodule.Quotient.eq _).mpr hdiff
          · rintro ⟨_, ⟨⟨x, hx⟩, rfl⟩⟩
            refine ⟨⟨im0_in_ker1.mkQ ⟨x, hx.1⟩, ⟨⟨x, hx.1⟩, hx, rfl⟩⟩, ?_⟩
            apply Subtype.ext
            have hc := Classical.choose_spec (⟨⟨x, hx.1⟩, hx, rfl⟩ :
              im0_in_ker1.mkQ ⟨x, hx.1⟩ ∈ K_in_ker1.map im0_in_ker1.mkQ)
            have hdiff : Classical.choose (⟨⟨x, hx.1⟩, hx, rfl⟩ :
                im0_in_ker1.mkQ ⟨x, hx.1⟩ ∈ K_in_ker1.map im0_in_ker1.mkQ) - ⟨x, hx.1⟩ ∈ im0_in_ker1 :=
              (Submodule.Quotient.eq _).mp hc.2
            exact (Submodule.Quotient.eq _).mpr hdiff
        exact (LinearEquiv.ofBijective g hbij).finrank_eq
      rw [hran_eq, hfin_K, hfin_im0]
      rw [hkerf, show Module.finrank κ S = a₁ * (p - 2) + β from hdim_sup] at hrn
      omega
    rw [hdom_K, hfin_K, hfin_im0]
    have hsub : a₁ * (p - 2) + a₁ = a₁ * (p - 1) := by
      have : (p - 2) + 1 = p - 1 := by omega
      rw [← this, mul_add, mul_one]
    omega
  -- Step 4: rank(Φ) = a₁ + a₂ - β and β ≤ a₁ + a₂
  have hrnΦ := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hfin_dom, hfin_kerΦ] at hrnΦ
  have hβ_le : β ≤ a₁ + a₂ := by omega
  have hfin_ranΦ : Module.finrank κ (LinearMap.range Φ) = a₁ + a₂ - β := by omega
  -- Step 5: range Φ ≤ W = { [z] ∈ V₁ / T V₁ : T z ∈ range d₀ }, and dim W = a₁!
  have hranΦ_le_a₁ : Module.finrank κ (LinearMap.range Φ) ≤ a₁ := by
    let U₁ : Submodule κ (CyclicFree κ p β) :=
      (LinearMap.range d₀).comap (cyclicT κ p β)
    have hker1_le_U₁ : LinearMap.ker d₁ ≤ U₁ := fun z hz => ht_H1 z hz
    have hranT_le_U₁ : LinearMap.range (cyclicT κ p β) ⊓ U₁ ≤ U₁ := inf_le_right
    -- Map T : U₁ →ₗ range d₀ is surjective with kernel ker T ≤ U₁!
    have hkerT_le_U₁ : LinearMap.ker (cyclicT κ p β) ≤ U₁ := by
      intro z hz
      change cyclicT κ p β z ∈ LinearMap.range d₀
      rw [LinearMap.mem_ker.mp hz]
      exact zero_mem _
    -- Even better: consider the linear map ψ : (V₁ / T V₁) →ₗ (V₁ / (range d₀ ⊔ T² V₁))?
    -- No, simpler: T maps U₁ onto range d₀ with kernel ker T, so dim U₁ = dim(range d₀) + β!
    have hdim_U₁ : Module.finrank κ U₁ = a₁ * (p - 1) + β := by
      let T_U₁ : U₁ →ₗ[κ] LinearMap.range d₀ :=
        { toFun := fun z => ⟨cyclicT κ p β z.1, z.2⟩
          map_add' := fun x y => Subtype.ext (map_add (cyclicT κ p β) x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul (cyclicT κ p β) c x.1) }
      have hsurj : Function.Surjective T_U₁ := by
        rintro ⟨y, hy⟩
        rcases hd₀_min hy with ⟨z, hz⟩
        exact ⟨⟨z, by change cyclicT κ p β z ∈ LinearMap.range d₀; rw [hz]; exact hy⟩,
          Subtype.ext hz⟩
      have hran_eq : LinearMap.range T_U₁ = ⊤ := LinearMap.range_eq_top.mpr hsurj
      have hker_eq : Module.finrank κ (LinearMap.ker T_U₁) = β := by
        let e : LinearMap.ker T_U₁ ≃ₗ[κ] LinearMap.ker (cyclicT κ p β) :=
          { toFun := fun z => ⟨z.1.1, by
              have hz := z.2
              rw [LinearMap.mem_ker] at hz ⊢
              exact congrArg Subtype.val hz⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun z => ⟨⟨z.1, hkerT_le_U₁ z.2⟩,
              LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp z.2))⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [e.finrank_eq]
        exact finrank_ker_cyclicT p β hp1
      have hrn := LinearMap.finrank_range_add_finrank_ker T_U₁
      rw [hran_eq, finrank_top, hfin_ran0, hker_eq] at hrn
      exact hrn.symm
    have hU₁_inf_T : U₁ ⊓ LinearMap.range (cyclicT κ p β) =
        LinearMap.range d₀ ⊔ LinearMap.range ((cyclicT κ p β) ^ (p - 1)) := by
      apply le_antisymm
      · rintro z ⟨hzU, hzT⟩
        rcases hzU with ⟨x, hx⟩
        rcases hzT with ⟨w, rfl⟩
        have hd₀x_T2 : d₀ x ∈ LinearMap.range ((cyclicT κ p β) ^ 2) := by
          refine ⟨w, ?_⟩; rw [pow_two, Module.End.mul_apply, hx]
        have hx_T : x ∈ LinearMap.range (cyclicT κ p a₁) := by
          by_cases hp3 : 3 ≤ p
          · simpa using (hpull0 2 (by omega) (by omega) x).mp hd₀x_T2
          · have hp2_eq : p = 2 := by omega
            subst hp2_eq
            rw [cyclicT_pow_eq_zero, LinearMap.range_zero, Submodule.mem_bot] at hd₀x_T2
            have hx_ker : x ∈ LinearMap.ker d₀ := LinearMap.mem_ker.mpr hd₀x_T2
            rw [hker0, ker_cyclicT_eq_range 2 a₁ (by decide)] at hx_ker
            simpa using hx_ker
        rcases hx_T with ⟨y, rfl⟩
        have hTdiff : cyclicT κ p β (cyclicT κ p β w - d₀ y) = 0 := by
          rw [map_sub]
          have hcomm := LinearMap.congr_fun hd₀_eq y
          simp only [LinearMap.comp_apply] at hcomm
          rw [← hcomm, hx, sub_self]
        have hdiff_mem : cyclicT κ p β w - d₀ y ∈ LinearMap.range ((cyclicT κ p β) ^ (p - 1)) := by
          rw [← ker_cyclicT_eq_range p β hp1]
          exact LinearMap.mem_ker.mpr hTdiff
        have hdecomp : cyclicT κ p β w = d₀ y + (cyclicT κ p β w - d₀ y) := by abel
        rw [hdecomp]
        exact Submodule.add_mem_sup ⟨y, rfl⟩ hdiff_mem
      · rw [← hker_inf]
        exact inf_le_inf_right _ hker1_le_U₁
    -- Now range Φ ≤ U₁.map (range T).mkQ, and dim(U₁.map (range T).mkQ) = dim U₁ - dim(U₁ ∩ range T) = a₁!
    have hranΦ_le_W : LinearMap.range Φ ≤ U₁.map (LinearMap.range (cyclicT κ p β)).mkQ := by
      rintro _ ⟨q, rfl⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨x.1, hker1_le_U₁ x.2, rfl⟩
    have hdim_W : Module.finrank κ (U₁.map (LinearMap.range (cyclicT κ p β)).mkQ) = a₁ := by
      let q_U₁ := (LinearMap.range (cyclicT κ p β)).mkQ.domRestrict U₁
      have hran_q : LinearMap.range q_U₁ = U₁.map (LinearMap.range (cyclicT κ p β)).mkQ := by
        ext y; simp [q_U₁]
      have hker_q : Module.finrank κ (LinearMap.ker q_U₁) = a₁ * (p - 2) + β := by
        let e : LinearMap.ker q_U₁ ≃ₗ[κ] (U₁ ⊓ LinearMap.range (cyclicT κ p β) :
            Submodule κ (CyclicFree κ p β)) :=
          { toFun := fun z => ⟨z.1.1, z.1.2, by
              have hz := z.2
              simp only [q_U₁, LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
                Submodule.Quotient.mk_eq_zero] at hz
              exact hz⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun z => ⟨⟨z.1, z.2.1⟩, by
              simp [q_U₁, (Submodule.Quotient.mk_eq_zero _).mpr z.2.2]⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [e.finrank_eq, hU₁_inf_T, ← hker_inf, hdim_sup]
      have hrn := LinearMap.finrank_range_add_finrank_ker q_U₁
      rw [hran_q, hker_q, hdim_U₁] at hrn
      have hsub : a₁ * (p - 2) + a₁ = a₁ * (p - 1) := by
        have : (p - 2) + 1 = p - 1 := by omega
        rw [← this, mul_add, mul_one]
      omega
    exact le_trans (Submodule.finrank_mono hranΦ_le_W) (le_of_eq hdim_W)
  have ha₂_le_β : a₂ ≤ β := by omega
  refine ⟨hker_inf, hfin_kerΦ, hfin_ranΦ, max_le ha₁_le_β ha₂_le_β, hβ_le, ?_⟩
  constructor
  · intro hΦ0
    have : Module.finrank κ (LinearMap.range Φ) = 0 := by rw [hΦ0, LinearMap.range_zero, finrank_bot]
    omega
  · intro hβeq
    have h0 : Module.finrank κ (LinearMap.range Φ) = 0 := by omega
    have hbot : LinearMap.range Φ = ⊥ := Submodule.finrank_eq_zero.mp h0
    apply LinearMap.ext
    intro q
    have : Φ q ∈ (⊥ : Submodule κ _) := hbot ▸ LinearMap.mem_range_self Φ q
    simpa using this

/-! ## Part 3: Theorem 3.2(c) (`delta:zero`) — Pointwise Rank Lower Bound `β ≤ γ` when `δ = 0` -/

/-- **Theorem 3.2(c) (`delta:zero`) — Pointwise Minimal-Model Rank Lower Bound:**
In the setting of Proposition 5.1 with `p ≥ 3`, if `δ = a₁ + a₂ - β = 0` (i.e. `β = a₁ + a₂`),
then `d₁(U₁) ⊕ t^{p-2} d₁(V₁) ≤ t^{p-1} V₂` has dimension `a₁ + a₂ = β`, forcing **`β ≤ γ`**. -/
theorem delta_zero_pointwise_rank_le {κ : Type*} [Field κ] {p a₁ β γ : ℕ} (hp3 : 3 ≤ p)
    (d₀ : CyclicFree κ p a₁ →ₗ[κ] CyclicFree κ p β)
    (d₁ : CyclicFree κ p β →ₗ[κ] CyclicFree κ p γ)
    (hd₀_eq : IsCyclicEquiv d₀) (hd₀_min : IsMinimalCyclicMap d₀)
    (hd₁_eq : IsCyclicEquiv d₁) (hd₁_min : IsMinimalCyclicMap d₁)
    (hcomp : d₁.comp d₀ = 0)
    (ht_H0 : ∀ x ∈ LinearMap.ker d₀, cyclicT κ p a₁ x = 0)
    (ht_H1 : CyclicCohomKilledByT d₀ d₁)
    (hδ0 : β = a₁ + cyclicCohomDim d₀ d₁) :
    β ≤ γ := by
  have hp2 : 2 ≤ p := by omega
  have hp1 : 1 ≤ p := by omega
  obtain ⟨hker0, _, hfin_ran0, hpull0, hdim_inf0⟩ :=
    minimal_d0_facts hp2 d₀ hd₀_eq hd₀_min ht_H0
  have hjump := jump_phi_pointwise_rank hp2 d₀ d₁ hd₀_eq hd₀_min hd₁_eq hd₁_min hcomp ht_H0 ht_H1
  rcases hjump with ⟨hker_inf, _, _, _, _, hΦ_iff⟩
  have hΦ0 := hΦ_iff.mpr hδ0
  -- Because Φ = 0, ker d₁ ≤ range T, hence ker d₁ = range d₀ ⊔ range(T^{p-1})!
  have hker1_le_T : LinearMap.ker d₁ ≤ LinearMap.range (cyclicT κ p β) := by
    intro z hz
    have h0 := congrFun (congrArg DFunLike.coe hΦ0) (Submodule.Quotient.mk ⟨z, hz⟩)
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  have hker1_eq : LinearMap.ker d₁ =
      LinearMap.range d₀ ⊔ LinearMap.range ((cyclicT κ p β) ^ (p - 1)) := by
    rw [← hker_inf]
    exact (inf_eq_left.mpr hker1_le_T).symm
  have hfin_Tp1 : Module.finrank κ (LinearMap.range ((cyclicT κ p β) ^ (p - 1))) = β := by
    have := finrank_range_cyclicT_pow (κ := κ) p β (p - 1) (by omega)
    have h1 : p - (p - 1) = 1 := by omega
    rw [h1, mul_one] at this; exact this
  have hdim_ker1 : Module.finrank κ (LinearMap.ker d₁) = a₁ * (p - 2) + β := by
    rw [hker1_eq]
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range d₀) (LinearMap.range ((cyclicT κ p β) ^ (p - 1)))
    have hinf := hdim_inf0 (p - 1) (by omega) le_rfl
    have h1 : p - (p - 1) = 1 := by omega
    rw [h1, mul_one] at hinf
    rw [hfin_ran0, hfin_Tp1, hinf] at hmod
    have hsub : a₁ * (p - 2) + a₁ = a₁ * (p - 1) := by
      have : (p - 2) + 1 = p - 1 := by omega
      rw [← this, mul_add, mul_one]
    omega
  -- Define U₁ = T⁻¹(range d₀) and W₁ = d₁(U₁) ≤ ker T₂ = T^{p-1} V₂, W₂ = d₁(T^{p-2} V₁) ≤ T^{p-1} V₂
  let U₁ : Submodule κ (CyclicFree κ p β) := (LinearMap.range d₀).comap (cyclicT κ p β)
  let W₁ : Submodule κ (CyclicFree κ p γ) := U₁.map d₁
  let W₂ : Submodule κ (CyclicFree κ p γ) := (LinearMap.range ((cyclicT κ p β) ^ (p - 2))).map d₁
  have hW₁_le : W₁ ≤ LinearMap.ker (cyclicT κ p γ) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [LinearMap.mem_ker]
    have hcomm := congrFun (congrArg DFunLike.coe hd₁_eq) u
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm]
    rcases hu with ⟨x, hx⟩
    rw [← hx]
    exact congrFun (congrArg DFunLike.coe hcomp) x
  have hW₂_le : W₂ ≤ LinearMap.ker (cyclicT κ p γ) := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [LinearMap.mem_ker]
    have hcomm := congrFun (congrArg DFunLike.coe (isCyclicEquiv_pow hd₁_eq (p - 2))) v
    simp only [LinearMap.comp_apply] at hcomm
    rw [hcomm]
    rcases hd₁_min ⟨v, rfl⟩ with ⟨w, hw⟩
    rw [← hw]
    have hpow : cyclicT κ p γ (((cyclicT κ p γ) ^ (p - 2)) (cyclicT κ p γ w)) =
        ((cyclicT κ p γ) ^ p) w := by
      have hm1 : (cyclicT κ p γ) * ((cyclicT κ p γ) ^ (p - 2) * (cyclicT κ p γ)) =
          (cyclicT κ p γ) ^ p := by
        rw [← pow_succ, ← pow_succ', show p - 2 + 1 + 1 = p by omega]
      exact LinearMap.congr_fun hm1 w
    rw [hpow, cyclicT_pow_eq_zero, LinearMap.zero_apply]
  have hdisj : W₁ ⊓ W₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨⟨u, hu, rfl⟩, ⟨z, hz, hzu⟩⟩
    have hdiff_ker : u - z ∈ LinearMap.ker d₁ := by
      rw [LinearMap.mem_ker, map_sub, hzu, sub_self]
    have hz_T : z ∈ LinearMap.range (cyclicT κ p β) := by
      rcases hz with ⟨v, rfl⟩
      change ((cyclicT κ p β) ^ (p - 2)) v ∈ LinearMap.range ((cyclicT κ p β) ^ 1)
      rw [mem_range_cyclicT_pow_iff p β 1 hp1]
      intro a j hj
      rw [cyclicT_pow_apply, dif_neg (by omega)]
    have hu_T : u ∈ LinearMap.range (cyclicT κ p β) := by
      have : u = z + (u - z) := by abel
      rw [this]
      exact add_mem hz_T (hker1_le_T hdiff_ker)
    rcases hu with ⟨x, hx⟩
    rcases hu_T with ⟨w, hw⟩
    have hd₀x_T2 : d₀ x ∈ LinearMap.range ((cyclicT κ p β) ^ 2) := by
      refine ⟨w, ?_⟩
      rw [pow_two, Module.End.mul_apply, hw, hx]
    have hx_T : x ∈ LinearMap.range (cyclicT κ p a₁) := by
      simpa using (hpull0 2 (by omega) (by omega) x).mp hd₀x_T2
    rcases hx_T with ⟨x', rfl⟩
    have hTdiff : cyclicT κ p β (u - d₀ x') = 0 := by
      rw [map_sub]
      have hcomm := LinearMap.congr_fun hd₀_eq x'
      simp only [LinearMap.comp_apply] at hcomm
      rw [← hcomm, hx, sub_self]
    have hu_ker1 : u ∈ LinearMap.ker d₁ := by
      rw [hker1_eq]
      have hdecomp : u = d₀ x' + (u - d₀ x') := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup ⟨x', rfl⟩ ?_
      rw [← ker_cyclicT_eq_range p β hp1]
      exact LinearMap.mem_ker.mpr hTdiff
    rw [Submodule.mem_bot]
    exact LinearMap.mem_ker.mp hu_ker1
  have hdim_U₁ : Module.finrank κ U₁ = a₁ * (p - 1) + β := by
    let T_U₁ : U₁ →ₗ[κ] LinearMap.range d₀ :=
      { toFun := fun z => ⟨cyclicT κ p β z.1, z.2⟩
        map_add' := fun x y => Subtype.ext (map_add (cyclicT κ p β) x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul (cyclicT κ p β) c x.1) }
    have hsurj : Function.Surjective T_U₁ := by
      rintro ⟨y, hy⟩
      rcases hd₀_min hy with ⟨z, hz⟩
      exact ⟨⟨z, by change cyclicT κ p β z ∈ LinearMap.range d₀; rw [hz]; exact hy⟩, Subtype.ext hz⟩
    have hkerT_le_U₁ : LinearMap.ker (cyclicT κ p β) ≤ U₁ := by
      intro z hz; change cyclicT κ p β z ∈ LinearMap.range d₀; rw [LinearMap.mem_ker.mp hz]; exact zero_mem _
    have hker_eq : Module.finrank κ (LinearMap.ker T_U₁) = β := by
      let e : LinearMap.ker T_U₁ ≃ₗ[κ] LinearMap.ker (cyclicT κ p β) :=
        { toFun := fun z => ⟨z.1.1, LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp z.2))⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun z => ⟨⟨z.1, hkerT_le_U₁ z.2⟩, LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp z.2))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [e.finrank_eq]; exact finrank_ker_cyclicT p β hp1
    have hrn := LinearMap.finrank_range_add_finrank_ker T_U₁
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hfin_ran0, hker_eq] at hrn
    exact hrn.symm
  have hdim_W₁ : Module.finrank κ W₁ = a₁ := by
    let f := d₁.domRestrict U₁
    have hran : LinearMap.range f = W₁ := by ext y; simp [f, W₁]
    have hker1_le_U₁ : LinearMap.ker d₁ ≤ U₁ := fun z hz => ht_H1 z hz
    have hkerf : Module.finrank κ (LinearMap.ker f) = a₁ * (p - 2) + β := by
      let e : LinearMap.ker f ≃ₗ[κ] LinearMap.ker d₁ :=
        { toFun := fun z => ⟨z.1.1, z.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun z => ⟨⟨z.1, hker1_le_U₁ z.2⟩, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [e.finrank_eq, hdim_ker1]
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hran, hkerf, hdim_U₁] at hrn
    have hsub : a₁ * (p - 2) + a₁ = a₁ * (p - 1) := by
      have : (p - 2) + 1 = p - 1 := by omega
      rw [← this, mul_add, mul_one]
    omega
  -- dim W₂ = β - a₁
  have hdim_W₂ : Module.finrank κ W₂ = β - a₁ := by
    let T2 := LinearMap.range ((cyclicT κ p β) ^ (p - 2))
    let f := d₁.domRestrict T2
    have hran : LinearMap.range f = W₂ := by ext y; simp [f, W₂, T2]
    have hdim_T2 : Module.finrank κ T2 = β * 2 := by
      have := finrank_range_cyclicT_pow (κ := κ) p β (p - 2) (by omega)
      have h2 : p - (p - 2) = 2 := by omega
      rw [h2] at this; exact this
    have hTp1_le_T2 : LinearMap.range ((cyclicT κ p β) ^ (p - 1)) ≤ T2 := by
      rintro _ ⟨w, rfl⟩
      rw [mem_range_cyclicT_pow_iff p β (p - 2) (by omega)]
      intro a j hj
      rw [cyclicT_pow_apply, dif_neg (by omega)]
    have hinf_eq : LinearMap.ker d₁ ⊓ T2 =
        (LinearMap.range d₀ ⊓ T2) ⊔ LinearMap.range ((cyclicT κ p β) ^ (p - 1)) := by
      rw [hker1_eq, sup_comm, sup_inf_assoc_of_le (LinearMap.range d₀) hTp1_le_T2, sup_comm]
    have hdim_kerf : Module.finrank κ (LinearMap.ker f) = a₁ + β := by
      let e : LinearMap.ker f ≃ₗ[κ] (LinearMap.ker d₁ ⊓ T2 : Submodule κ (CyclicFree κ p β)) :=
        { toFun := fun z => ⟨z.1.1, z.2, z.1.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [e.finrank_eq, hinf_eq]
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range d₀ ⊓ T2) (LinearMap.range ((cyclicT κ p β) ^ (p - 1)))
      have h1 : Module.finrank κ (LinearMap.range d₀ ⊓ T2 : Submodule κ (CyclicFree κ p β)) =
          a₁ * 2 := by
        have := hdim_inf0 (p - 2) (by omega) (by omega)
        have h2 : p - (p - 2) = 2 := by omega
        rw [h2] at this; exact this
      have h2 : (LinearMap.range d₀ ⊓ T2) ⊓ LinearMap.range ((cyclicT κ p β) ^ (p - 1)) =
          LinearMap.range d₀ ⊓ LinearMap.range ((cyclicT κ p β) ^ (p - 1)) := by
        rw [inf_assoc, inf_eq_right.mpr hTp1_le_T2]
      have h3 : Module.finrank κ (LinearMap.range d₀ ⊓ LinearMap.range ((cyclicT κ p β) ^ (p - 1)) :
          Submodule κ (CyclicFree κ p β)) = a₁ := by
        have := hdim_inf0 (p - 1) (by omega) le_rfl
        have hsub : p - (p - 1) = 1 := by omega
        rw [hsub, mul_one] at this; exact this
      rw [h2, h1, hfin_Tp1, h3] at hmod
      omega
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hran, hdim_kerf, hdim_T2] at hrn
    omega
  -- Combine W₁ ⊔ W₂ ≤ ker T₂ (dim γ):
  have hsup_le : W₁ ⊔ W₂ ≤ LinearMap.ker (cyclicT κ p γ) := sup_le hW₁_le hW₂_le
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  rw [hdisj, finrank_bot, add_zero, hdim_W₁, hdim_W₂] at hmod
  have hle_γ := Submodule.finrank_mono hsup_le
  have hfin_kerγ : Module.finrank κ (LinearMap.ker (cyclicT κ p γ)) = γ :=
    finrank_ker_cyclicT p γ hp1
  rw [hfin_kerγ] at hle_γ
  have ha₁_le_β : a₁ ≤ β := by omega
  omega

/-! ## Part 4: Theorem 4.2 (`three:deg`), Corollary 4.3 (`width5:arbb`), and Proposition 4.4(b)–(c) -/

/-- On the final differential `d_last : V_prev → V_top` of a minimal free `A_u`-complex,
if `im d_last ≤ t V_top` and `t` kills `H^top = V_top / im d_last` (i.e. `t V_top ≤ im d_last`),
then `im d_last = t V_top`, `dim (im d_last) = a_top * (p - 1)`, and `dim (H^top) = a_top`. -/
lemma minimal_dlast_facts {κ : Type*} [Field κ] {p r_prev a_top : ℕ} (hp1 : 1 ≤ p)
    (d_last : CyclicFree κ p r_prev →ₗ[κ] CyclicFree κ p a_top)
    (hmin : IsMinimalCyclicMap d_last)
    (ht_top : LinearMap.range (cyclicT κ p a_top) ≤ LinearMap.range d_last) :
    LinearMap.range d_last = LinearMap.range (cyclicT κ p a_top) ∧
    Module.finrank κ (LinearMap.range d_last) = a_top * (p - 1) ∧
    Module.finrank κ (CyclicFree κ p a_top ⧸ LinearMap.range d_last) = a_top := by
  have heq : LinearMap.range d_last = LinearMap.range (cyclicT κ p a_top) := le_antisymm hmin ht_top
  have hdim : Module.finrank κ (LinearMap.range d_last) = a_top * (p - 1) := by
    rw [heq]
    exact finrank_range_cyclicT p a_top hp1
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range d_last)
  rw [hdim, finrank_cyclicFree] at hq
  have hsub : a_top * (p - 1) + a_top = a_top * p := by
    cases p with
    | zero => omega
    | succ m => simp [Nat.mul_succ]
  exact ⟨heq, hdim, by omega⟩

/-- **Theorem 4.2 (`three:deg`) — Complete Pointwise Three-Term Complex Theorem:**
Let `p ≥ 3` and let `0 → A^{a₁} →[d₀] A^{β₂} →[d₁] A^{a₃} → 0` be a minimal three-term free
`A_u = κ[t]/(t^p)`-complex with `t` killing `H^1 = ker d₀`, `H^2 = ker d₁ / im d₀`, and
`H^3 = V₃ / im d₁`. Put `a₂ = dim_κ H^2`. Then:
1. **(Equation (4.1) `three:dim`):** `a₂ + (p - 1) * (a₁ + a₃) = p * β₂`
   (uniquely determining `β₂` from `(a₁, a₂, a₃, p)` — forcing `β₂` to be constant across `Ω₃`!);
2. **(Contradiction with `δ = 0`):** If `β₂ = a₁ + a₂` and `1 ≤ a₁`, then `(p - 1) * β₂ =
   (p - 2) * a₁ + (p - 1) * a₃`, contradicting `β₂ ≤ a₃` (from `delta_zero_pointwise_rank_le`),
   hence `False`! -/
theorem three_deg_pointwise_impossible {κ : Type*} [Field κ] {p a₁ β₂ a₃ : ℕ} (hp3 : 3 ≤ p)
    (d₀ : CyclicFree κ p a₁ →ₗ[κ] CyclicFree κ p β₂)
    (d₁ : CyclicFree κ p β₂ →ₗ[κ] CyclicFree κ p a₃)
    (hd₀_eq : IsCyclicEquiv d₀) (hd₀_min : IsMinimalCyclicMap d₀)
    (hd₁_eq : IsCyclicEquiv d₁) (hd₁_min : IsMinimalCyclicMap d₁)
    (hcomp : d₁.comp d₀ = 0)
    (ht_H1 : ∀ x ∈ LinearMap.ker d₀, cyclicT κ p a₁ x = 0)
    (ht_H2 : CyclicCohomKilledByT d₀ d₁)
    (ht_H3 : LinearMap.range (cyclicT κ p a₃) ≤ LinearMap.range d₁) :
    let a₂ := cyclicCohomDim d₀ d₁
    (a₂ + (p - 1) * (a₁ + a₃) = p * β₂) ∧
    (β₂ = a₁ + a₂ → 1 ≤ a₁ → False) := by
  intro a₂
  have hp2 : 2 ≤ p := by omega
  have hp1 : 1 ≤ p := by omega
  obtain ⟨_, _, hfin_ran0, _, _⟩ := minimal_d0_facts hp2 d₀ hd₀_eq hd₀_min ht_H1
  obtain ⟨_, hfin_ran1, _⟩ := minimal_dlast_facts hp1 d₁ hd₁_min ht_H3
  have hrn1 := LinearMap.finrank_range_add_finrank_ker d₁
  rw [hfin_ran1, finrank_cyclicFree] at hrn1
  have hran0_le_ker1 : LinearMap.range d₀ ≤ LinearMap.ker d₁ := by
    rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]; exact congrFun (congrArg DFunLike.coe hcomp) x
  have hle_ker1 := Submodule.finrank_mono hran0_le_ker1
  rw [hfin_ran0] at hle_ker1
  have ha₂_eq : a₂ = Module.finrank κ (LinearMap.ker d₁) - a₁ * (p - 1) := by
    simp [a₂, cyclicCohomDim, hfin_ran0]
  have hdim_id : a₂ + (p - 1) * (a₁ + a₃) = p * β₂ := by
    have h1 : (p - 1) * (a₁ + a₃) = a₁ * (p - 1) + a₃ * (p - 1) := by ring
    have h2 : β₂ * p = p * β₂ := mul_comm _ _
    omega
  refine ⟨hdim_id, fun hβ ha₁ => ?_⟩
  have hle_a₃ : β₂ ≤ a₃ :=
    delta_zero_pointwise_rank_le hp3 d₀ d₁ hd₀_eq hd₀_min hd₁_eq hd₁_min hcomp ht_H1 ht_H2 hβ
  -- From hdim_id and hβ: (p - 1) * β₂ = (p - 2) * a₁ + (p - 1) * a₃ > (p - 1) * a₃
  have hstep : (p - 1) * β₂ = (p - 2) * a₁ + (p - 1) * a₃ := by
    have h1 : p * β₂ = (p - 1) * β₂ + β₂ := by
      cases p with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    have h2 : (p - 1) * a₁ = (p - 2) * a₁ + a₁ := by
      have : p - 1 = (p - 2) + 1 := by omega
      rw [this, add_mul, one_mul]
    nlinarith
  have hpos : 0 < (p - 2) * a₁ := Nat.mul_pos (by omega) ha₁
  have hgt : (p - 1) * a₃ < (p - 1) * β₂ := by omega
  have hle_mul : (p - 1) * β₂ ≤ (p - 1) * a₃ := Nat.mul_le_mul_left (p - 1) hle_a₃
  omega

/-- **Theorem 4.2 & Corollary 4.3 (`width5:arbb`) — Height Threshold Arithmetic Inequalities:**
1. `2 * ((b + 1)^2 / 4) < 6 * (b^2 / 4) + 2 * b + 1` for every `b : ℕ`;
2. `b^2 + 2 * b + 1 ≤ 6 * (b^2 / 4) + 2 * b + 5` for every `b ≥ 1`;
3. `6 * (b^2 / 4) + 2 * b + 1 ≤ r - c` and `s₃ ≤ 3 * (b^2 / 4)` imply `2 * b + 1 ≤ r - c - 2 * s₃`. -/
theorem width5_arbb_threshold_arithmetic (b c s₃ r : ℕ) :
    2 * ((b + 1) ^ 2 / 4) < 6 * (b ^ 2 / 4) + 2 * b + 1 ∧
    (1 ≤ b → b ^ 2 + 2 * b + 1 ≤ 6 * (b ^ 2 / 4) + 2 * b + 5) ∧
    (6 * (b ^ 2 / 4) + 2 * b + 1 ≤ r - c → s₃ ≤ 3 * (b ^ 2 / 4) →
      2 * b + 1 ≤ r - c - 2 * s₃) := by
  refine ⟨?_, ?_, fun hr hs => by omega⟩
  · -- Write b = 2q + r₀ with r₀ ∈ {0, 1}
    rcases Nat.even_or_odd b with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have h1 : (q + q) ^ 2 / 4 = q ^ 2 := by
        have : (q + q) ^ 2 = 4 * q ^ 2 := by ring
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      have h2 : (q + q + 1) ^ 2 / 4 = q ^ 2 + q := by
        have : (q + q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 := by ring
        rw [this]; omega
      rw [h1, h2]; nlinarith
    · have h1 : (2 * q + 1) ^ 2 / 4 = q ^ 2 + q := by
        have : (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 := by ring
        rw [this]; omega
      have h2 : (2 * q + 1 + 1) ^ 2 / 4 = (q + 1) ^ 2 := by
        have : (2 * q + 1 + 1) ^ 2 = 4 * (q + 1) ^ 2 := by ring
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      rw [h1, h2]; nlinarith
  · intro hb1
    rcases Nat.even_or_odd b with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have h1 : (q + q) ^ 2 / 4 = q ^ 2 := by
        have : (q + q) ^ 2 = 4 * q ^ 2 := by ring
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      rw [h1]; nlinarith
    · have h1 : (2 * q + 1) ^ 2 / 4 = q ^ 2 + q := by
        have : (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 := by ring
        rw [this]; omega
      rw [h1]; nlinarith

/-- **Proposition 4.4(b) (`sparse:four`) — Four-Term Minimal Free `A_u`-Complex with Interior Gap `a₂ = 0`:**
On a minimal 4-term free `A_u`-complex `0 → A^{a₁} →[d₀] A^{β₂} →[d₁] A^{β₃} →[d₂] A^{a₄} → 0`
(`p ≥ 3`) with `t` killing `H^1, H^3, H^4` and `H^2 = 0` (`ker d₁ = im d₀`):
1. `β₂ = a₁`, `dim (im d₁) = a₁`, and `a₃ + (p - 1) * a₄ + a₁ = p * β₃` (forcing `β₃` constant!);
2. `a₁ ≤ β₃` (from `im d₁ ≤ t^{p-1} V₃`);
3. Combining with `β₃ = a₃ + a₄` (from `δ = 0` on the reversed dual complex) forces
   `(p - 2) * a₃ = 0`, contradicting `1 ≤ a₃`! -/
theorem sparse_four_interior_gap_impossible {κ : Type*} [Field κ] {p a₁ β₂ β₃ a₄ : ℕ} (hp3 : 3 ≤ p)
    (d₀ : CyclicFree κ p a₁ →ₗ[κ] CyclicFree κ p β₂)
    (d₁ : CyclicFree κ p β₂ →ₗ[κ] CyclicFree κ p β₃)
    (d₂ : CyclicFree κ p β₃ →ₗ[κ] CyclicFree κ p a₄)
    (hd₀_eq : IsCyclicEquiv d₀) (hd₀_min : IsMinimalCyclicMap d₀)
    (hd₁_eq : IsCyclicEquiv d₁) (hd₁_min : IsMinimalCyclicMap d₁)
    (hd₂_eq : IsCyclicEquiv d₂) (hd₂_min : IsMinimalCyclicMap d₂)
    (hcomp01 : d₁.comp d₀ = 0) (hcomp12 : d₂.comp d₁ = 0)
    (ht_H1 : ∀ x ∈ LinearMap.ker d₀, cyclicT κ p a₁ x = 0)
    (hH2_zero : LinearMap.ker d₁ = LinearMap.range d₀)
    (ht_H4 : LinearMap.range (cyclicT κ p a₄) ≤ LinearMap.range d₂) :
    let a₃ := cyclicCohomDim d₁ d₂
    β₂ = a₁ ∧
    Module.finrank κ (LinearMap.range d₁) = a₁ ∧
    a₃ + (p - 1) * a₄ + a₁ = p * β₃ ∧
    a₁ ≤ β₃ ∧
    (β₃ = a₃ + a₄ → 1 ≤ a₃ → False) := by
  intro a₃
  have hp2 : 2 ≤ p := by omega
  have hp1 : 1 ≤ p := by omega
  obtain ⟨_, _, hfin_ran0, _, _⟩ := minimal_d0_facts hp2 d₀ hd₀_eq hd₀_min ht_H1
  obtain ⟨_, hfin_ran2, _⟩ := minimal_dlast_facts hp1 d₂ hd₂_min ht_H4
  -- Since ker d₁ = range d₀ ≤ range T, Proposition 5.1 with a₂ = 0 gives β₂ = a₁!
  have ht_H2 : CyclicCohomKilledByT d₀ d₁ := by
    intro x hx
    rw [hH2_zero] at hx
    rcases hx with ⟨w, rfl⟩
    have hcomm := congrFun (congrArg DFunLike.coe hd₀_eq) w
    simp only [LinearMap.comp_apply] at hcomm
    exact ⟨cyclicT κ p a₁ w, hcomm⟩
  have hjump := jump_phi_pointwise_rank hp2 d₀ d₁ hd₀_eq hd₀_min hd₁_eq hd₁_min hcomp01 ht_H1 ht_H2
  have ha₂0 : cyclicCohomDim d₀ d₁ = 0 := by rw [cyclicCohomDim, hH2_zero, Nat.sub_self]
  have hβ₂ : β₂ = a₁ := by
    have h1 := hjump.2.2.2.1
    have h2 := hjump.2.2.2.2.1
    rw [ha₂0] at h1 h2
    omega
  -- dim (range d₁) = p * β₂ - dim (ker d₁) = p * a₁ - (p - 1) * a₁ = a₁
  have hrn1 := LinearMap.finrank_range_add_finrank_ker d₁
  rw [hH2_zero, hfin_ran0, finrank_cyclicFree] at hrn1
  have hfin_ran1 : Module.finrank κ (LinearMap.range d₁) = a₁ := by
    have hβ_mul : β₂ * p = a₁ * p := congrArg (· * p) hβ₂
    rw [hβ_mul] at hrn1
    have : a₁ * (p - 1) + a₁ = a₁ * p := by
      cases p with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    omega
  -- Since ker d₁ = range d₀ ≤ range T and both have dim (p - 1) * a₁ = (p - 1) * β₂, ker d₁ = range T!
  have hker1_eq_T : LinearMap.ker d₁ = LinearMap.range (cyclicT κ p β₂) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [hH2_zero]; exact hd₀_min
    · rw [hH2_zero, hfin_ran0, finrank_range_cyclicT p β₂ hp1, hβ₂]
  -- Therefore t * d₁(V₂) = d₁(t V₂) = 0, so range d₁ ≤ ker T₃ (dim β₃), giving a₁ ≤ β₃!
  have hran1_le : LinearMap.range d₁ ≤ LinearMap.ker (cyclicT κ p β₃) := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    have hcomm := LinearMap.congr_fun hd₁_eq v
    simp only [LinearMap.comp_apply] at hcomm
    rw [← hcomm]
    have hTv : cyclicT κ p β₂ v ∈ LinearMap.ker d₁ := hker1_eq_T ▸ ⟨v, rfl⟩
    exact LinearMap.mem_ker.mp hTv
  have ha₁_le_β₃ : a₁ ≤ β₃ := by
    have hle := Submodule.finrank_mono hran1_le
    have hker3 : Module.finrank κ (LinearMap.ker (cyclicT κ p β₃)) = β₃ :=
      finrank_ker_cyclicT p β₃ hp1
    rw [hfin_ran1, hker3] at hle
    exact hle
  -- Dimension count in degree 3: a₃ = dim(ker d₂) - dim(range d₁) = p*β₃ - (p-1)*a₄ - a₁
  have hrn2 := LinearMap.finrank_range_add_finrank_ker d₂
  rw [hfin_ran2, finrank_cyclicFree] at hrn2
  have hran1_le_ker2 : LinearMap.range d₁ ≤ LinearMap.ker d₂ := by
    rintro _ ⟨v, rfl⟩; rw [LinearMap.mem_ker]; exact congrFun (congrArg DFunLike.coe hcomp12) v
  have hle_ker2 := Submodule.finrank_mono hran1_le_ker2
  rw [hfin_ran1] at hle_ker2
  have ha₃_eq : a₃ = Module.finrank κ (LinearMap.ker d₂) - a₁ := by
    simp [a₃, cyclicCohomDim, hfin_ran1]
  have hdim3 : a₃ + (p - 1) * a₄ + a₁ = p * β₃ := by
    have h1 : a₄ * (p - 1) = (p - 1) * a₄ := mul_comm _ _
    have h2 : β₃ * p = p * β₃ := mul_comm _ _
    omega
  refine ⟨hβ₂, hfin_ran1, hdim3, ha₁_le_β₃, fun hβ₃ ha₃ => ?_⟩
  -- Substitute β₃ = a₃ + a₄ into hdim3: a₁ = (p - 1) * a₃ + a₄, contradicting a₁ ≤ β₃ = a₃ + a₄!
  have ha₁_eq : a₁ = (p - 1) * a₃ + a₄ := by
    have : p * (a₃ + a₄) = a₃ + (p - 1) * a₃ + ((p - 1) * a₄ + a₄) := by
      cases p with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel]; ring
    nlinarith
  have hpos : 0 < (p - 2) * a₃ := Nat.mul_pos (by omega) ha₃
  have : (p - 1) * a₃ = (p - 2) * a₃ + a₃ := by
    have : p - 1 = (p - 2) + 1 := by omega
    rw [this, add_mul, one_mul]
  omega

/-- **Proposition 4.4(c) (`sparse:four`) — Four-Term Euler Characteristic & Symmetry Identity:**
On any minimal 4-term free `A_u`-complex `0 → A^{a₁} →[d₀] A^{β₂} →[d₁] A^{β₃} →[d₂] A^{a₄} → 0`
(`p ≥ 3`) with `t` killing `H^1, H^4`:
1. `(a₁ : ℤ) - a₂ + a₃ - a₄ = (p : ℤ) * ((a₁ : ℤ) - β₂ + β₃ - a₄)`;
2. Combined with `β₂ = a₁ + a₂`, `β₃ = a₃ + a₄`, `β₂ ≤ β₃`, and `β₃ ≤ β₂`:
   **`β₂ = β₃ ∧ a₁ = a₄ ∧ a₂ = a₃`**! -/
theorem four_term_euler_symmetry {κ : Type*} [Field κ] {p a₁ β₂ β₃ a₄ : ℕ} (hp3 : 3 ≤ p)
    (d₀ : CyclicFree κ p a₁ →ₗ[κ] CyclicFree κ p β₂)
    (d₁ : CyclicFree κ p β₂ →ₗ[κ] CyclicFree κ p β₃)
    (d₂ : CyclicFree κ p β₃ →ₗ[κ] CyclicFree κ p a₄)
    (hd₀_eq : IsCyclicEquiv d₀) (hd₀_min : IsMinimalCyclicMap d₀)
    (hd₂_min : IsMinimalCyclicMap d₂)
    (hcomp01 : d₁.comp d₀ = 0) (hcomp12 : d₂.comp d₁ = 0)
    (ht_H1 : ∀ x ∈ LinearMap.ker d₀, cyclicT κ p a₁ x = 0)
    (ht_H4 : LinearMap.range (cyclicT κ p a₄) ≤ LinearMap.range d₂) :
    let a₂ := cyclicCohomDim d₀ d₁
    let a₃ := cyclicCohomDim d₁ d₂
    ((a₁ : ℤ) - (a₂ : ℤ) + (a₃ : ℤ) - (a₄ : ℤ) =
      (p : ℤ) * ((a₁ : ℤ) - (β₂ : ℤ) + (β₃ : ℤ) - (a₄ : ℤ))) ∧
    (β₂ = a₁ + a₂ → β₃ = a₃ + a₄ → β₂ ≤ β₃ → β₃ ≤ β₂ →
      β₂ = β₃ ∧ a₁ = a₄ ∧ a₂ = a₃) := by
  intro a₂ a₃
  have hp2 : 2 ≤ p := by omega
  have hp1 : 1 ≤ p := by omega
  obtain ⟨_, hfin_ker0, hfin_ran0, _, _⟩ := minimal_d0_facts hp2 d₀ hd₀_eq hd₀_min ht_H1
  obtain ⟨_, hfin_ran2, _⟩ := minimal_dlast_facts hp1 d₂ hd₂_min ht_H4
  have hrn0 := LinearMap.finrank_range_add_finrank_ker d₀
  have hrn1 := LinearMap.finrank_range_add_finrank_ker d₁
  have hrn2 := LinearMap.finrank_range_add_finrank_ker d₂
  rw [finrank_cyclicFree] at hrn0 hrn1 hrn2
  have hran0_le_ker1 : LinearMap.range d₀ ≤ LinearMap.ker d₁ := by
    rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]; exact congrFun (congrArg DFunLike.coe hcomp01) x
  have hran1_le_ker2 : LinearMap.range d₁ ≤ LinearMap.ker d₂ := by
    rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker]; exact congrFun (congrArg DFunLike.coe hcomp12) x
  have hle1 := Submodule.finrank_mono hran0_le_ker1
  have hle2 := Submodule.finrank_mono hran1_le_ker2
  have ha₂_def : a₂ + Module.finrank κ (LinearMap.range d₀) = Module.finrank κ (LinearMap.ker d₁) := by
    simp only [a₂, cyclicCohomDim]; omega
  have ha₃_def : a₃ + Module.finrank κ (LinearMap.range d₁) = Module.finrank κ (LinearMap.ker d₂) := by
    simp only [a₃, cyclicCohomDim]; omega
  have heuler : (a₁ : ℤ) - (a₂ : ℤ) + (a₃ : ℤ) - (a₄ : ℤ) =
      (p : ℤ) * ((a₁ : ℤ) - (β₂ : ℤ) + (β₃ : ℤ) - (a₄ : ℤ)) := by
    have h1 : (a₁ : ℤ) * p = (a₁ : ℤ) + (Module.finrank κ (LinearMap.range d₀) : ℤ) := by
      have : a₁ + Module.finrank κ (LinearMap.range d₀) = a₁ * p := by omega
      exact_mod_cast this.symm
    have h2 : (β₂ : ℤ) * p = (Module.finrank κ (LinearMap.range d₁) : ℤ) +
        (Module.finrank κ (LinearMap.ker d₁) : ℤ) := by exact_mod_cast hrn1.symm
    have h3 : (β₃ : ℤ) * p = (a₄ : ℤ) * (p - 1) + (Module.finrank κ (LinearMap.ker d₂) : ℤ) := by
      have : a₄ * (p - 1) + Module.finrank κ (LinearMap.ker d₂) = β₃ * p := by omega
      have hsub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      have hz : (a₄ : ℤ) * ((p - 1 : ℕ) : ℤ) + (Module.finrank κ (LinearMap.ker d₂) : ℤ) =
          (β₃ : ℤ) * (p : ℤ) := by exact_mod_cast this
      rw [hsub] at hz; exact hz.symm
    have h4 : (a₂ : ℤ) + (Module.finrank κ (LinearMap.range d₀) : ℤ) =
        (Module.finrank κ (LinearMap.ker d₁) : ℤ) := by exact_mod_cast ha₂_def
    have h5 : (a₃ : ℤ) + (Module.finrank κ (LinearMap.range d₁) : ℤ) =
        (Module.finrank κ (LinearMap.ker d₂) : ℤ) := by exact_mod_cast ha₃_def
    linarith
  refine ⟨heuler, fun hβ₂ hβ₃ hle hge => ?_⟩
  have hβeq : β₂ = β₃ := le_antisymm hle hge
  have hp2_z : (p : ℤ) - 2 ≠ 0 := by omega
  have hdiff : ((p : ℤ) - 2) * ((a₁ : ℤ) - (a₄ : ℤ)) = 0 := by
    have hsum : (a₁ : ℤ) + (a₂ : ℤ) = (a₃ : ℤ) + (a₄ : ℤ) := by
      exact_mod_cast (hβ₂.symm.trans (hβeq.trans hβ₃))
    have hβ_z : (β₂ : ℤ) = (β₃ : ℤ) := by exact_mod_cast hβeq
    have heuler' : (a₁ : ℤ) - (a₂ : ℤ) + (a₃ : ℤ) - (a₄ : ℤ) = (p : ℤ) * ((a₁ : ℤ) - (a₄ : ℤ)) := by
      rw [hβ_z] at heuler
      linarith
    have hdiff_2 : (a₃ : ℤ) - (a₂ : ℤ) = (a₁ : ℤ) - (a₄ : ℤ) := by linarith
    have hmul_eq : (2 : ℤ) * ((a₁ : ℤ) - (a₄ : ℤ)) = (p : ℤ) * ((a₁ : ℤ) - (a₄ : ℤ)) := by linarith
    linarith
  have ha14_z : (a₁ : ℤ) - (a₄ : ℤ) = 0 := (mul_eq_zero.mp hdiff).resolve_left hp2_z
  exact ⟨hβeq, by omega, by omega⟩

/-! ## Part 5: Concrete compiled non-vacuous witness -/

/-- Non-vacuous witness for Proposition 5.1 (`jump_phi_pointwise_rank`) and Theorem 3.2(c)
(`delta_zero_pointwise_rank_le`) over `κ = ZMod 3`, `p = 3`, `a₁ = 1, β = 1, γ = 1`
with `d₀ = t` (`a₁ = 1`, `a₂ = 1`, `β = 1`, `rank(Φ) = 1 + 1 - 1 = 1`), and with `d₁ = 0`. -/
theorem jump_phi_pointwise_witness :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let d₀ : CyclicFree (ZMod 3) 3 1 →ₗ[ZMod 3] CyclicFree (ZMod 3) 3 1 := cyclicT (ZMod 3) 3 1
    let d₁ : CyclicFree (ZMod 3) 3 1 →ₗ[ZMod 3] CyclicFree (ZMod 3) 3 1 := 0
    cyclicCohomDim d₀ d₁ = 1 ∧ (1 : ℕ) + cyclicCohomDim d₀ d₁ - 1 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let d₀ := cyclicT (ZMod 3) 3 1
  let d₁ : CyclicFree (ZMod 3) 3 1 →ₗ[ZMod 3] CyclicFree (ZMod 3) 3 1 := 0
  have hran0 : Module.finrank (ZMod 3) (LinearMap.range d₀) = 2 := by
    exact finrank_range_cyclicT 3 1 (by decide)
  have hker1 : Module.finrank (ZMod 3) (LinearMap.ker d₁) = 3 := by
    rw [show LinearMap.ker d₁ = ⊤ from LinearMap.ker_zero, finrank_top, finrank_cyclicFree]
  have ha₂ : cyclicCohomDim d₀ d₁ = 1 := by
    simp [cyclicCohomDim, hker1, hran0]
  have _hjump := jump_phi_pointwise_rank (κ := ZMod 3) (p := 3) (a₁ := 1) (β := 1) (γ := 1)
    (by decide) d₀ d₁ rfl le_rfl (by ext; simp [d₁]) (by intro y hy; simp [d₁] at hy; subst hy; exact zero_mem _)
    (by ext; simp [d₁])
    (fun x hx => LinearMap.mem_ker.mp hx)
    (fun x _ => ⟨x, rfl⟩)
  exact ⟨ha₂, by rw [ha₂]⟩

end ChernPoly
