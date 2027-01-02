-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section
noncomputable section

namespace ChernPoly

/-! # Standalone Challenge Statements (version 1)

This file contains all shared definitions (verbatim from `ChernPoly/Defs.lean`) and the
26 compared theorem statements covering the algebraic, commutative-algebraic, linear-algebraic,
determinantal, and combinatorial cores of all 15 numbered environments (Sections 2–7) of
version 1 of *Carlsson's (1986) Rank Conjecture Holds in Polynomial-Degree Bounded-Norm Cases*:
- Theorem 2.1 (`nilp:modp`): `nilp_modp_ideal_and_length`
- Theorem 3.1 (`fqxy:chern`): `fqxy_chern_obstruction`, `fqxy_chern_constant_twist`
- Theorem 3.2 (`delta:zero`): `delta_zero_pointwise_rank_le`
- Corollary 3.3 (`two:deg:sharp`): `two_deg_sharp_divisibility`
- Theorem 4.1 (`width4:alln`): `width4_alln_chern_core`
- Theorem 4.2 (`three:deg`): `three_deg_pointwise_impossible`
- Corollary 4.3 (`width5:arbb`): `width5_arbb_threshold_arithmetic`
- Proposition 4.4 (`sparse:four`): `sparse_four_interior_gap_impossible`,
  `four_term_euler_symmetry`, `four_term_twist_prime_dvd`
- Proposition 5.1 (`jump:phi`): `jump_phi_pointwise_rank`
- Theorem 5.2 (`strict:en`): `strict_en_picard_contradiction`
- Lemma 5.3 (`porteous:det`): `porteous_det_exact_rat`, `porteous_det_complete` (proved in full)
- Theorem 5.4 (`porteous:sum`): `porteous_scaled_det`, `porteous_sum_obstruction`
- Theorem 6.1 (`j0:chern`): `j0_chern_negbinom_identity`, `j0_chern_bounds`
- Theorem 6.2 (`hier:elim`): `hier_elim_general_cases`, `hier_elim_linear_m1`
- Remark 6.3 (`hier:compare`): `hier_compare_B6_p11`
- Theorem 7.1 (`twoblock:prop`): `twoblock_even_step_elim`, `twoblock_odd_step_elim`,
  `twoblock_both_ends_width`, `twoblock_width_8n_L1`

All 26 compared proofs use only Lean's three standard foundations (`propext`, `Classical.choice`,
`Quot.sound`); all hypotheses of each compared theorem are stated explicitly below.
-/

/-! ## Core Definitions (verbatim from `ChernPoly/Defs.lean`) -/

/-- The irrelevant maximal ideal `(X_0, …, X_{h-1})` of `R[X_0, …, X_{h-1}]`. -/
def irrelevantIdeal (R : Type*) [CommSemiring R] (h : ℕ) :
    Ideal (MvPolynomial (Fin h) R) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin h → MvPolynomial (Fin h) R))

/-- An ideal of `R[X_0, …, X_{h-1}]` is homogeneous if it contains every homogeneous component
of each of its elements. -/
def IsHomogeneousIdeal {R : Type*} [CommSemiring R] {h : ℕ}
    (I : Ideal (MvPolynomial (Fin h) R)) : Prop :=
  ∀ f ∈ I, ∀ n : ℕ, MvPolynomial.homogeneousComponent n f ∈ I

/-- The `i`-th generic coordinate `t_i ∈ K = Frac(k[T_0,…,T_{N-1}] ⧸ p_Z)` of the irreducible
subvariety `Z = V(p_Z) ⊆ 𝔸^N_k`. -/
def genericCoord {k : Type*} [Field k] {N : ℕ}
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime] (i : Fin N) :
    FractionRing (MvPolynomial (Fin N) k ⧸ p_Z) :=
  algebraMap (MvPolynomial (Fin N) k ⧸ p_Z) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
    (Ideal.Quotient.mk p_Z (MvPolynomial.X i))

/-- Restriction of a form `f ∈ k[u_0,…,u_{h-1}]` to a `K`-linear subspace `V ⊆ K^h` equipped with
linear coordinates from a basis `b : Module.Basis (Fin e) K V`. -/
def restrictFormToSubspace {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    {h e : ℕ} (V : Submodule K (Fin h → K)) (b : Module.Basis (Fin e) K V)
    (f : MvPolynomial (Fin h) k) : MvPolynomial (Fin e) K :=
  MvPolynomial.aeval
    (fun j : Fin h => ∑ l : Fin e, MvPolynomial.C ((b l : Fin h → K) j) * MvPolynomial.X l)
    (MvPolynomial.map (algebraMap k K) f)

/-- The restricted universal `p`-th power form `P_y|_V(ξ) = ∑_i t_i F̃_i(ξ)^p ∈ K[ξ_0,…,ξ_{e-1}]`. -/
def universalPolyP {k : Type*} [Field k] (p N h e : ℕ)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k) :
    MvPolynomial (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) :=
  ∑ i : Fin N, MvPolynomial.C (genericCoord p_Z i) * (restrictFormToSubspace V b (F i)) ^ p

/-- The restricted universal Frobenius-root form `Q_y|_V(ξ) ∈ L_0[ξ_0,…,ξ_{e-1}]`, realized in
`K[ξ_0,…,ξ_{e-1}]` under the `K`-algebra isomorphism `L_0 = K^{1/p} ≃+* K` (`z ↦ z^p`, under which
`K ↪ L_0` is `frobenius K p`, `t_i^{1/p} ↦ t_i`, and `F̃_i ↦ map (frobenius K p) F̃_i`).
In characteristic `p`, `MvPolynomial.map (frobenius K p) (universalPolyP ...) = (universalPolyQ ...)^p`. -/
def universalPolyQ {k : Type*} [Field k] (p N h e : ℕ)
    [Fact p.Prime] [CharP k p]
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k) :
    MvPolynomial (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) :=
  let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  ∑ i : Fin N, MvPolynomial.C (genericCoord p_Z i) *
    MvPolynomial.map (frobenius K p) (restrictFormToSubspace V b (F i))

/-- The radical `rad(D) = ∏_{q ∣ D prime} q` of a positive integer `D`. -/
def radNat (D : ℕ) : ℕ :=
  ∏ q ∈ D.primeFactors, q

/-- Cauchy product `(a * b)_k = ∑_{i=0}^k a_i b_{k-i}` of sequences in `ZMod D`
(expressing the Whitney sum formula `c_k(ℬ) = ∑_{i+j=k} c_i(𝒜) c_j(𝒞)` in
`CH^k(Ω) ≅ (ℤ/Dℤ) H^k`). -/
def cauchyProdMod (D : ℕ) (a b : ℕ → ZMod D) (k : ℕ) : ZMod D :=
  ∑ i ∈ Finset.range (k + 1), a i * b (k - i)

/-- A truncated Chern-class sequence of rank `e` in `CH^j(Ω) ≅ (ℤ/Dℤ) H^j` (`0 ≤ j ≤ N`):
`γ 0 = 1` and `γ j = 0` for `e < j ≤ N`. -/
def IsChernSeq (D N e : ℕ) (γ : ℕ → ZMod D) : Prop :=
  γ 0 = 1 ∧ ∀ j : ℕ, e < j → j ≤ N → γ j = 0

/-- Whitney sum relation `c(ℬ) = c(𝒜) · c(𝒞)` up to degree `N` in `ZMod D`:
`γB k = ∑_{i=0}^k γA i * γC (k - i)` for all `k ≤ N`. -/
def IsWhitneySum (D N : ℕ) (γA γB γC : ℕ → ZMod D) : Prop :=
  ∀ k : ℕ, k ≤ N → γB k = cauchyProdMod D γA γC k

/-- A line-bundle Chern sequence of twist `m ∈ ℤ` in `ZMod D`:
`c_0 = 1`, `c_1 = m`, and `c_j = 0` for `j ≥ 2`. -/
def lineChernSeq (D : ℕ) (m : ℤ) (j : ℕ) : ZMod D :=
  if j = 0 then 1 else if j = 1 then (m : ZMod D) else 0

/-- Inductive Whitney filtration sequence of a bundle admitting a finite filtration
with line-bundle quotients of first Chern classes `r_0 H, …, r_{e-1} H` in `ZMod D`. -/
def filtrationChernSeq (D : ℕ) : ∀ {e : ℕ}, (Fin e → ℤ) → (ℕ → ZMod D)
  | 0, _ => fun j => if j = 0 then 1 else 0
  | _ + 1, r => cauchyProdMod D (filtrationChernSeq D (fun i => r i.castSucc))
      (lineChernSeq D (r (Fin.last _)))

/-- The homogeneous Chern polynomial
`C_q(ℰ; X, Y) = ∑_{j=0}^e (γ_j mod q) X^{e - j} Y^j ∈ 𝔽_q[X, Y]`
(with `X = MvPolynomial.X 0`, `Y = MvPolynomial.X 1`). -/
def homogChernPoly (q : ℕ) (e : ℕ) (γ : ℕ → ZMod q) : MvPolynomial (Fin 2) (ZMod q) :=
  ∑ j ∈ Finset.range (e + 1),
    MvPolynomial.C (γ j) * (MvPolynomial.X (0 : Fin 2)) ^ (e - j) *
      (MvPolynomial.X (1 : Fin 2)) ^ j

/-- The `Y = 1` specialization `C_q(ℰ; X, 1) = ∑_{j=0}^e (γ_j mod q) X^{e - j} ∈ 𝔽_q[X]`. -/
def chernPolyX (q : ℕ) (e : ℕ) (γ : ℕ → ZMod q) : Polynomial (ZMod q) :=
  ∑ j ∈ Finset.range (e + 1), Polynomial.C (γ j) * Polynomial.X ^ (e - j)

/-- The mod-`q` twist overlap count
`∑_{α ∈ 𝔽_q} min(#{i : r_i ≡ α mod q}, #{j : s_j ≡ α mod q})` of Theorem 3.1 (`fqxy:chern`). -/
def modMatchCount (q : ℕ) [NeZero q] {a₁ a₂ : ℕ} (r : Fin a₁ → ℤ) (s : Fin a₂ → ℤ) : ℕ :=
  ∑ α : ZMod q,
    min ((Finset.univ.filter fun i : Fin a₁ => (r i : ZMod q) = α).card)
        ((Finset.univ.filter fun j : Fin a₂ => (s j : ZMod q) = α).card)

/-- A free `A_u = κ[t]/(t^p)`-module of rank `r`, realized as `Fin r → Fin p → κ`
(basis `e_a · t^j` for `a : Fin r`, `j : Fin p`). -/
abbrev CyclicFree (κ : Type*) (p r : ℕ) : Type _ :=
  Fin r → Fin p → κ

/-- Multiplication by `t` on `CyclicFree κ p r`: shifts the `t`-exponent up by `1`
(`(t · v)_a(0) = 0`, `(t · v)_a(j) = v_a(j - 1)` for `j > 0`, so `t^p = 0`). -/
def cyclicT (κ : Type*) [Field κ] (p r : ℕ) :
    CyclicFree κ p r →ₗ[κ] CyclicFree κ p r where
  toFun v a j :=
    Nat.casesOn (motive := fun m => m < p → κ) j.val
      (fun _ => 0)
      (fun k hk => v a ⟨k, Nat.lt_of_succ_lt hk⟩)
      j.isLt
  map_add' x y :=
    funext fun a => funext fun j =>
      Nat.casesOn (motive := fun m => ∀ h : m < p,
          Nat.casesOn (motive := fun m => m < p → κ) m
            (fun _ => 0) (fun k hk => (x + y) a ⟨k, Nat.lt_of_succ_lt hk⟩) h =
          Nat.casesOn (motive := fun m => m < p → κ) m
            (fun _ => 0) (fun k hk => x a ⟨k, Nat.lt_of_succ_lt hk⟩) h +
          Nat.casesOn (motive := fun m => m < p → κ) m
            (fun _ => 0) (fun k hk => y a ⟨k, Nat.lt_of_succ_lt hk⟩) h)
        j.val (fun _ => (add_zero (0 : κ)).symm) (fun _ _ => rfl) j.isLt
  map_smul' c x :=
    funext fun a => funext fun j =>
      Nat.casesOn (motive := fun m => ∀ h : m < p,
          Nat.casesOn (motive := fun m => m < p → κ) m
            (fun _ => 0) (fun k hk => (c • x) a ⟨k, Nat.lt_of_succ_lt hk⟩) h =
          (RingHom.id κ) c •
            Nat.casesOn (motive := fun m => m < p → κ) m
              (fun _ => 0) (fun k hk => x a ⟨k, Nat.lt_of_succ_lt hk⟩) h)
        j.val (fun _ => (smul_zero ((RingHom.id κ) c)).symm) (fun _ _ => rfl) j.isLt

/-- A `κ`-linear map between free `A_u`-modules is `A_u`-linear (`t`-equivariant)
if it commutes with multiplication by `t`. -/
def IsCyclicEquiv {κ : Type*} [Field κ] {p r₁ r₂ : ℕ}
    (f : CyclicFree κ p r₁ →ₗ[κ] CyclicFree κ p r₂) : Prop :=
  f.comp (cyclicT κ p r₁) = (cyclicT κ p r₂).comp f

/-- A differential `d` between free `A_u`-modules is minimal if `im(d) ≤ t · codomain`. -/
def IsMinimalCyclicMap {κ : Type*} [Field κ] {p r₁ r₂ : ℕ}
    (f : CyclicFree κ p r₁ →ₗ[κ] CyclicFree κ p r₂) : Prop :=
  LinearMap.range f ≤ LinearMap.range (cyclicT κ p r₂)

/-- `t` kills the cohomology `ker(d_next) / im(d_prev)` if `t · ker(d_next) ≤ im(d_prev)`. -/
def CyclicCohomKilledByT {κ : Type*} [Field κ] {p r₀ r₁ r₂ : ℕ}
    (d_prev : CyclicFree κ p r₀ →ₗ[κ] CyclicFree κ p r₁)
    (d_next : CyclicFree κ p r₁ →ₗ[κ] CyclicFree κ p r₂) : Prop :=
  ∀ x ∈ LinearMap.ker d_next, cyclicT κ p r₁ x ∈ LinearMap.range d_prev

/-- The cohomology dimension `dim_κ (ker d_next / im d_prev)` for a chain pair `d_next ∘ d_prev = 0`. -/
def cyclicCohomDim {κ : Type*} [Field κ] {p r₀ r₁ r₂ : ℕ}
    (d_prev : CyclicFree κ p r₀ →ₗ[κ] CyclicFree κ p r₁)
    (d_next : CyclicFree κ p r₁ →ₗ[κ] CyclicFree κ p r₂) : ℕ :=
  Module.finrank κ (LinearMap.ker d_next) - Module.finrank κ (LinearMap.range d_prev)

/-- The `u × u` integer binomial Toeplitz matrix `(binom(a_1, v + j - i))_{0 ≤ i, j < u}`
of Lemma 5.3 (`porteous:det`), with the standard convention `binom(a_1, m) = 0` for `m < 0` or `m > a_1`. -/
def porteousBinomMatrix (a₁ u v : ℕ) : Matrix (Fin u) (Fin u) ℤ :=
  Matrix.of fun i j =>
    let m : ℤ := (v : ℤ) + (j.val : ℤ) - (i.val : ℤ)
    if 0 ≤ m then (a₁.choose m.toNat : ℤ) else 0

/-- The Porteous determinant `C(a_1, u, v) = det(binom(a_1, v + j - i))_{1 ≤ i, j ≤ u}` in `ℤ`. -/
def porteousDet (a₁ u v : ℕ) : ℤ :=
  (porteousBinomMatrix a₁ u v).det

/-- The natural-number value of `C(a_1, u, v)` (proven equal to `porteousDet` and `≥ 1` in Lemma 5.3). -/
def porteousDetNat (a₁ u v : ℕ) : ℕ :=
  (porteousDet a₁ u v).toNat

/-- The `p`-scaled `u × u` Porteous determinant matrix
`(binom(a_1, v + j - i) · p^{v + j - i})_{0 ≤ i, j < u}` appearing in Theorem 5.4 (`porteous:sum`). -/
def porteousScaledMatrix (a₁ u v p : ℕ) : Matrix (Fin u) (Fin u) ℤ :=
  Matrix.of fun i j =>
    let m : ℤ := (v : ℤ) + (j.val : ℤ) - (i.val : ℤ)
    if 0 ≤ m then (a₁.choose m.toNat : ℤ) * (p : ℤ) ^ m.toNat else 0

/-- The `p`-independent Porteous threshold
`max { C(a_1, u, a_1 - k_0 + 1) : 1 ≤ k_0 ≤ a_1 ≤ B, 1 ≤ u ≤ B - a_1 + 1 }` of Theorem 5.4. -/
def porteousMaxThreshold (B : ℕ) : ℕ :=
  (Finset.Icc 1 B).sup fun a₁ =>
    (Finset.Icc 1 a₁).sup fun k₀ =>
      (Finset.Icc 1 (B - a₁ + 1)).sup fun u =>
        porteousDetNat a₁ u (a₁ - k₀ + 1)

/-- The upper-bound sum `S(t, a_1, k, p) = ∑_{i=0}^k binom(a_1 + k - 1 - i, k - i) binom(t, i) (p - 1)^i`
of Theorem 6.1 (`j0:chern`). -/
def S_bound (t a₁ k p : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), (a₁ + k - 1 - i).choose (k - i) * t.choose i * (p - 1) ^ i

/-- The pushforward integer `M_{a_1, k} = ∑_{i=0}^k binom(a_1 + k - 1 - i, k - i) N_i`
of Theorem 6.1 (`j0:chern`). -/
def M_pushforward (a₁ k : ℕ) (N : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), (a₁ + k - 1 - i).choose (k - i) * N i

/-- The hierarchical polynomial-in-`p` degree bound `D_hier(B, m, p)` of Section 6 / Theorem 6.2. -/
def D_hier (B m p : ℕ) : ℕ :=
  if m = 0 then B - 1
  else
    let maxC := (Finset.Icc 1 m).sup fun a₁ =>
      (Finset.Icc 1 a₁).sup fun k₀ =>
        (Finset.Icc 1 (B - a₁ + 1)).sup fun u =>
          porteousDetNat a₁ u (a₁ - k₀ + 1)
    let maxS := (Finset.Icc 1 m).sup fun a₁ =>
      (Finset.Icc 1 (m + 1 - a₁)).sup fun k =>
        S_bound B a₁ k p
    let maxSdiv := (Finset.Icc 1 m).sup fun a₁ =>
      (Finset.Icc 1 (m + 2 - a₁)).sup fun k =>
        S_bound B a₁ k p / p
    max (B - 1) (max maxC (max maxS maxSdiv))

/-- The hierarchical quadratic-in-`B` height bound `R_hier(B, m)` of Section 6 / Theorem 6.2. -/
def R_hier (B m : ℕ) : ℕ :=
  let base := 3 * B + 1 + 2 * (B ^ 2 / 4)
  if m = 0 then base
  else
    let maxEN := (Finset.Icc (B - m) (B - 1)).sup fun c =>
      c + 2 * ((B - c + 1) ^ 2 / 4) + 2 * (B ^ 2 / 4) + 2 * B + 1
    let maxProd := (Finset.Icc 1 m).sup fun a₁ => a₁ * (B - a₁ + 1)
    let third := B + 2 * (m ^ 2 / 4) + 2 * (B ^ 2 / 4) + 2 * maxProd
    max base (max maxEN third)

/-- The divisibility avoidance hypothesis of Theorem 7.1 (`twoblock:prop`):
for all `1 ≤ ℓ ≤ L`, `d_0` divides none of `ℓ(ℓ p + 1)`, `(ℓ + 1)(ℓ p + 1)`, `(ℓ + 1)^2 p`. -/
def TwoBlockDivAvoids (L p d₀ : ℕ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L →
    ¬ (d₀ ∣ ℓ * (ℓ * p + 1)) ∧
    ¬ (d₀ ∣ (ℓ + 1) * (ℓ * p + 1)) ∧
    ¬ (d₀ ∣ (ℓ + 1) ^ 2 * p)

/-- Truncated negative-binomial polynomial `∑_{j=0}^k binom(a_1 + j - 1, j) X^j ∈ ℤ[X]`. -/
def negBinomTruncPoly (a₁ k : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.C (((a₁ + j - 1).choose j : ℕ) : ℤ) * Polynomial.X ^ j

/-! ## Compared Theorem Statements (26 declarations) -/

/-- **Theorem 2.1 (`nilp:modp`), Full General-Ideal Part (a) and Local-Length Part (b):**
Over any perfect field `k` of prime characteristic `p` (without requiring `p ∤ d_0`), let
`F_0, …, F_{N-1} ∈ k[u_0,…,u_{h-1}]` be homogeneous forms of degree `d_0 ≥ 1` generating an ideal
of height `≥ r`, `p_Z ⊂ k[T_0,…,T_{N-1}]` a prime of height `c`, `K = Frac(k[T] / p_Z)`,
`V ⊆ K^h` a `K`-subspace of codimension `s` (`e + s = h`) with basis `b`.
Let `I ⊂ K[ξ_0,…,ξ_{e-1}]` be any homogeneous ideal with `universalPolyP ∈ I.radical`, and let
`P ∈ I.minimalPrimes` be any minimal prime of `I` of height `P.height < r - c - s`.
Set `φ = MvPolynomial.map (frobenius K p)` and `Q₂ = (P.map φ).radical`. Then:
1. `Q₂` is prime with `Q₂.comap φ = P`, `Q₂.height = P.height`, and `universalPolyQ ∈ Q₂`.
2. **(Part a — general ideal `I`):** For every `1 ≤ M ≤ p - 1`,
   `(universalPolyQ)^M ∉ (I.map φ) R_{0, Q₂}`.
3. **(Part b — local length):** In `A = Localization.AtPrime Q₂ ⧸ (P.map φ) R_{0, Q₂}`,
   `(p : ℕ∞) ≤ Module.length A A`, `Module.length A A ≠ ⊤`, and `p ∣ (Module.length A A).toNat`. -/
theorem nilp_modp_ideal_and_length {k : Type*} [Field k] [PerfectField k]
    (p N h e s r d₀ : ℕ) [Fact p.Prime] [CharP k p]
    (hd₀ : 1 ≤ d₀) (hes : e + s = h)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (I : Ideal (MvPolynomial (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))))
    (_hI_hom : IsHomogeneousIdeal I)
    (hI_rad : universalPolyP p N h e p_Z V b F ∈ I.radical)
    (P : Ideal (MvPolynomial (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))))
    (hP_min : P ∈ I.minimalPrimes)
    (hP_ht : P.height < ((r - p_Z.height.toNat - s : ℕ) : ℕ∞)) :
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    letI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    let φ : MvPolynomial (Fin e) K →+* MvPolynomial (Fin e) K := MvPolynomial.map (frobenius K p)
    let Q₂ := (P.map φ).radical
    Q₂.IsPrime ∧ Q₂.comap φ = P ∧ Q₂.height = P.height ∧
      universalPolyQ p N h e p_Z V b F ∈ Q₂ ∧
      ∀ [Q₂.IsPrime],
        letI : CommRing (Localization.AtPrime Q₂) := inferInstance
        (∀ M : ℕ, 1 ≤ M → M ≤ p - 1 →
          algebraMap (MvPolynomial (Fin e) K) (Localization.AtPrime Q₂)
            ((universalPolyQ p N h e p_Z V b F) ^ M) ∉
              (I.map φ).map (algebraMap (MvPolynomial (Fin e) K) (Localization.AtPrime Q₂))) ∧
        let A := Localization.AtPrime Q₂ ⧸
          (P.map φ).map (algebraMap (MvPolynomial (Fin e) K) (Localization.AtPrime Q₂))
        (p : ℕ∞) ≤ Module.length A A ∧
          Module.length A A ≠ ⊤ ∧
          p ∣ (Module.length A A).toNat := by sorry

/-- **Theorem 3.1 (`fqxy:chern`) — Homogeneous `𝔽_q[X, Y]` Chern-Polynomial Obstruction:**
Given `D ≥ 2`, `a₁, a₂ ≤ N`, `δ ≤ min(a₁, a₂)`, line-bundle twist tuples `r : Fin a₁ → ℤ`
and `s : Fin a₂ → ℤ`, and truncated Chern sequences `γK` (rank `δ`), `γQ` (rank `a₁ - δ`),
`γR` (rank `a₂ - δ`) in `ZMod D` satisfying Whitney sum relations with `filtrationChernSeq D r`
and `filtrationChernSeq D s`, for every prime `q ∣ D`:
1. `C_q(𝒦; X, Y)` divides both `∏_i (X + r̄_i Y)` and `∏_j (X + s̄_j Y)` in `𝔽_q[X, Y]`;
2. `δ ≤ modMatchCount q r s`. -/
theorem fqxy_chern_obstruction (D N δ a₁ a₂ : ℕ)
    (_hD : 2 ≤ D) (ha₁N : a₁ ≤ N) (ha₂N : a₂ ≤ N)
    (hδ₁ : δ ≤ a₁) (hδ₂ : δ ≤ a₂)
    (r : Fin a₁ → ℤ) (s : Fin a₂ → ℤ)
    (γK γQ γR : ℕ → ZMod D)
    (hK : IsChernSeq D N δ γK)
    (hQ : IsChernSeq D N (a₁ - δ) γQ)
    (hR : IsChernSeq D N (a₂ - δ) γR)
    (hE₁ : IsWhitneySum D N γK (filtrationChernSeq D r) γQ ∨
           IsWhitneySum D N γQ (filtrationChernSeq D r) γK)
    (hE₂ : IsWhitneySum D N γR (filtrationChernSeq D s) γK ∨
           IsWhitneySum D N γK (filtrationChernSeq D s) γR) :
    ∀ (q : ℕ) [Fact q.Prime] (hqD : q ∣ D),
      let red : ZMod D →+* ZMod q := ZMod.castHom hqD (ZMod q)
      homogChernPoly q δ (fun j => red (γK j)) ∣
        (∏ i : Fin a₁, (MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (r i : ZMod q) * MvPolynomial.X (1 : Fin 2))) ∧
      homogChernPoly q δ (fun j => red (γK j)) ∣
        (∏ j : Fin a₂, (MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (s j : ZMod q) * MvPolynomial.X (1 : Fin 2))) ∧
      δ ≤ modMatchCount q r s := by sorry

/-- **Theorem 3.1 (`fqxy:chern`), Constant-Twist Specialization:**
Under the hypotheses of `fqxy_chern_obstruction` with `δ ≥ 1`, `r_i ≡ m_1 (mod D)`,
and `s_j ≡ m_2 (mod D)`, proves `(radNat D : ℤ) ∣ (m₁ - m₂)`. -/
theorem fqxy_chern_constant_twist (D N δ a₁ a₂ : ℕ) (m₁ m₂ : ℤ)
    (hD : 2 ≤ D) (ha₁N : a₁ ≤ N) (ha₂N : a₂ ≤ N)
    (hδ1 : 1 ≤ δ) (hδ₁ : δ ≤ a₁) (hδ₂ : δ ≤ a₂)
    (r : Fin a₁ → ℤ) (s : Fin a₂ → ℤ)
    (hr : ∀ i, (r i : ZMod D) = (m₁ : ZMod D))
    (hs : ∀ j, (s j : ZMod D) = (m₂ : ZMod D))
    (γK γQ γR : ℕ → ZMod D)
    (hK : IsChernSeq D N δ γK)
    (hQ : IsChernSeq D N (a₁ - δ) γQ)
    (hR : IsChernSeq D N (a₂ - δ) γR)
    (hE₁ : IsWhitneySum D N γK (filtrationChernSeq D r) γQ ∨
           IsWhitneySum D N γQ (filtrationChernSeq D r) γK)
    (hE₂ : IsWhitneySum D N γR (filtrationChernSeq D s) γK ∨
           IsWhitneySum D N γK (filtrationChernSeq D s) γR) :
    (radNat D : ℤ) ∣ (m₁ - m₂) := by sorry

/-- **Theorem 3.2(c) (`delta:zero`) — Pointwise Minimal-Model Rank Lower Bound:**
On a minimal free `A_u = κ[t]/(t^p)`-complex `0 → A^{a₁} →[d₀] A^β →[d₁] A^γ` (`p ≥ 3`)
with `t` annihilating `H^0 = ker d₀` and `H^1 = ker d₁ / im d₀`, if `β = a₁ + a₂` (`δ = 0`),
then `β ≤ γ`. -/
theorem delta_zero_pointwise_rank_le {κ : Type*} [Field κ] {p a₁ β γ : ℕ} (hp3 : 3 ≤ p)
    (d₀ : CyclicFree κ p a₁ →ₗ[κ] CyclicFree κ p β)
    (d₁ : CyclicFree κ p β →ₗ[κ] CyclicFree κ p γ)
    (hd₀_eq : IsCyclicEquiv d₀) (hd₀_min : IsMinimalCyclicMap d₀)
    (hd₁_eq : IsCyclicEquiv d₁) (hd₁_min : IsMinimalCyclicMap d₁)
    (hcomp : d₁.comp d₀ = 0)
    (ht_H0 : ∀ x ∈ LinearMap.ker d₀, cyclicT κ p a₁ x = 0)
    (ht_H1 : CyclicCohomKilledByT d₀ d₁)
    (hδ0 : β = a₁ + cyclicCohomDim d₀ d₁) :
    β ≤ γ := by sorry

/-- **Corollary 3.3 (`two:deg:sharp`) — Sharp Two-Degree Homology Divisibility:**
Under `p` prime, odd `n ≥ 3`, `d_0 = (n + 1)/2`, `p ∤ d_0`, `a ≥ 1`, if `𝒪^{⊕a}` and
`𝒪(p (m + 1)/2)^{⊕a}` have equal Chern classes in `ZMod (p d_0)` for `1 ≤ j ≤ a`, then
`d_0 ∣ binom(a, j) ((m + 1)/2)^j` (`1 ≤ j ≤ a`), `d_0 ∣ ((m + 1)/2)^a`, `rad(d_0) ∣ (m + 1)/2`,
and `m = 1` is impossible. -/
theorem two_deg_sharp_divisibility (p n a m : ℕ) [Fact p.Prime]
    (hn3 : 3 ≤ n) (hn_odd : n % 2 = 1) (_hm_odd : m % 2 = 1)
    (hp_ndvd : ¬ (p ∣ (n + 1) / 2))
    (ha : 1 ≤ a)
    (hchern : ∀ j : ℕ, 1 ≤ j → j ≤ a →
      filtrationChernSeq (p * ((n + 1) / 2)) (fun _ : Fin a => (0 : ℤ)) j =
      filtrationChernSeq (p * ((n + 1) / 2))
        (fun _ : Fin a => (p : ℤ) * (((m + 1) / 2 : ℕ) : ℤ)) j) :
    let d₀ := (n + 1) / 2
    (∀ j : ℕ, 1 ≤ j → j ≤ a → (d₀ : ℤ) ∣ (a.choose j : ℤ) * (((m + 1) / 2 : ℕ) : ℤ) ^ j) ∧
    (d₀ : ℤ) ∣ (((m + 1) / 2 : ℕ) : ℤ) ^ a ∧
    (radNat d₀ : ℤ) ∣ (((m + 1) / 2 : ℕ) : ℤ) ∧
    (m = 1 → False) := by sorry

/-- **Theorem 4.1 (`width4:alln`) — Width-`4n` Chern-Class & Height Arithmetic Core:**
For `p` prime, odd `n ≥ 3`, `d_0 = (n + 1)/2`, `p ∤ d_0`, `1 ≤ q ≤ b`, `c + s ≤ b^2`, and
`r > b^2 + 2b`, proves `r - c - s ≥ 2b + 1 ≥ 2q + 1 ≥ 3` and `¬ (p d_0 ∣ p^q)`. -/
theorem width4_alln_chern_core (p n b q c s r : ℕ) [Fact p.Prime]
    (hn3 : 3 ≤ n) (_hn_odd : n % 2 = 1) (hp_ndvd : ¬ (p ∣ (n + 1) / 2))
    (hq1 : 1 ≤ q) (hqb : q ≤ b) (hcs : c + s ≤ b ^ 2) (hr : b ^ 2 + 2 * b < r) :
    (2 * b + 1 ≤ r - c - s ∧ 2 * q + 1 ≤ 2 * b + 1 ∧ 3 ≤ 2 * q + 1) ∧
    ¬ (p * ((n + 1) / 2) ∣ p ^ q) := by sorry

/-- **Theorem 4.2 (`three:deg`) — Complete Pointwise Three-Term Complex Theorem:**
On a minimal 3-term free `A_u = κ[t]/(t^p)`-complex `0 → A^{a₁} →[d₀] A^{β₂} →[d₁] A^{a₃} → 0`
(`p ≥ 3`) with `t` killing `H^1, H^2, H^3`, proves `a₂ + (p - 1)(a₁ + a₃) = p β₂` and
impossibility of `β₂ = a₁ + a₂` with `1 ≤ a₁`. -/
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
    (β₂ = a₁ + a₂ → 1 ≤ a₁ → False) := by sorry

/-- **Theorem 4.2 & Corollary 4.3 (`width5:arbb`) — Height Threshold Arithmetic Inequalities:**
Proves `2⌊(b + 1)^2/4⌋ < 6⌊b^2/4⌋ + 2b + 1`, `b^2 + 2b + 1 ≤ 6⌊b^2/4⌋ + 2b + 5` (`b ≥ 1`),
and `r - c - 2 s_3 ≥ 2b + 1` whenever `r - c ≥ 6⌊b^2/4⌋ + 2b + 1` and `s_3 ≤ 3⌊b^2/4⌋`. -/
theorem width5_arbb_threshold_arithmetic (b c s₃ r : ℕ) :
    2 * ((b + 1) ^ 2 / 4) < 6 * (b ^ 2 / 4) + 2 * b + 1 ∧
    (1 ≤ b → b ^ 2 + 2 * b + 1 ≤ 6 * (b ^ 2 / 4) + 2 * b + 5) ∧
    (6 * (b ^ 2 / 4) + 2 * b + 1 ≤ r - c → s₃ ≤ 3 * (b ^ 2 / 4) →
      2 * b + 1 ≤ r - c - 2 * s₃) := by sorry

/-- **Proposition 4.4(b) (`sparse:four`) — Four-Term Minimal Free `A_u`-Complex with Interior Gap `a₂ = 0`:**
On a minimal 4-term free `A_u`-complex (`p ≥ 3`) with `t` killing `H^1, H^4` and `H^2 = 0`
(`ker d₁ = im d₀`), proves `β₂ = a₁`, `dim (im d₁) = a₁`, `a₃ + (p - 1) a₄ + a₁ = p β₃`,
`a₁ ≤ β₃`, and contradiction with `β₃ = a₃ + a₄` when `1 ≤ a₃`. -/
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
    (β₃ = a₃ + a₄ → 1 ≤ a₃ → False) := by sorry

/-- **Proposition 4.4(c) (`sparse:four`) — Four-Term Euler Characteristic & Symmetry Identity:**
On any minimal 4-term free `A_u`-complex (`p ≥ 3`) with `t` killing `H^1, H^4`, proves
`a₁ - a₂ + a₃ - a₄ = p (a₁ - β₂ + β₃ - a₄)`, and when `β₂ = a₁ + a₂`, `β₃ = a₃ + a₄`,
and `β₂ = β₃`, deduces `a₁ = a₄` and `a₂ = a₃`. -/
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
      β₂ = β₃ ∧ a₁ = a₄ ∧ a₂ = a₃) := by sorry

/-- **Proposition 4.4(c) (`sparse:four`) — Constant-Rank Four-Term Twist Obstruction:**
For `p` prime, `p ∤ d_0`, `a_2 ≥ 1`, if every `r i ∈ {p + 1, p}` and `a_2 ≤ modMatchCount q r 0`
for every prime `q ∣ p d_0`, then every prime `q ∣ d_0` satisfies `q ∣ (p + 1)`. -/
theorem four_term_twist_prime_dvd (p d₀ a₁ a₂ : ℕ) [Fact p.Prime]
    (hp_ndvd : ¬ (p ∣ d₀)) (ha₂ : 1 ≤ a₂)
    (r : Fin (a₁ + a₂) → ℤ)
    (hr : ∀ i : Fin (a₁ + a₂), r i = (p + 1 : ℕ) ∨ r i = (p : ℕ))
    (hmatch : ∀ (q : ℕ) [Fact q.Prime], q ∣ p * d₀ →
      a₂ ≤ modMatchCount q r (fun _ : Fin a₂ => (0 : ℤ))) :
    ∀ (q : ℕ), q.Prime → q ∣ d₀ → q ∣ (p + 1) := by sorry

/-- **Proposition 5.1 (`jump:phi`) — Canonical Pointwise Jump-Locus Map `Φ` and Rank Formula:**
On a minimal free `A_u = κ[t]/(t^p)`-complex `0 → A^{a₁} →[d₀] A^β →[d₁] A^γ` (`p ≥ 2`) with
`t` killing `H^0 = ker d₀` and `H^1 = ker d₁ / im d₀`, the canonical map
`Φ : (ker d₁ ⧸ im d₀) →ₗ[κ] (V₁ ⧸ t V₁)` satisfies:
`ker d₁ ∩ t V₁ = im d₀ ⊔ t^{p-1} V₁`, `dim (ker Φ) = β - a₁`, `dim (range Φ) = a₁ + a₂ - β`,
`max a₁ a₂ ≤ β ≤ a₁ + a₂`, and `Φ = 0 ↔ β = a₁ + a₂`. -/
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
    (Φ = 0 ↔ β = a₁ + a₂) := by sorry

/-- **Theorem 5.2 (`strict:en`) — Strict Eagon–Northcott Jump Algebraic Core:**
For `p ≥ 2`, odd `n`, `t ≤ B`, `c ≤ B`:
1. **(Part a, `c ≥ 2`):** for any `a₁, a₂, b'` with `a₁ + a₂ = t`, `a₁, a₂ ≥ 1`, `b' ≤ t (p - 1)`,
   and `n ≥ 2B - 1`, proves `¬ (p d_0 ∣ a_1 + b')`;
2. **(Height bound):** proves `r - c - 2 s_2 ≥ 2B + 1` above the height threshold;
3. **(Part b, `c = 1`):** for `n ≥ 2B + 1`, proves `¬ (d_0 ≤ t)` (without assuming `a₁ + a₂ = t` or `a₂ ≥ 1`). -/
theorem strict_en_picard_contradiction (p n B t c s₂ r : ℕ)
    (hp : 2 ≤ p) (_hn_odd : n % 2 = 1) (htB : t ≤ B) (_hcB : c ≤ B) :
    (∀ a₁ a₂ b' : ℕ, a₁ + a₂ = t → 1 ≤ a₁ → 1 ≤ a₂ → b' ≤ t * (p - 1) →
      2 * B - 1 ≤ n → ¬ (p * ((n + 1) / 2) ∣ a₁ + b')) ∧
    (c + 2 * ((B - c + 1) ^ 2 / 4) + 2 * (B ^ 2 / 4) + 2 * B + 1 ≤ r →
      s₂ ≤ (B - c + 1) ^ 2 / 4 + B ^ 2 / 4 →
      2 * B + 1 ≤ r - c - 2 * s₂) ∧
    (2 * B + 1 ≤ n → ¬ ((n + 1) / 2 ≤ t)) := by sorry

/-- **Lemma 5.3 (`porteous:det`) — Rational Closed Formula (Proved in Full):**
For all integers `1 ≤ v ≤ a_1` and `u : ℕ`,
`C(a_1, u, v) = ∏_{i : Fin u} ((a_1 + i)! * i!) / ((v + i)! * (a_1 - v + i)!)` in `ℚ`. -/
theorem porteous_det_exact_rat (a₁ u v : ℕ) (hv1 : 1 ≤ v) (hva : v ≤ a₁) :
    (porteousDet a₁ u v : ℚ) =
      ∏ i : Fin u,
        (((a₁ + i.val).factorial * (i.val).factorial : ℕ) : ℚ) /
          (((v + i.val).factorial * (a₁ - v + i.val).factorial : ℕ) : ℚ) := by sorry

/-- **Lemma 5.3 (`porteous:det`) — Cleared Identity, Positivity, and Boundary Case (Proved in Full):**
For all integers `1 ≤ v ≤ a_1` and `u : ℕ`, proves the cleared integer factorial identity,
`1 ≤ porteousDet a₁ u v`, and `v = a₁ → porteousDet a₁ u v = 1`. -/
theorem porteous_det_complete (a₁ u v : ℕ) (hv1 : 1 ≤ v) (hva : v ≤ a₁) :
    (porteousDet a₁ u v) * (∏ i : Fin u, (((v + i.val).factorial * (a₁ - v + i.val).factorial : ℕ) : ℤ)) =
      ∏ i : Fin u, (((a₁ + i.val).factorial * (i.val).factorial : ℕ) : ℤ) ∧
    1 ≤ porteousDet a₁ u v ∧
    (v = a₁ → porteousDet a₁ u v = 1) := by sorry

/-- **Theorem 5.4 (`porteous:sum`) — Exact `p`-Scaling Identity:**
For all `1 ≤ u`, `1 ≤ v`, and `p : ℕ`,
`det(binom(a_1, v + j - i) p^{v + j - i})_{0 ≤ i, j < u} = p^{u v} C(a_1, u, v)`. -/
theorem porteous_scaled_det (a₁ u v p : ℕ) (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) :
    (porteousScaledMatrix a₁ u v p).det = (p : ℤ) ^ (u * v) * porteousDet a₁ u v := by sorry

/-- **Theorem 5.4 (`porteous:sum`) — Universal `p`-Independent Porteous Obstruction:**
For prime `p`, odd `n`, `d_0 = (n + 1)/2`, `p ∤ d_0`, `1 ≤ a_1 ≤ B`, `β_max ≤ B`,
`a_1, a_2 ≤ β_max`, `k_0 = a_1 + a_2 - β_max ≥ 1`, if `p d_0` divides the `p`-scaled Porteous
determinant, then `d_0 ∣ C(a_1, u, v)`, `u = β_max - a_1 + 1 ≤ B - a_1 + 1`,
`u * v ≤ (B + 1)^2 / 4`, and `n > 2 * porteousMaxThreshold B` yields a contradiction. -/
theorem porteous_sum_obstruction (p n B a₁ a₂ β_max : ℕ) [Fact p.Prime]
    (_hn_odd : n % 2 = 1) (hp_ndvd : ¬ (p ∣ (n + 1) / 2))
    (ha₁1 : 1 ≤ a₁) (ha₁B : a₁ ≤ B) (hβB : β_max ≤ B)
    (ha₁β : a₁ ≤ β_max) (ha₂β : a₂ ≤ β_max)
    (hk₀ : 1 ≤ a₁ + a₂ - β_max)
    (hport : ((p * ((n + 1) / 2) : ℕ) : ℤ) ∣
      (porteousScaledMatrix a₁ (a₂ - (a₁ + a₂ - β_max) + 1)
        (a₁ - (a₁ + a₂ - β_max) + 1) p).det) :
    let d₀ := (n + 1) / 2
    let k₀ := a₁ + a₂ - β_max
    let u := a₂ - k₀ + 1
    let v := a₁ - k₀ + 1
    (d₀ : ℤ) ∣ porteousDet a₁ u v ∧
    u = β_max - a₁ + 1 ∧
    u ≤ B - a₁ + 1 ∧
    u * v ≤ (B + 1) ^ 2 / 4 ∧
    (2 * porteousMaxThreshold B < n → False) := by sorry

/-- **Theorem 6.1 (`j0:chern`) — Exact Truncated Negative-Binomial Identity:**
For every `a_1 ≥ 1`, `k : ℕ`, and `m ≤ k`, the `m`-th coefficient of
`(1 - X)^{a_1} · negBinomTruncPoly a_1 k` in `ℤ[X]` equals `1` if `m = 0` and `0` otherwise. -/
theorem j0_chern_negbinom_identity (a₁ k : ℕ) (ha₁ : 1 ≤ a₁) :
    ∀ m : ℕ, m ≤ k →
      (((1 - Polynomial.X : Polynomial ℤ) ^ a₁) * negBinomTruncPoly a₁ k).coeff m =
        if m = 0 then 1 else 0 := by sorry

/-- **Theorem 6.1 (`j0:chern`) — Localized Top-Chern Pushforward Bounds (Parts a & b):**
For `p ≥ 1`, `t ≥ 1`, `a_1 ≥ 1`, `a_1 + a_2 ≤ t`, `k = t - (a_1 + a_2) + 1`, `N 0 = 1`, and
`N i ≤ binom(t, i) (p - 1)^i` (`1 ≤ i ≤ k`), proves `binom(a_1 + k - 1, k) ≤ M_{a_1, k} ≤ S(t, a_1, k, p)`,
the `k = 1` refinement `M_{a_1, 1} = a_1 + N 1 ≤ t p - a_2`, Part (a) `d_0 ≤ S(t, a_1, k, p)`
(when `p` prime, `p ∤ d_0`, `p d_0 ∣ p^{a_1 a_2} M_{a_1, k}`), and Part (b)
`d_0 ≤ S(t, a_1, k, p) / p` (when `p d_0 ∣ M_{a_1, k}`). -/
theorem j0_chern_bounds (p d₀ t a₁ a₂ : ℕ) (N : ℕ → ℕ)
    (hp1 : 1 ≤ p) (ht1 : 1 ≤ t) (ha₁1 : 1 ≤ a₁) (hsum : a₁ + a₂ ≤ t)
    (hN0 : N 0 = 1)
    (hNi : ∀ i : ℕ, 1 ≤ i → i ≤ t - (a₁ + a₂) + 1 → N i ≤ t.choose i * (p - 1) ^ i) :
    let k := t - (a₁ + a₂) + 1
    ((a₁ + k - 1).choose k ≤ M_pushforward a₁ k N ∧
      M_pushforward a₁ k N ≤ S_bound t a₁ k p) ∧
    (a₁ + a₂ = t → M_pushforward a₁ 1 N = a₁ + N 1 ∧ M_pushforward a₁ 1 N ≤ t * p - a₂) ∧
    (p.Prime → ¬ (p ∣ d₀) → p * d₀ ∣ p ^ (a₁ * a₂) * M_pushforward a₁ k N →
      d₀ ∣ M_pushforward a₁ k N ∧ d₀ ≤ S_bound t a₁ k p) ∧
    (p * d₀ ∣ M_pushforward a₁ k N → d₀ ≤ S_bound t a₁ k p / p) := by sorry

/-- **Theorem 6.2(b) (`hier:elim`) — Complete Three-Case Hierarchical Elimination Core:**
For `B ≥ 3`, `1 ≤ m ≤ B - 2`, `p ≥ 1`, `B - m ≤ c ≤ B - 1`, `t ≤ B`, `1 ≤ a_1 ≤ t - c`
(Theorem 5.2(a)'s strict Eagon–Northcott jump), `a_1 + c - 1 ≤ β_max ≤ min(a_1 + a_2, t)`,
`a_2 ≤ β_max`, `s_2 ≤ a_1^2/4 + a_2^2/4` (Schur–Jacobson), `r ≥ R_hier B m`, and
`d_0 > D_hier B m p`, derives `s_2 ≤ m^2/4 + B^2/4` and establishes all height bounds,
index bounds, and contradictions against `d_0` in all three cases. -/
theorem hier_elim_general_cases (B m p d₀ c r t a₁ a₂ β_max s₂ : ℕ)
    (hB3 : 3 ≤ B) (hm1 : 1 ≤ m) (_hmB : m ≤ B - 2) (_hp1 : 1 ≤ p)
    (hc_lo : B - m ≤ c) (_hc_hi : c ≤ B - 1)
    (htB : t ≤ B) (ha₁1 : 1 ≤ a₁) (ha₁_tc : a₁ ≤ t - c)
    (hβ_lo : a₁ + c - 1 ≤ β_max) (ha₂β : a₂ ≤ β_max) (hβ_a : β_max ≤ a₁ + a₂) (hβ_t : β_max ≤ t)
    (hs₂_sj : s₂ ≤ a₁ ^ 2 / 4 + a₂ ^ 2 / 4)
    (hr : R_hier B m ≤ r) (hd₀ : D_hier B m p < d₀) :
    (β_max < a₁ + a₂ →
      let k₀ := a₁ + a₂ - β_max
      let u := a₂ - k₀ + 1
      let v := a₁ - k₀ + 1
      u * v ≤ a₁ * (B - a₁ + 1) ∧
      2 * (u * v) + 1 ≤ r - c - 2 * s₂ ∧
      ¬ (d₀ ≤ porteousDetNat a₁ u v)) ∧
    (a₁ + a₂ = β_max → a₂ = c - 1 →
      let k := t - (a₁ + a₂) + 1
      1 ≤ k ∧ k ≤ m + 2 - a₁ ∧
      2 * k + 1 ≤ r - c - 2 * s₂ ∧
      ¬ (d₀ ≤ S_bound t a₁ k p / p)) ∧
    (a₁ + a₂ = β_max → c ≤ a₂ →
      let k := t - (a₁ + a₂) + 1
      1 ≤ k ∧ k ≤ m + 1 - a₁ ∧
      a₁ * a₂ + k ≤ a₁ * (B - a₁ + 1) ∧
      2 * (a₁ * a₂ + k) + 1 ≤ r - c - 2 * s₂ ∧
      ¬ (d₀ ≤ S_bound t a₁ k p)) := by sorry

/-- **Theorem 6.2(a) (`hier:elim`) — Exact Linear-in-`p` Bound at `m = 1`, `B ≥ 3`:**
For every `B ≥ 3` and `p ≥ 3`, proves `S(B, 1, 1, p) < binom(B, 2) p`,
`S(B, 1, 2, p) < binom(B, 2) p^2`, `D_hier(B, 1, p) ≤ binom(B, 2) p`, and
`R_hier(B, 1) = 3B + 2 + 2⌊B^2/4⌋`. -/
theorem hier_elim_linear_m1 (B p : ℕ) (hB3 : 3 ≤ B) (hp3 : 3 ≤ p) :
    S_bound B 1 1 p < B.choose 2 * p ∧
    S_bound B 1 2 p < B.choose 2 * p ^ 2 ∧
    D_hier B 1 p ≤ B.choose 2 * p ∧
    R_hier B 1 = 3 * B + 2 + 2 * (B ^ 2 / 4) := by sorry

/-- **Remark 6.3 (`hier:compare`) — Exact Numerical Evaluation at `B = 6, p = 11`:**
Proves `D_hier(6, 0, 11) = 5`, `D_hier(6, 1, 11) = 141`, `D_hier(6, 2, 11) = 1960`, and
`D_hier(6, 3, 11) = 21561`. -/
theorem hier_compare_B6_p11 :
    D_hier 6 0 11 = 5 ∧
    D_hier 6 1 11 = 141 ∧
    D_hier 6 2 11 = 1960 ∧
    D_hier 6 3 11 = 21561 := by sorry

/-- **Theorem 7.1 (`twoblock:prop`) — Even Step Divisibility Elimination (`k = 2ℓ - 1 → 2ℓ`):**
For any prime `p`, `ℓ ≥ 1`, `d_0 ≥ 1`, with `d_0 ∤ ℓ(ℓ p + 1)` and `d_0 ∤ (ℓ + 1)(ℓ p + 1)`
(no `p ∤ d_0` hypothesis), eliminates all four obstruction branches (`a = 2`, `a = 1` with
`J = ∅`, `J = Ω'`, and proper nonempty `J` with finite component degrees `1 ≤ deg_i ≤ p - 1`). -/
theorem twoblock_even_step_elim (p ℓ d₀ : ℕ) [Fact p.Prime]
    (hℓ1 : 1 ≤ ℓ) (hd₀1 : 1 ≤ d₀)
    (hnd1 : ¬ (d₀ ∣ ℓ * (ℓ * p + 1)))
    (hnd2 : ¬ (d₀ ∣ (ℓ + 1) * (ℓ * p + 1))) :
    ¬ (p * d₀ ∣ (ℓ * p + 1) ^ 2) ∧
    ¬ (p * d₀ ∣ (ℓ * p + 1)) ∧
    (∀ b' : ℕ, b' ≤ 2 * (p - 1) → ¬ (p * d₀ ∣ ℓ * p + b')) ∧
    (∀ {ι : Type} [Fintype ι] [Nonempty ι] (m deg : ι → ℕ) (b' : ℕ),
      b' ≤ 2 * (p - 1) →
      (∀ i : ι, 1 ≤ deg i ∧ deg i ≤ p - 1) →
      (∀ i : ι, p * d₀ ∣ (ℓ * p + b') * deg i) →
      ((∑ i : ι, m i * deg i : ℕ) : ZMod (p * d₀)) = ((ℓ * p + 1 : ℕ) : ZMod (p * d₀)) →
      False) := by sorry

/-- **Theorem 7.1 (`twoblock:prop`) — Odd Step Divisibility Elimination (`k = 2ℓ → 2ℓ + 1`):**
For any odd prime `p ≥ 3`, `ℓ ≥ 1`, `d_0 ≥ 1`, with `d_0 ∤ (ℓ + 1)(ℓ p + 1)` and
`d_0 ∤ (ℓ + 1)^2 p` (no `p ∤ d_0` hypothesis), eliminates all four obstruction branches. -/
theorem twoblock_odd_step_elim (p ℓ d₀ : ℕ) [Fact p.Prime]
    (hp3 : 3 ≤ p) (hℓ1 : 1 ≤ ℓ) (hd₀1 : 1 ≤ d₀)
    (hnd2 : ¬ (d₀ ∣ (ℓ + 1) * (ℓ * p + 1)))
    (hnd3 : ¬ (d₀ ∣ (ℓ + 1) ^ 2 * p)) :
    ¬ (p * d₀ ∣ ((ℓ + 1) * p) ^ 2) ∧
    ¬ (p * d₀ ∣ (ℓ + 1) * p) ∧
    (∀ b' : ℕ, b' ≤ 2 * (p - 1) → ¬ (p * d₀ ∣ ℓ * p + 1 + b')) ∧
    (∀ {ι : Type} [Fintype ι] [Nonempty ι] (m deg : ι → ℕ) (b' : ℕ),
      b' ≤ 2 * (p - 1) →
      (∀ i : ι, 1 ≤ deg i ∧ deg i ≤ p - 1) →
      (∀ i : ι, p * d₀ ∣ (ℓ * p + 1 + b') * deg i) →
      ((∑ i : ι, m i * deg i : ℕ) : ZMod (p * d₀)) = (((ℓ + 1) * p : ℕ) : ZMod (p * d₀)) →
      False) := by sorry

/-- **Theorem 7.1 (`twoblock:prop`) — Two-Ended Meeting Step:**
If `H_zero` holds for `1 ≤ j ≤ 2L + 1` from both ends, odd `m ≥ 1`, `d_0 > 2L + 2`, and total
interior vanishing forces `d_0 ∣ (m + 1) / 2`, then `4L + 4 ≤ m`. -/
theorem twoblock_both_ends_width (L m d₀ : ℕ) (H_zero : ℕ → Prop)
    (hm1 : 1 ≤ m) (_hm_odd : m % 2 = 1) (hd₀ : 2 * L + 2 < d₀)
    (hbot : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * L + 1 → H_zero j)
    (htop : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * L + 1 → H_zero (m - j))
    (htwo : (∀ j : ℕ, 1 ≤ j → j < m → H_zero j) → d₀ ∣ (m + 1) / 2) :
    4 * L + 4 ≤ m := by sorry

/-- **Theorem 7.1(b) (`twoblock:prop`) — Width-`8n` Specialization (`L = 1`):**
For any `p` and odd `n ≥ 9`, putting `d_0 = (n + 1)/2`, if `d_0 ∤ 2(p + 1)` and `d_0 ∤ 4p`,
then `d_0 > 4` and `TwoBlockDivAvoids 1 p d_0`. -/
theorem twoblock_width_8n_L1 (p n : ℕ) (hn9 : 9 ≤ n) (_hn_odd : n % 2 = 1)
    (h1 : ¬ ((n + 1) / 2 ∣ 2 * (p + 1)))
    (h2 : ¬ ((n + 1) / 2 ∣ 4 * p)) :
    2 * 1 + 2 < (n + 1) / 2 ∧ TwoBlockDivAvoids 1 p ((n + 1) / 2) := by sorry

end ChernPoly
