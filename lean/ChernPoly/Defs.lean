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
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section
noncomputable section

namespace ChernPoly

/-! # Core Definitions for Polynomial-Degree Bounded-Norm Cases of Carlsson's Conjecture

All definitions referenced by the compared statements for version 1 of
*Carlsson's (1986) Rank Conjecture Holds in Polynomial-Degree Bounded-Norm Cases*
live in this single file.
-/

/-! ## Section 2: Universal Frobenius-root polynomials and homogeneous ideals -/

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

/-! ## Section 3: Radical, truncated Whitney Chern-class sequences, and homogeneous `𝔽_q[X, Y]` Chern polynomials -/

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

/-! ## Sections 3–5: Finite free modules and minimal complexes over `A_u = κ[t]/(t^p)` -/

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

/-! ## Section 5: Pascal–Vandermonde Porteous matrix and `p`-independent threshold -/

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

/-! ## Section 6: Localized top-Chern sums `S`, `M`, and hierarchical bounds `D_hier`, `R_hier` -/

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

/-! ## Section 7: Two-block propagation divisibility avoidance -/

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

end ChernPoly
