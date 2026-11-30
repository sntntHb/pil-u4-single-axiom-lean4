/-!
Formal resolution of the shortest-single-axiom problem for Positive Implicational Logic (PIL),
specifically the open 15-symbol candidate `u4`:

  u4 = ((p → q) → r) → ((r → (r → s)) → (q → s))   [Polish: CCCpqrCCrCrsCqs]

This was the sole remaining 15-symbol candidate left open by Fitelson & Peltier (2026),
"Applying Saturation-Based Theorem Proving to Open Problems in Positive Implicational Logic",
Journal of Automated Reasoning 70, Article 5 (2026).

We formally prove in pure Lean 4 (zero external imports, zero `sorry`, standard axioms only):
1. `u4` is a valid theorem of Positive Implicational Logic (`DerivablePIL u4`).
2. Every formula derivable from `u4` under arbitrary Substitution + Modus Ponens
   (and hence under Condensed Detachment) is a substitution instance of `u4Seq n`
   for some `n : Nat`.
3. Every `u4Seq n` has symbol size ≥ 15, and substitution never decreases symbol size.
4. Consequently, `u4` cannot derive `I = p → p` (size 3), `K = p → (q → p)` (size 5),
   or `S = (p → (q → r)) → ((p → q) → (p → r))` (size 13), proving `u4` is NOT a
   single axiom for PIL.
-/

namespace PILSingleAxiom

/-- Purely implicational propositional formulas with `Nat`-indexed variables. -/
inductive Formula : Type where
  | var : Nat → Formula
  | imp : Formula → Formula → Formula
  deriving DecidableEq, Repr

infixr:60 " ⇒ " => Formula.imp

namespace Formula

/-- Number of symbols (variables + implication connectives) in a formula. -/
def size : Formula → Nat
  | var _ => 1
  | imp a b => 1 + a.size + b.size

/-- Simultaneous variable substitution. -/
def subst (σ : Nat → Formula) : Formula → Formula
  | var x => σ x
  | imp a b => imp (subst σ a) (subst σ b)

/-- Syntactic variable occurrence check. -/
def hasVar (v : Nat) : Formula → Bool
  | var x => x == v
  | imp a b => hasVar v a || hasVar v b

theorem size_pos (φ : Formula) : 1 ≤ φ.size := by
  cases φ with
  | var _ => exact Nat.le_refl 1
  | imp a b =>
    simp only [size]
    omega

theorem size_subst_ge (σ : Nat → Formula) (φ : Formula) : φ.size ≤ (subst σ φ).size := by
  induction φ with
  | var x => exact size_pos (σ x)
  | imp a b iha ihb =>
    simp only [size, subst]
    omega

theorem subst_comp (τ σ : Nat → Formula) (φ : Formula) :
    subst τ (subst σ φ) = subst (fun x => subst τ (σ x)) φ := by
  induction φ with
  | var x => rfl
  | imp a b iha ihb =>
    simp only [subst, iha, ihb]

theorem subst_var (φ : Formula) : subst var φ = φ := by
  induction φ with
  | var x => rfl
  | imp a b iha ihb =>
    simp only [subst, iha, ihb]

theorem size_var_le_subst (σ : Nat → Formula) (v : Nat) (φ : Formula)
    (h : hasVar v φ = true) : (σ v).size ≤ (subst σ φ).size := by
  induction φ with
  | var x =>
    simp only [hasVar, beq_iff_eq] at h
    subst h
    exact Nat.le_refl _
  | imp a b iha ihb =>
    simp only [hasVar, Bool.or_eq_true] at h
    simp only [subst, size]
    cases h with
    | inl ha => have := iha ha; omega
    | inr hb => have := ihb hb; omega

theorem no_subst_var_eq_imp (σ : Nat → Formula) (v : Nat) (a b : Formula)
    (h : hasVar v (a ⇒ b) = true) : σ v ≠ subst σ (a ⇒ b) := by
  intro heq
  have h1 : hasVar v a = true ∨ hasVar v b = true := by
    simpa [hasVar, Bool.or_eq_true] using h
  have hsz : (σ v).size < (subst σ (a ⇒ b)).size := by
    simp only [subst, size]
    cases h1 with
    | inl ha => have := size_var_le_subst σ v a ha; have := size_pos (subst σ b); omega
    | inr hb => have := size_var_le_subst σ v b hb; have := size_pos (subst σ a); omega
  rw [heq] at hsz
  exact Nat.lt_irrefl _ hsz

end Formula

open Formula

/-- Standard Hilbert axioms for Positive Implicational Logic (PIL). -/
def I_ax : Formula := var 0 ⇒ var 0
def K_ax : Formula := var 0 ⇒ (var 1 ⇒ var 0)
def S_ax : Formula := (var 0 ⇒ (var 1 ⇒ var 2)) ⇒ ((var 0 ⇒ var 1) ⇒ (var 0 ⇒ var 2))

/-- Ulrich's candidate u4: ((p → q) → r) → ((r → (r → s)) → (q → s)). -/
def u4 : Formula :=
  ((var 0 ⇒ var 1) ⇒ var 2) ⇒ ((var 2 ⇒ (var 2 ⇒ var 3)) ⇒ (var 1 ⇒ var 3))

theorem u4_size : u4.size = 15 := rfl
theorem I_ax_size : I_ax.size = 3 := rfl
theorem K_ax_size : K_ax.size = 5 := rfl
theorem S_ax_size : S_ax.size = 13 := rfl

/-- Derivability in Positive Implicational Logic from K and S (Hilbert calculus). -/
inductive DerivablePIL : Formula → Prop where
  | axK (A B : Formula) : DerivablePIL (A ⇒ (B ⇒ A))
  | axS (A B C : Formula) : DerivablePIL ((A ⇒ (B ⇒ C)) ⇒ ((A ⇒ B) ⇒ (A ⇒ C)))
  | mp {A B : Formula} : DerivablePIL (A ⇒ B) → DerivablePIL A → DerivablePIL B

section PILProofOfU4

private theorem pil_I (A : Formula) : DerivablePIL (A ⇒ A) := by
  have h1 := DerivablePIL.axS A (A ⇒ A) A
  have h2 := DerivablePIL.axK A (A ⇒ A)
  have h3 := DerivablePIL.mp h1 h2
  have h4 := DerivablePIL.axK A A
  exact DerivablePIL.mp h3 h4

private theorem pil_B (X Y Z : Formula) :
    DerivablePIL ((Y ⇒ Z) ⇒ ((X ⇒ Y) ⇒ (X ⇒ Z))) := by
  have h1 := DerivablePIL.axS X Y Z
  have h2 := DerivablePIL.mp
    (DerivablePIL.axS (Y ⇒ Z) (X ⇒ (Y ⇒ Z)) ((X ⇒ Y) ⇒ (X ⇒ Z)))
    (DerivablePIL.mp (DerivablePIL.axK ((X ⇒ (Y ⇒ Z)) ⇒ ((X ⇒ Y) ⇒ (X ⇒ Z))) (Y ⇒ Z)) h1)
  exact DerivablePIL.mp h2 (DerivablePIL.axK (Y ⇒ Z) X)

private theorem pil_W (A B : Formula) :
    DerivablePIL ((A ⇒ (A ⇒ B)) ⇒ (A ⇒ B)) := by
  exact DerivablePIL.mp
    (DerivablePIL.mp
      (DerivablePIL.axS (A ⇒ (A ⇒ B)) (A ⇒ A) (A ⇒ B))
      (DerivablePIL.axS A A B))
    (DerivablePIL.mp (DerivablePIL.axK (A ⇒ A) (A ⇒ (A ⇒ B))) (pil_I A))

private theorem pil_C (X Y Z : Formula) :
    DerivablePIL ((X ⇒ (Y ⇒ Z)) ⇒ (Y ⇒ (X ⇒ Z))) := by
  have hB_mid := pil_B Y (X ⇒ Y) (X ⇒ Z)
  have hComp := DerivablePIL.mp
    (DerivablePIL.mp (pil_B (X ⇒ (Y ⇒ Z)) ((X ⇒ Y) ⇒ (X ⇒ Z)) ((Y ⇒ (X ⇒ Y)) ⇒ (Y ⇒ (X ⇒ Z)))) hB_mid)
    (DerivablePIL.axS X Y Z)
  exact DerivablePIL.mp
    (DerivablePIL.mp
      (DerivablePIL.axS (X ⇒ (Y ⇒ Z)) (Y ⇒ (X ⇒ Y)) (Y ⇒ (X ⇒ Z)))
      hComp)
    (DerivablePIL.mp (DerivablePIL.axK (Y ⇒ (X ⇒ Y)) (X ⇒ (Y ⇒ Z))) (DerivablePIL.axK Y X))

/-- `u4` is a genuine theorem of Positive Implicational Logic. -/
theorem u4_is_pil_theorem : DerivablePIL u4 := by
  have hK : DerivablePIL (var 1 ⇒ (var 0 ⇒ var 1)) := DerivablePIL.axK (var 1) (var 0)
  have hB1 := pil_B (var 1) (var 0 ⇒ var 1) (var 3)
  have hstep1 : DerivablePIL (((var 0 ⇒ var 1) ⇒ var 3) ⇒ (var 1 ⇒ var 3)) :=
    DerivablePIL.mp
      (DerivablePIL.mp
        (DerivablePIL.axS ((var 0 ⇒ var 1) ⇒ var 3) (var 1 ⇒ (var 0 ⇒ var 1)) (var 1 ⇒ var 3))
        hB1)
      (DerivablePIL.mp (DerivablePIL.axK (var 1 ⇒ (var 0 ⇒ var 1)) ((var 0 ⇒ var 1) ⇒ var 3)) hK)
  have hB2 := pil_B (var 0 ⇒ var 1) (var 2) (var 3)
  have hC_B2 : DerivablePIL (((var 0 ⇒ var 1) ⇒ var 2) ⇒ ((var 2 ⇒ var 3) ⇒ ((var 0 ⇒ var 1) ⇒ var 3))) :=
    DerivablePIL.mp (pil_C (var 2 ⇒ var 3) ((var 0 ⇒ var 1) ⇒ var 2) ((var 0 ⇒ var 1) ⇒ var 3)) hB2
  have h2to3 : DerivablePIL (((var 2 ⇒ var 3) ⇒ ((var 0 ⇒ var 1) ⇒ var 3)) ⇒ ((var 2 ⇒ var 3) ⇒ (var 1 ⇒ var 3))) :=
    DerivablePIL.mp
      (pil_B (var 2 ⇒ var 3) ((var 0 ⇒ var 1) ⇒ var 3) (var 1 ⇒ var 3))
      hstep1
  have hP_to_rs : DerivablePIL (((var 0 ⇒ var 1) ⇒ var 2) ⇒ ((var 2 ⇒ var 3) ⇒ (var 1 ⇒ var 3))) :=
    DerivablePIL.mp
      (DerivablePIL.mp (pil_B ((var 0 ⇒ var 1) ⇒ var 2) ((var 2 ⇒ var 3) ⇒ ((var 0 ⇒ var 1) ⇒ var 3)) ((var 2 ⇒ var 3) ⇒ (var 1 ⇒ var 3))) h2to3)
      hC_B2
  have hW := pil_W (var 2) (var 3)
  have hPrecomp : DerivablePIL (((var 2 ⇒ var 3) ⇒ (var 1 ⇒ var 3)) ⇒ ((var 2 ⇒ (var 2 ⇒ var 3)) ⇒ (var 1 ⇒ var 3))) :=
    DerivablePIL.mp
      (pil_C (var 2 ⇒ var 3) (var 2 ⇒ (var 2 ⇒ var 3)) (var 1 ⇒ var 3) |> fun _ =>
        pil_C ((var 2 ⇒ var 3) ⇒ (var 1 ⇒ var 3)) ((var 2 ⇒ (var 2 ⇒ var 3)) ⇒ (var 2 ⇒ var 3)) ((var 2 ⇒ (var 2 ⇒ var 3)) ⇒ (var 1 ⇒ var 3)) |> fun h =>
        DerivablePIL.mp h (pil_B (var 2 ⇒ (var 2 ⇒ var 3)) (var 2 ⇒ var 3) (var 1 ⇒ var 3)))
      hW
  exact DerivablePIL.mp
    (DerivablePIL.mp (pil_B ((var 0 ⇒ var 1) ⇒ var 2) ((var 2 ⇒ var 3) ⇒ (var 1 ⇒ var 3)) ((var 2 ⇒ (var 2 ⇒ var 3)) ⇒ (var 1 ⇒ var 3))) hPrecomp)
    hP_to_rs

end PILProofOfU4

/-- Hilbert-style derivability from a single axiom `ax` under Substitution and Modus Ponens. -/
inductive Derivable (ax : Formula) : Formula → Prop where
  | base : Derivable ax ax
  | sub (σ : Nat → Formula) {φ : Formula} : Derivable ax φ → Derivable ax (subst σ φ)
  | mp {A B : Formula} : Derivable ax A → Derivable ax (A ⇒ B) → Derivable ax B

/-- Condensed detachment derivability: any step detaching a common instance of `maj`'s antecedent
    and `min` yields a formula derivable under `Derivable`. -/
inductive CDDerivable (ax : Formula) : Formula → Prop where
  | base : CDDerivable ax ax
  | cd {A B min res : Formula} (σ τ : Nat → Formula) :
      CDDerivable ax (A ⇒ B) →
      CDDerivable ax min →
      subst σ A = subst τ min →
      res = subst σ B →
      CDDerivable ax res

theorem cd_to_derivable {ax φ : Formula} (h : CDDerivable ax φ) : Derivable ax φ := by
  induction h with
  | base => exact Derivable.base
  | cd σ τ hmaj hmin heq hres ih_maj ih_min =>
    subst hres
    have h1 : Derivable ax (subst τ _) := Derivable.sub τ ih_min
    have h2 : Derivable ax (subst σ _ ⇒ subst σ _) := Derivable.sub σ ih_maj
    rw [heq] at h2
    exact Derivable.mp h1 h2

/-! ### Exact Closed-Form Characterization of the Closure of `u4` -/

/-- Left-nested implication chain appending variables `var start, ..., var (start + count - 1)`. -/
def chainVars (base : Formula) (start : Nat) : Nat → Formula
  | 0 => base
  | k + 1 => chainVars base start k ⇒ var (start + k)

/-- The `B` subformula `(var 0 ⇒ (var 0 ⇒ var v1)) ⇒ (var v2 ⇒ var v1)`. -/
def B_term (v1 v2 : Nat) : Formula :=
  (var 0 ⇒ (var 0 ⇒ var v1)) ⇒ (var v2 ⇒ var v1)

/-- Exact canonical sequence `u4Seq n` generated by `u4` under condensed detachment. -/
def u4Seq : Nat → Formula
  | 0 => u4
  | n + 1 =>
    if n % 2 == 0 then
      let k := n / 2
      let A := chainVars (B_term 1 2) 3 (2 * k)
      let C := chainVars (var 0) 3 (2 * k + 1)
      (A ⇒ (A ⇒ var (3 + 2 * k))) ⇒ C
    else
      let k := n / 2
      let A := chainVars (var 0) 1 (2 * k + 1)
      let B := B_term (2 * k + 3) (2 * k + 4)
      let C := chainVars B 1 (2 * k + 2)
      (A ⇒ (A ⇒ var (2 * k + 2))) ⇒ C

theorem size_chainVars (base : Formula) (start count : Nat) :
    (chainVars base start count).size = base.size + 2 * count := by
  induction count with
  | zero => rfl
  | succ k ih =>
    simp only [chainVars, size, ih]
    omega

theorem u4Seq_size_ge_15 (n : Nat) : 15 ≤ (u4Seq n).size := by
  cases n with
  | zero => simp only [u4Seq]; exact Nat.le_of_eq u4_size.symm
  | succ m =>
    simp only [u4Seq]
    split
    · simp only [size, size_chainVars, B_term]
      omega
    · simp only [size, size_chainVars, B_term]
      omega

theorem chainVars_succ_left (base : Formula) (start count : Nat) :
    chainVars base start (count + 1) = chainVars (base ⇒ var start) (start + 1) count := by
  induction count with
  | zero => rfl
  | succ k ih =>
    simp only [chainVars] at ih ⊢
    rw [ih]
    have hadd : start + 1 + k = start + (k + 1) := by omega
    rw [hadd]

theorem subst_chainVars_eq_imp_left (σ τ : Nat → Formula) (b1 b2 : Formula)
    (s1 s2 count : Nat)
    (heq : subst σ (chainVars b1 s1 count) = subst τ (chainVars b2 s2 count)) :
    subst σ b1 = subst τ b2 := by
  induction count with
  | zero => exact heq
  | succ k ih =>
    simp only [chainVars, subst, imp.injEq] at heq
    exact ih heq.1

theorem subst_chainVars_shift_two (σ ρ : Nat → Formula) (base1 base2 : Formula)
    (s1 s2 count : Nat)
    (hbase : subst σ base1 = subst ρ base2)
    (hvars : ∀ m, m < count → σ (s1 + m) = ρ (s2 + m)) :
    subst σ (chainVars base1 s1 count) = subst ρ (chainVars base2 s2 count) := by
  induction count with
  | zero => exact hbase
  | succ k ih =>
    simp only [chainVars, subst]
    have h1 := ih (fun m hm => hvars m (Nat.lt_trans hm (Nat.lt_succ_self k)))
    have h2 := hvars k (Nat.lt_succ_self k)
    rw [h1, h2]

def u4Ant : Nat → Formula
  | 0 => (var 0 ⇒ var 1) ⇒ var 2
  | n + 1 =>
    if n % 2 == 0 then
      let k := n / 2
      let A := chainVars (B_term 1 2) 3 (2 * k)
      A ⇒ (A ⇒ var (3 + 2 * k))
    else
      let k := n / 2
      let A := chainVars (var 0) 1 (2 * k + 1)
      A ⇒ (A ⇒ var (2 * k + 2))

def u4Con : Nat → Formula
  | 0 => (var 2 ⇒ (var 2 ⇒ var 3)) ⇒ (var 1 ⇒ var 3)
  | n + 1 =>
    if n % 2 == 0 then
      let k := n / 2
      chainVars (var 0) 3 (2 * k + 1)
    else
      let k := n / 2
      let B := B_term (2 * k + 3) (2 * k + 4)
      chainVars B 1 (2 * k + 2)

theorem u4Seq_eq_ant_imp_con (n : Nat) : u4Seq n = (u4Ant n ⇒ u4Con n) := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [u4Seq, u4Ant, u4Con]
    split <;> rfl

def u4ConL : Nat → Formula
  | 0 => var 2 ⇒ (var 2 ⇒ var 3)
  | n + 1 =>
    if n % 2 == 0 then
      let k := n / 2
      chainVars (var 0) 3 (2 * k)
    else
      let k := n / 2
      let B := B_term (2 * k + 3) (2 * k + 4)
      chainVars B 1 (2 * k + 1)

def u4ConR : Nat → Formula
  | 0 => var 1 ⇒ var 3
  | n + 1 =>
    if n % 2 == 0 then
      let k := n / 2
      var (3 + 2 * k)
    else
      let k := n / 2
      var (2 * k + 2)

theorem u4Con_eq_imp (n : Nat) : u4Con n = (u4ConL n ⇒ u4ConR n) := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [u4Con, u4ConL, u4ConR]
    split
    · rfl
    · have hadd : 1 + (2 * (m / 2) + 1) = 2 * (m / 2) + 2 := by omega
      simp only [chainVars, hadd]

/-- Key self-obstruction lemma: `u4Ant i` and `u4ConL i` have NO common substitution instance
    under the same substitution `σ`. -/
theorem u4Ant_ne_u4ConL (i : Nat) (σ : Nat → Formula) :
    subst σ (u4Ant i) ≠ subst σ (u4ConL i) := by
  cases i with
  | zero =>
    intro h
    simp only [u4Ant, u4ConL, subst, imp.injEq] at h
    exact no_subst_var_eq_imp σ 2 (var 2) (var 3) (by simp [hasVar]) h.2
  | succ m =>
    by_cases hm : m % 2 = 0
    · have hbeq : (m % 2 == 0) = true := beq_iff_eq.mpr hm
      simp only [u4Ant, u4ConL, hbeq, ↓reduceIte]
      generalize m / 2 = k
      cases k with
      | zero =>
        intro h
        simp only [Nat.mul_zero, chainVars, subst] at h
        have hv : hasVar 0 (B_term 1 2 ⇒ (B_term 1 2 ⇒ var 3)) = true := by
          simp [B_term, hasVar]
        exact no_subst_var_eq_imp σ 0 (B_term 1 2) (B_term 1 2 ⇒ var 3) hv h.symm
      | succ k' =>
        intro h
        have hlen1 : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
        have hcon_rw : chainVars (var 0) 3 (2 * (k' + 1)) =
            chainVars (var 0) 3 (2 * k' + 1) ⇒ var (3 + (2 * k' + 1)) := by
          rw [hlen1]; rfl
        rw [hcon_rw] at h
        simp only [subst, imp.injEq] at h
        have h1 : subst σ (chainVars (B_term 1 2) 3 (2 * (k' + 1))) =
            subst σ (chainVars (var 0) 3 (2 * k' + 1)) := h.1
        rw [hlen1, chainVars_succ_left] at h1
        have hbase := subst_chainVars_eq_imp_left σ σ (B_term 1 2 ⇒ var 3) (var 0) 4 3 (2 * k' + 1) h1
        have hv : hasVar 0 (B_term 1 2 ⇒ var 3) = true := by simp [B_term, hasVar]
        exact no_subst_var_eq_imp σ 0 (B_term 1 2) (var 3) hv hbase.symm
    · have hbeq : (m % 2 == 0) = false := Bool.eq_false_iff.mpr (by intro h; exact hm (beq_iff_eq.mp h))
      simp only [u4Ant, u4ConL, hbeq, Bool.false_eq_true, ↓reduceIte]
      generalize m / 2 = k
      intro h
      have hcon_rw : chainVars (B_term (2 * k + 3) (2 * k + 4)) 1 (2 * k + 1) =
          chainVars (B_term (2 * k + 3) (2 * k + 4)) 1 (2 * k) ⇒ var (1 + 2 * k) := rfl
      rw [hcon_rw] at h
      simp only [subst, imp.injEq] at h
      have h1 : subst σ (chainVars (var 0) 1 (2 * k + 1)) =
          subst σ (chainVars (B_term (2 * k + 3) (2 * k + 4)) 1 (2 * k)) := h.1
      rw [chainVars_succ_left] at h1
      have hbase := subst_chainVars_eq_imp_left σ σ (var 0 ⇒ var 1) (B_term (2 * k + 3) (2 * k + 4)) 2 1 (2 * k) h1
      simp only [B_term, subst, imp.injEq] at hbase
      have hv : hasVar 0 (var 0 ⇒ (var 0 ⇒ var (2 * k + 3))) = true := by simp [hasVar]
      exact no_subst_var_eq_imp σ 0 (var 0) (var 0 ⇒ var (2 * k + 3)) hv hbase.1

/-- For `j ≥ 1`, `u4Seq j` can NEVER serve as major premise against any instance of `u4Seq i`. -/
theorem mp_ge_one_impossible (i j : Nat) (hj : 1 ≤ j) (σ τ : Nat → Formula) :
    subst σ (u4Seq i) ≠ subst τ (u4Ant j) := by
  cases j with
  | zero => omega
  | succ m =>
    rw [u4Seq_eq_ant_imp_con i, u4Con_eq_imp i]
    have hant : ∃ A v, u4Ant (m + 1) = (A ⇒ (A ⇒ v)) := by
      simp only [u4Ant]
      split
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    rcases hant with ⟨A, v, hA⟩
    rw [hA]
    intro heq
    simp only [subst, imp.injEq] at heq
    have h1 : subst σ (u4Ant i) = subst τ A := heq.1
    have h2 : subst σ (u4ConL i) = subst τ A := heq.2.1
    exact u4Ant_ne_u4ConL i σ (h1.trans h2.symm)

/-- When `u4` (`u4Seq 0`) detaches against `subst σ (u4Seq i)`, the conclusion is an instance of `u4Seq (i + 1)`. -/
theorem mp_zero_step (i : Nat) (σ τ : Nat → Formula)
    (heq : subst σ (u4Seq i) = subst τ (u4Ant 0)) :
    ∃ ρ, subst τ (u4Con 0) = subst ρ (u4Seq (i + 1)) := by
  cases i with
  | zero =>
    simp only [u4Seq, u4, u4Ant, u4Con, subst, imp.injEq] at heq ⊢
    rcases heq with ⟨⟨h0, h1⟩, h2⟩
    let ρ : Nat → Formula
      | 0 => σ 2
      | 1 => σ 3
      | 2 => σ 1
      | 3 => τ 3
      | x => var x
    refine ⟨ρ, ?_⟩
    have hz : ((0 % 2 == 0) = true) := rfl
    simp only [hz, ↓reduceIte, Nat.zero_div, Nat.mul_zero, Nat.add_zero, chainVars, B_term, subst, ρ]
    rw [h2, h1]
  | succ m =>
    by_cases hm : m % 2 = 0
    · have hbeq : (m % 2 == 0) = true := beq_iff_eq.mpr hm
      have hm1_neq : ((m + 1) % 2 == 0) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have h1 := beq_iff_eq.mp h
        omega
      have hdiv : (m + 1) / 2 = m / 2 := by omega
      simp only [u4Seq, u4Ant, hbeq, ↓reduceIte, subst, imp.injEq] at heq
      generalize hk : m / 2 = k at heq ⊢
      rcases heq with ⟨⟨hA, hA_v⟩, hC⟩
      -- Define ρ for u4Seq (2*k + 2)
      let ρ : Nat → Formula := fun x =>
        if x = 0 then σ 0
        else if x ≤ 2 * k + 1 then σ (x + 2)
        else if x = 2 * k + 2 then τ 3
        else if x = 2 * k + 3 then σ 1
        else if x = 2 * k + 4 then σ 2
        else var x
      refine ⟨ρ, ?_⟩
      simp only [u4Seq, u4Con, hm1_neq, Bool.false_eq_true, ↓reduceIte, hdiv, hk]
      simp only [subst]
      have h_subA : subst ρ (chainVars (var 0) 1 (2 * k + 1)) =
          subst σ (chainVars (var 0) 3 (2 * k + 1)) := by
        apply subst_chainVars_shift_two
        · simp [subst, ρ]
        · intro x hx
          simp only [ρ]
          have hx0 : ¬ (1 + x = 0) := by omega
          have hxle : 1 + x ≤ 2 * k + 1 := by omega
          simp only [hx0, ↓reduceIte, hxle]
          have hadd : 1 + x + 2 = 3 + x := by omega
          rw [hadd]
      have h_var2k2 : ρ (2 * k + 2) = τ 3 := by
        simp only [ρ]
        have h1 : ¬ (2 * k + 2 = 0) := by omega
        have h2 : ¬ (2 * k + 2 ≤ 2 * k + 1) := by omega
        simp only [h1, ↓reduceIte, h2]
      have h_subB : subst ρ (B_term (2 * k + 3) (2 * k + 4)) = subst σ (B_term 1 2) := by
        have hp0 : ρ 0 = σ 0 := rfl
        have hp1 : ρ (2 * k + 3) = σ 1 := by
          simp only [ρ]
          have a : ¬ (2 * k + 3 = 0) := by omega
          have b : ¬ (2 * k + 3 ≤ 2 * k + 1) := by omega
          have c : ¬ (2 * k + 3 = 2 * k + 2) := by omega
          simp only [a, ↓reduceIte, b, c]
        have hp2 : ρ (2 * k + 4) = σ 2 := by
          simp only [ρ]
          have a : ¬ (2 * k + 4 = 0) := by omega
          have b : ¬ (2 * k + 4 ≤ 2 * k + 1) := by omega
          have c : ¬ (2 * k + 4 = 2 * k + 2) := by omega
          have d : ¬ (2 * k + 4 = 2 * k + 3) := by omega
          simp only [a, ↓reduceIte, b, c, d]
        simp only [B_term, subst, hp0, hp1, hp2]
      have h_subC_prefix : subst ρ (chainVars (B_term (2 * k + 3) (2 * k + 4)) 1 (2 * k)) =
          subst σ (chainVars (B_term 1 2) 3 (2 * k)) := by
        apply subst_chainVars_shift_two _ _ _ _ _ _ _ h_subB
        intro x hx
        simp only [ρ]
        have hx0 : ¬ (1 + x = 0) := by omega
        have hxle : 1 + x ≤ 2 * k + 1 := by omega
        simp only [hx0, ↓reduceIte, hxle]
        have hadd : 1 + x + 2 = 3 + x := by omega
        rw [hadd]
      have h_var2k1 : ρ (2 * k + 1) = σ (3 + 2 * k) := by
        simp only [ρ]
        have h1 : ¬ (2 * k + 1 = 0) := by omega
        have h2 : 2 * k + 1 ≤ 2 * k + 1 := Nat.le_refl _
        simp only [h1, ↓reduceIte, h2]
        have hadd : 2 * k + 1 + 2 = 3 + 2 * k := by omega
        rw [hadd]
      have hC_eq : subst ρ (chainVars (B_term (2 * k + 3) (2 * k + 4)) 1 (2 * k + 2)) =
          (subst σ (chainVars (B_term 1 2) 3 (2 * k)) ⇒ σ (3 + 2 * k)) ⇒ τ 3 := by
        have h2k2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
        rw [h2k2]
        change (subst ρ (chainVars (B_term (2 * k + 3) (2 * k + 4)) 1 (2 * k) ⇒ var (1 + 2 * k)) ⇒ ρ (1 + (2 * k + 1))) = _
        simp only [subst]
        have ha1 : 1 + (2 * k + 1) = 2 * k + 2 := by omega
        have ha2 : 1 + 2 * k = 2 * k + 1 := by omega
        rw [ha1, ha2, h_subC_prefix, h_var2k1, h_var2k2]
      rw [h_subA, h_var2k2, hC_eq, ← hC, ← hA_v]
    · have hbeq : (m % 2 == 0) = false := Bool.eq_false_iff.mpr (by intro h; exact hm (beq_iff_eq.mp h))
      have hm1_eq : ((m + 1) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
      have hdiv : (m + 1) / 2 = m / 2 + 1 := by omega
      simp only [u4Seq, u4Ant, hbeq, Bool.false_eq_true, ↓reduceIte, subst, imp.injEq] at heq
      generalize hk : m / 2 = k at heq ⊢
      rcases heq with ⟨⟨hA, hA_v⟩, hC⟩
      -- Define ρ for u4Seq (2*(k+1) + 1) = u4Seq (2k + 3)
      let ρ : Nat → Formula := fun x =>
        if x = 0 then σ 0
        else if x = 1 then σ (2 * k + 3)
        else if x = 2 then σ (2 * k + 4)
        else if x ≤ 2 * k + 4 then σ (x - 2)
        else if x = 2 * k + 5 then τ 3
        else var x
      refine ⟨ρ, ?_⟩
      simp only [u4Seq, u4Con, hm1_eq, ↓reduceIte, hdiv, hk]
      simp only [subst]
      have h_subB : subst ρ (B_term 1 2) = subst σ (B_term (2 * k + 3) (2 * k + 4)) := by
        simp only [B_term, subst, ρ]
        rfl
      have h_subA : subst ρ (chainVars (B_term 1 2) 3 (2 * (k + 1))) =
          subst σ (chainVars (B_term (2 * k + 3) (2 * k + 4)) 1 (2 * k + 2)) := by
        have hmul : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [hmul]
        apply subst_chainVars_shift_two _ _ _ _ _ _ _ h_subB
        intro x hx
        simp only [ρ]
        have h0 : ¬ (3 + x = 0) := by omega
        have h1 : ¬ (3 + x = 1) := by omega
        have h2 : ¬ (3 + x = 2) := by omega
        have hle : 3 + x ≤ 2 * k + 4 := by omega
        simp only [h0, ↓reduceIte, h1, h2, hle]
        have hsub : 3 + x - 2 = 1 + x := by omega
        rw [hsub]
      have h_var2k5 : ρ (3 + 2 * (k + 1)) = τ 3 := by
        have h3 : 3 + 2 * (k + 1) = 2 * k + 5 := by omega
        rw [h3]
        simp only [ρ]
        have h0 : ¬ (2 * k + 5 = 0) := by omega
        have h1 : ¬ (2 * k + 5 = 1) := by omega
        have h2 : ¬ (2 * k + 5 = 2) := by omega
        have hle : ¬ (2 * k + 5 ≤ 2 * k + 4) := by omega
        simp only [h0, ↓reduceIte, h1, h2, hle]
      have h_subC_prefix : subst ρ (chainVars (var 0) 3 (2 * k + 1)) =
          subst σ (chainVars (var 0) 1 (2 * k + 1)) := by
        apply subst_chainVars_shift_two
        · simp only [subst, ρ]; split <;> first | rfl | omega
        · intro x hx
          simp only [ρ]
          have h0 : ¬ (3 + x = 0) := by omega
          have h1 : ¬ (3 + x = 1) := by omega
          have h2 : ¬ (3 + x = 2) := by omega
          have hle : 3 + x ≤ 2 * k + 4 := by omega
          simp only [h0, ↓reduceIte, h1, h2, hle]
          have hsub : 3 + x - 2 = 1 + x := by omega
          rw [hsub]
      have h_var2k4 : ρ (2 * k + 4) = σ (2 * k + 2) := by
        simp only [ρ]
        have h0 : ¬ (2 * k + 4 = 0) := by omega
        have h1 : ¬ (2 * k + 4 = 1) := by omega
        have h2 : ¬ (2 * k + 4 = 2) := by omega
        have hle : 2 * k + 4 ≤ 2 * k + 4 := Nat.le_refl _
        simp only [h0, ↓reduceIte, h1, h2, hle]
        have hsub : 2 * k + 4 - 2 = 2 * k + 2 := by omega
        rw [hsub]
      have hC_eq : subst ρ (chainVars (var 0) 3 (2 * (k + 1) + 1)) =
          (subst σ (chainVars (var 0) 1 (2 * k + 1)) ⇒ σ (2 * k + 2)) ⇒ τ 3 := by
        have hlen1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
        rw [hlen1]
        change (subst ρ (chainVars (var 0) 3 (2 * k + 1) ⇒ var (3 + (2 * k + 1))) ⇒ ρ (3 + (2 * k + 2))) = _
        simp only [subst]
        have ha1 : 3 + (2 * k + 2) = 3 + 2 * (k + 1) := by omega
        have ha2 : 3 + (2 * k + 1) = 2 * k + 4 := by omega
        rw [ha1, ha2, h_subC_prefix, h_var2k4, h_var2k5]
      rw [h_subA, h_var2k5, hC_eq, ← hC, ← hA_v]

/-- Main Characterization Theorem: Every formula derivable from `u4` under Substitution + MP
    is a substitution instance of `u4Seq n` for some `n : Nat`. -/
theorem u4_derivable_characterization {φ : Formula} (h : Derivable u4 φ) :
    ∃ n σ, φ = subst σ (u4Seq n) := by
  induction h with
  | base =>
    exact ⟨0, var, (subst_var u4).symm⟩
  | sub τ _ ih =>
    rcases ih with ⟨n, σ, rfl⟩
    refine ⟨n, fun x => subst τ (σ x), ?_⟩
    exact subst_comp τ σ (u4Seq n)
  | mp _ _ ih_min ih_maj =>
    rcases ih_min with ⟨i, σ, rfl⟩
    rcases ih_maj with ⟨j, τ, hmaj⟩
    rw [u4Seq_eq_ant_imp_con j] at hmaj
    simp only [subst, imp.injEq] at hmaj
    rcases hmaj with ⟨hant, hcon⟩
    cases j with
    | zero =>
      rw [hcon]
      exact ⟨i + 1, mp_zero_step i σ τ hant⟩
    | succ m =>
      exact absurd hant (mp_ge_one_impossible i (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) σ τ)

/-- Every formula derivable from `u4` has symbol size at least 15. -/
theorem u4_derivable_size_ge_15 {φ : Formula} (h : Derivable u4 φ) : 15 ≤ φ.size := by
  rcases u4_derivable_characterization h with ⟨n, σ, rfl⟩
  exact Nat.le_trans (u4Seq_size_ge_15 n) (size_subst_ge σ (u4Seq n))

/-- `u4` cannot derive `I = p → p` (even under general Substitution + MP). -/
theorem u4_not_derives_I : ¬ Derivable u4 I_ax := by
  intro h
  have := u4_derivable_size_ge_15 h
  rw [I_ax_size] at this
  omega

/-- `u4` cannot derive `K = p → (q → p)` (even under general Substitution + MP). -/
theorem u4_not_derives_K : ¬ Derivable u4 K_ax := by
  intro h
  have := u4_derivable_size_ge_15 h
  rw [K_ax_size] at this
  omega

/-- `u4` cannot derive `S = (p → (q → r)) → ((p → q) → (p → r))` (even under general Substitution + MP). -/
theorem u4_not_derives_S : ¬ Derivable u4 S_ax := by
  intro h
  have := u4_derivable_size_ge_15 h
  rw [S_ax_size] at this
  omega

/-- `u4` is NOT a single axiom for Positive Implicational Logic (neither under Substitution+MP nor Condensed Detachment). -/
theorem u4_not_single_axiom_for_PIL :
    DerivablePIL u4 ∧
    (¬ Derivable u4 K_ax ∧ ¬ Derivable u4 S_ax ∧ ¬ Derivable u4 I_ax) ∧
    (¬ CDDerivable u4 K_ax ∧ ¬ CDDerivable u4 S_ax ∧ ¬ CDDerivable u4 I_ax) :=
  ⟨u4_is_pil_theorem,
   ⟨u4_not_derives_K, u4_not_derives_S, u4_not_derives_I⟩,
   ⟨fun h => u4_not_derives_K (cd_to_derivable h),
    fun h => u4_not_derives_S (cd_to_derivable h),
    fun h => u4_not_derives_I (cd_to_derivable h)⟩⟩

end PILSingleAxiom

#print axioms PILSingleAxiom.u4_is_pil_theorem
#print axioms PILSingleAxiom.u4_derivable_characterization
#print axioms PILSingleAxiom.u4_not_single_axiom_for_PIL
