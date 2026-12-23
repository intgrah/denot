/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Denot.Chapter3

/-! -/

@[expose] public section

namespace PCF

/-! §5.1 Syntax. Fig. 1 — PCF types. -/
inductive Ty
  | nat
  | bool
  | arrow (σ τ : Ty)

scoped notation:max "ℕ" => Ty.nat
scoped notation:max "𝔹" => Ty.bool
scoped infixr:40 " →' " => Ty.arrow

/-! Fig. 1 — PCF terms (untyped raw syntax). Variables are de Bruijn indices. -/
inductive Tm
  | zero
  | succ (t : Tm)
  | pred (t : Tm)
  | true
  | false
  | zero? (t : Tm)
  | if (b t₁ t₂ : Tm)
  | var (x : ℕ)
  | abs (σ : Ty) (e : Tm)
  | app (f u : Tm)
  | fix (f : Tm)

/-! Definition 16 (Contexts) — represented as lists; index 0 is the most recent binding. -/
abbrev Ctx := List Ty

/-! Fig. 2 — Typing judgement `Γ ⊢ e : A`. `: Type` (proof-relevant) so denotation can recurse. -/
set_option hygiene false in
scoped notation:max Γ " ⊢ " e " : " A => HasType Γ e A

inductive HasType : Ctx → Tm → Ty → Type
  | zero {Γ} :
      Γ ⊢ .zero : ℕ
  | succ {Γ t} :
      (Γ ⊢ t : ℕ) →
      (Γ ⊢ t.succ : ℕ)
  | pred {Γ t} :
      (Γ ⊢ t : ℕ) →
      (Γ ⊢ t.pred : ℕ)
  | true {Γ} :
      (Γ ⊢ .true : 𝔹)
  | false {Γ} :
      (Γ ⊢ .false : 𝔹)
  | zero? {Γ t} :
      (Γ ⊢ t : ℕ) →
      (Γ ⊢ t.zero? : 𝔹)
  | if {Γ τ b t₁ t₂} :
      (Γ ⊢ b : 𝔹) →
      (Γ ⊢ t₁ : τ) →
      (Γ ⊢ t₂ : τ) →
      (Γ ⊢ .if b t₁ t₂ : τ)
  | var {Γ x τ} (h : Γ[x]? = some τ) :
      Γ ⊢ .var x : τ
  | abs {Γ σ τ e} :
      ((σ :: Γ) ⊢ e : τ) →
      (Γ ⊢ .abs σ e : σ →'τ)
  | app {Γ σ τ f u} :
      (Γ ⊢ f : σ →'τ) →
      (Γ ⊢ u : σ) →
      (Γ ⊢ .app f u : τ)
  | fix {Γ τ f} :
      (Γ ⊢ f : τ →'τ) →
      (Γ ⊢ .fix f : τ)

/-! Definition 17 — `Pcf τ` is the set of closed well-typed terms of type τ. -/
structure Pcf (τ : Ty) : Type where
  t : Tm
  hasType : ([] ⊢ t : τ)

/-! Numerals `n̲` from §5.2. -/
def Tm.numeral : ℕ → Tm
  | 0 => zero
  | k + 1 => succ (numeral k)

def HasType.numeral {Γ : Ctx} : ∀ n, Γ ⊢ Tm.numeral n : ℕ
  | 0 => zero
  | n + 1 => succ (numeral n)

namespace Notation

scoped instance (n : ℕ) : OfNat Tm n where ofNat := Tm.numeral n
scoped notation:max "succ(" t ")" => Tm.succ t
scoped notation:max "pred(" t ")" => Tm.pred t
scoped notation:max "true" => Tm.true
scoped notation:max "false" => Tm.false
scoped notation:max "zero?(" t ")" => Tm.zero? t
scoped notation:max "if' " b " then " t₁ " else " t₂ => Tm.if b t₁ t₂
scoped prefix:max "#" => Tm.var
scoped notation:max "fix(" t ")" => Tm.fix t
scoped notation:65 "λ' " σ " => " e:65 => Tm.abs σ e
set_option hygiene false in
scoped notation:max t "[" u:65 " // " n:65 "]" => Tm.subst n u t
scoped instance : CoeFun Tm (fun _ => Tm → Tm) where coe := Tm.app

end Notation

open Notation

/-! Values from §5.2 — canonical forms. -/
inductive IsValue : Tm → Prop
  | zero : IsValue 0
  | succ {v} : IsValue v → IsValue succ(v)
  | true : IsValue true
  | false : IsValue false
  | abs {σ e} : IsValue (λ' σ => e)

/-! Shift all free variables ≥ `n` up by 1. Used to lift a term under a new binder. -/
def Tm.shift (n : ℕ) : Tm → Tm
  | .zero => 0
  | succ(t) => succ(t.shift n)
  | pred(t) => pred(t.shift n)
  | .true => true
  | .false => false
  | zero?(t) => zero?(t.shift n)
  | if' b then t₁ else t₂ => if' b.shift n then t₁.shift n else t₂.shift n
  | #x => if x < n then #x else #(x + 1)
  | (λ' σ => e) => λ' σ => e.shift (n + 1)
  | .app f t => f.shift n (t.shift n)
  | fix(f) => fix(f.shift n)

/-! Capture-avoiding single-variable substitution: substitute `u` for de Bruijn index `n` in `t`.
When entering a binder, `u`'s free variables are shifted out of the way. -/
def Tm.subst (n : ℕ) (u : Tm) : Tm → Tm
  | .zero => 0
  | succ(t) => succ(t[u // n])
  | pred(t) => pred(t[u // n])
  | .true => true
  | .false => false
  | zero?(t) => zero?(t[u // n])
  | if' b then t₁ else t₂ => if' b[u // n] then t₁[u // n] else t₂[u // n]
  | #x => if x = n then u else if x < n then #x else #(x - 1)
  | (λ' σ => e) => λ' σ => e[u.shift 0 // n + 1]
  | .app f t => f[u // n] (t[u // n])
  | fix(f) => fix(f[u // n])

/-! Parallel substitutions: an assignment of a term to every de Bruijn index. -/
abbrev Subst := ℕ → Tm

/-! Lift a parallel substitution under a binder: index `0` stays bound to itself, and the images
of the remaining indices are shifted up to avoid capture by the new binder. -/
def Subst.up (γ : Subst) : Subst
  | 0 => #0
  | x + 1 => (γ x).shift 0

/-! Apply a parallel substitution to a term, lifting it whenever a binder is entered. -/
def Tm.psubst (γ : Subst) : Tm → Tm
  | .zero => 0
  | succ(t) => succ(t.psubst γ)
  | pred(t) => pred(t.psubst γ)
  | .true => true
  | .false => false
  | zero?(t) => zero?(t.psubst γ)
  | if' b then t₁ else t₂ => if' b.psubst γ then t₁.psubst γ else t₂.psubst γ
  | #x => γ x
  | (λ' σ => e) => λ' σ => e.psubst γ.up
  | .app f t => f.psubst γ (t.psubst γ)
  | fix(f) => fix(f.psubst γ)

/-! Weakening: typing is preserved under inserting a new binding into the context.
`(Γ₁ ++ Γ₂) ⊢ t : τ` implies `(Γ₁ ++ σ :: Γ₂) ⊢ t.shift Γ₁.length : τ`. -/
def HasType.shift (Γ₁ Γ₂ : Ctx) (σ : Ty) {t τ} :
    ((Γ₁ ++ Γ₂) ⊢ t : τ) →
    ((Γ₁ ++ σ :: Γ₂) ⊢ t.shift Γ₁.length : τ)
  | zero => zero
  | succ ht => succ (ht.shift Γ₁ Γ₂ σ)
  | pred ht => pred (ht.shift Γ₁ Γ₂ σ)
  | «true» => «true»
  | «false» => «false»
  | zero? ht => zero? (ht.shift Γ₁ Γ₂ σ)
  | «if» hb h₁ h₂ => «if» (hb.shift Γ₁ Γ₂ σ) (h₁.shift Γ₁ Γ₂ σ) (h₂.shift Γ₁ Γ₂ σ)
  | @var _ x _ hlook => by
      change (Γ₁ ++ σ :: Γ₂) ⊢ (if x < Γ₁.length then Tm.var x else Tm.var (x + 1)) : _
      by_cases hx : x < Γ₁.length
      · rw [ite_eq_left hx]
        apply var
        rw [List.getElem?_append_left hx]
        rwa [List.getElem?_append_left hx] at hlook
      · rw [ite_eq_right hx]
        push Not at hx
        apply var
        rw [List.getElem?_append_right (by omega : Γ₁.length ≤ x + 1)]
        rw [List.getElem?_append_right hx] at hlook
        rwa [show x + 1 - Γ₁.length = (x - Γ₁.length) + 1 from by omega]
  | @abs _ α _ _ he => abs (he.shift (α :: Γ₁) Γ₂ σ)
  | app hf hu => app (hf.shift Γ₁ Γ₂ σ) (hu.shift Γ₁ Γ₂ σ)
  | fix hf => fix (hf.shift Γ₁ Γ₂ σ)

/-! Proposition 22 — Typing is stable by substitution.
`(Γ₁ ++ σ :: Γ₂) ⊢ t : τ` and `(Γ₁ ++ Γ₂) ⊢ u : σ` implies
`(Γ₁ ++ Γ₂) ⊢ t[u // Γ₁.length] : τ`. -/
def HasType.subst (Γ₁ Γ₂ : Ctx) (σ : Ty) {t τ u}
    (hu : (Γ₁ ++ Γ₂) ⊢ u : σ) :
    ((Γ₁ ++ σ :: Γ₂) ⊢ t : τ) → ((Γ₁ ++ Γ₂) ⊢ t[u // Γ₁.length] : τ)
  | zero => zero
  | succ ht => succ (ht.subst Γ₁ Γ₂ σ (hu := hu))
  | pred ht => pred (ht.subst Γ₁ Γ₂ σ (hu := hu))
  | «true» => «true»
  | «false» => «false»
  | zero? ht => zero? (ht.subst Γ₁ Γ₂ σ (hu := hu))
  | «if» hb h₁ h₂ =>
    «if» (hb.subst Γ₁ Γ₂ σ (hu := hu))
      (h₁.subst Γ₁ Γ₂ σ (hu := hu))
      (h₂.subst Γ₁ Γ₂ σ (hu := hu))
  | @var _ x _ hlook => by
      change (Γ₁ ++ Γ₂) ⊢
        (if x = Γ₁.length then u else if x < Γ₁.length then Tm.var x else Tm.var (x - 1)) : _
      split_ifs with heq' hlt
      · subst heq'
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hlook
        cases hlook; exact hu
      · apply var
        rw [List.getElem?_append_left hlt,
            ← List.getElem?_append_left (l₂ := σ :: Γ₂) hlt]
        exact hlook
      · push Not at heq' hlt
        apply var
        rw [List.getElem?_append_right (by omega : Γ₁.length ≤ x - 1),
            show x - 1 - Γ₁.length = x - Γ₁.length - 1 from by omega]
        rw [List.getElem?_append_right hlt,
            show x - Γ₁.length = (x - Γ₁.length - 1) + 1 from by omega] at hlook
        exact hlook
  | @abs _ α _ _ he => abs (he.subst (α :: Γ₁) Γ₂ σ (hu := hu.shift [] _ α))
  | app hf ha => app (hf.subst Γ₁ Γ₂ σ (hu := hu)) (ha.subst Γ₁ Γ₂ σ (hu := hu))
  | fix hf => fix (hf.subst Γ₁ Γ₂ σ (hu := hu))

/-! Remark 10 — a well-typed term has at most one type, and at most one typing derivation. -/
theorem HasType.typeUnique {Γ : Ctx} {t : Tm} {τ₁ : Ty} (h₁ : Γ ⊢ t : τ₁) :
    ∀ {τ₂ : Ty}, (Γ ⊢ t : τ₂) → τ₁ = τ₂ := by
  induction h₁ with
  | zero => intro _ h₂; cases h₂; rfl
  | succ _ _ => intro _ h₂; cases h₂; rfl
  | pred _ _ => intro _ h₂; cases h₂; rfl
  | «true» => intro _ h₂; cases h₂; rfl
  | «false» => intro _ h₂; cases h₂; rfl
  | zero? _ _ => intro _ h₂; cases h₂; rfl
  | «if» _ _ _ _ ih1 _ => intro _ h₂; cases h₂ with | «if» _ h1₂ _ => exact ih1 h1₂
  | var hlook => intro _ h₂; cases h₂ with | var hlook₂ =>
    exact Option.some.inj (hlook.symm.trans hlook₂)
  | abs _ ih => intro _ h₂; cases h₂ with | abs he₂ => rw [ih he₂]
  | app _ _ ihf _ => intro _ h₂; cases h₂ with | app hf₂ _ => exact (Ty.arrow.inj (ihf hf₂)).2
  | fix _ ihf => intro _ h₂; cases h₂ with | fix hf₂ => exact (Ty.arrow.inj (ihf hf₂)).1

theorem HasType.subsingleton {Γ : Ctx} {t : Tm} {τ : Ty} (h₁ : Γ ⊢ t : τ) :
    ∀ (h₂ : Γ ⊢ t : τ), h₁ = h₂ := by
  induction h₁ with
  | zero => intro h₂; cases h₂; rfl
  | succ _ ih => intro h₂; cases h₂ with | succ h => rw [ih h]
  | pred _ ih => intro h₂; cases h₂ with | pred h => rw [ih h]
  | «true» => intro h₂; cases h₂; rfl
  | «false» => intro h₂; cases h₂; rfl
  | zero? _ ih => intro h₂; cases h₂ with | zero? h => rw [ih h]
  | «if» _ _ _ ihb ih1 ih2 =>
      intro h₂; cases h₂ with | «if» hb₂ h1₂ h2₂ => rw [ihb hb₂, ih1 h1₂, ih2 h2₂]
  | var _ => intro h₂; cases h₂ with | var _ => rfl
  | abs _ ih => intro h₂; cases h₂ with | abs he₂ => rw [ih he₂]
  | app hf _ ihf ihu =>
      intro h₂
      cases h₂ with
      | app hf₂ hu₂ =>
          injection typeUnique hf₂ hf with hσ _
          subst hσ
          rw [ihf hf₂, ihu hu₂]
  | fix _ ih => intro h₂; cases h₂ with | fix hf₂ => rw [ih hf₂]

/-! Fig. 3 — Big-step evaluation `t ⇓ v` on closed terms. -/
set_option hygiene false in
scoped notation:60 t:60 " ⇓ " v:61 => Eval t v

inductive Eval : Tm → Tm → Type
  | val {v} :
      IsValue v →
      v ⇓ v
  | succ {t v} :
      t ⇓ v →
      succ(t) ⇓ succ(v)
  | pred {t v} :
      t ⇓ succ(v) →
      pred(t) ⇓ v
  | zeroZ {t} :
      t ⇓ 0 →
      zero?(t) ⇓ true
  | zeroS {t v} :
      t ⇓ succ(v) →
      zero?(t) ⇓ false
  | ifT {b t₁ t₂ v} :
      b ⇓ true →
      t₁ ⇓ v →
      (if' b then t₁ else t₂) ⇓ v
  | ifF {b t₁ t₂ v} :
      b ⇓ false →
      t₂ ⇓ v →
      (if' b then t₁ else t₂) ⇓ v
  | app {f u σ e v} :
      f ⇓ (λ' σ => e) →
      e[u // 0] ⇓ v →
      f u ⇓ v
  | fix {f v} :
      f fix(f) ⇓ v →
      fix(f) ⇓ v

/-! Example 18 — the diverging term `Ω_τ := fix(fun x:τ. x)`. -/
def Omega (τ : Ty) : Tm := fix(λ' τ => #0)

notation "Ω" τ => Omega τ

def HasType.Omega (Γ : Ctx) (τ : Ty) : Γ ⊢ Ω τ : τ :=
  .fix (.abs (.var rfl))

/-! Divergence: `t` does not evaluate to any value. -/
def Diverges (t : Tm) : Prop := ∀ v, t ⇓ v → False

scoped notation:max t " ⇑" => Diverges t

/-! §5.3 — Contextual equivalence. -/

/-! Definition 19 — Evaluation contexts. -/
inductive EvCtx
  | hole
  | succ (C : EvCtx)
  | pred (C : EvCtx)
  | zero? (C : EvCtx)
  | ifC (C : EvCtx) (u₁ u₂ : Tm)
  | ifT (b : Tm) (C : EvCtx) (u₂ : Tm)
  | ifF (b u₁ : Tm) (C : EvCtx)
  | abs (σ : Ty) (C : EvCtx)
  | appL (C : EvCtx) (u : Tm)
  | appR (f : Tm) (C : EvCtx)
  | fix (C : EvCtx)

/-! Fill an evaluation context's hole with a term. -/
def EvCtx.fill (t : Tm) : EvCtx → Tm
  | hole => t
  | succ C => succ(C.fill t)
  | pred C => pred(C.fill t)
  | zero? C => zero?(C.fill t)
  | ifC C u₁ u₂ => if' C.fill t then u₁ else u₂
  | ifT u C u₂ => if' u then C.fill t else u₂
  | ifF u u₁ C => if' u then u₁ else C.fill t
  | abs σ C => λ' σ => C.fill t
  | appL C u => C.fill t u
  | appR u C => u (C.fill t)
  | fix C => fix(C.fill t)

/-! Definition 20 — Typing for evaluation contexts. `Γ ⊢[Δ,σ] C : τ` says `C` has type `τ`
in context `Γ` assuming the hole has type `σ` in context `Δ`. -/
set_option hygiene false in
scoped notation:max Γ " ⊢[" Δ ", " σ "] " C " : " τ => HasTypeCtx Γ Δ σ C τ

inductive HasTypeCtx : Ctx → Ctx → Ty → EvCtx → Ty → Type
  | hole {Γ τ} :
      Γ ⊢[Γ, τ] .hole : τ
  | succ {Γ Δ σ C} :
      (Γ ⊢[Δ, σ] C : ℕ) →
      (Γ ⊢[Δ, σ] .succ C : ℕ)
  | pred {Γ Δ σ C} :
      (Γ ⊢[Δ, σ] C : ℕ) →
      (Γ ⊢[Δ, σ] .pred C : ℕ)
  | zero? {Γ Δ σ C} :
      (Γ ⊢[Δ, σ] C : ℕ) →
      (Γ ⊢[Δ, σ] .zero? C : 𝔹)
  | ifC {Γ Δ σ τ C u₁ u₂} :
      (Γ ⊢[Δ, σ] C : 𝔹) →
      (Γ ⊢ u₁ : τ) →
      (Γ ⊢ u₂ : τ) →
      (Γ ⊢[Δ, σ] .ifC C u₁ u₂ : τ)
  | ifT {Γ Δ σ τ b C u₂} :
      (Γ ⊢ b : 𝔹) →
      (Γ ⊢[Δ, σ] C : τ) →
      (Γ ⊢ u₂ : τ) →
      (Γ ⊢[Δ, σ] .ifT b C u₂ : τ)
  | ifF {Γ Δ σ τ b u₁ C} :
      (Γ ⊢ b : 𝔹) →
      (Γ ⊢ u₁ : τ) →
      (Γ ⊢[Δ, σ] C : τ) →
      (Γ ⊢[Δ, σ] .ifF b u₁ C : τ)
  | abs {Γ Δ σ α β C} :
      ((α :: Γ) ⊢[Δ, σ] C : β) →
      (Γ ⊢[Δ, σ] .abs α C : α →'β)
  | appL {Γ Δ σ α β C u} :
      (Γ ⊢[Δ, σ] C : α →'β) →
      (Γ ⊢ u : α) →
      (Γ ⊢[Δ, σ] .appL C u : β)
  | appR {Γ Δ σ α β f C} :
      (Γ ⊢ f : α →'β) →
      (Γ ⊢[Δ, σ] C : α) →
      (Γ ⊢[Δ, σ] .appR f C : β)
  | fix {Γ Δ σ τ C} :
      (Γ ⊢[Δ, σ] C : τ →'τ) →
      (Γ ⊢[Δ, σ] .fix C : τ)

/-! Filling a typed hole: a context derivation `Γ ⊢[Δ, σ] C : τ` and a hole derivation
`Δ ⊢ t : σ` yield a derivation `Γ ⊢ C.fill t : τ`. -/
def HasTypeCtx.fill {Δ : Ctx} {σ : Ty} {t : Tm} {Γ : Ctx} {τ : Ty} {C : EvCtx}
    (h : Δ ⊢ t : σ) : (Γ ⊢[Δ, σ] C : τ) → (Γ ⊢ C.fill t : τ)
  | .hole => h
  | .succ hC => .succ (hC.fill h)
  | .pred hC => .pred (hC.fill h)
  | .zero? hC => .zero? (hC.fill h)
  | .ifC hC hu₁ hu₂ => .«if» (hC.fill h) hu₁ hu₂
  | .ifT hb hC hu₂ => .«if» hb (hC.fill h) hu₂
  | .ifF hb hu₁ hC => .«if» hb hu₁ (hC.fill h)
  | .abs hC => .abs (hC.fill h)
  | .appL hC hu => .app (hC.fill h) hu
  | .appR hf hC => .app hf (hC.fill h)
  | .fix hC => .fix (hC.fill h)

/-! Definition 21 — Contextual equivalence on closed well-typed terms.
`t₁ ≅ctx t₂ : τ` iff for every closing evaluation context with ground result type γ,
the contexts evaluate to the same values. -/
def CtxEquiv (τ : Ty) (t₁ t₂ : Tm) : Prop :=
  ∀ (γ : Ty), (γ = (ℕ : Ty) ∨ γ = 𝔹) → ∀ (C : EvCtx),
    Nonempty ([] ⊢[[], τ] C : γ) →
    ∀ (v : Tm), IsValue v → (Nonempty (C.fill t₁ ⇓ v) ↔ Nonempty (C.fill t₂ ⇓ v))

scoped notation:50 t₁ " ≅ctx " t₂ " : " τ => CtxEquiv τ t₁ t₂

end PCF
