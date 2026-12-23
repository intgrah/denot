/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module


public import Denot.Chapter4

/-! -/

@[expose] public section

namespace PCF

open Notation OmegaCompletePartialOrder

/-! Definition 22 — Semantics of types. -/
@[reducible] noncomputable def Ty.denotSigma : Ty → (D : Type) × Domain D
  | .nat => ⟨Part Nat, inferInstance⟩
  | .bool => ⟨Part Bool, inferInstance⟩
  | .arrow τ₁ τ₂ =>
    let ⟨D₁, i₁⟩ := τ₁.denotSigma
    let ⟨D₂, i₂⟩ := τ₂.denotSigma
    ⟨@ContinuousHom D₁ D₂ i₁.toOmegaCompletePartialOrder i₂.toOmegaCompletePartialOrder,
      @ContinuousHom.instDomain D₁ D₂ i₁.toOmegaCompletePartialOrder i₂⟩

@[reducible] noncomputable def Ty.denot (τ : Ty) : Type := τ.denotSigma.1
noncomputable instance Ty.instDomain (τ : Ty) : Domain τ.denot := τ.denotSigma.2

scoped notation:max "〚" τ "〛" => Ty.denot τ

/-! Definition 23 — Semantics of contexts. -/
noncomputable instance : OmegaCompletePartialOrder Unit where
  ωSup _ := ()
  le_ωSup _ _ := le_refl _
  ωSup_le _ _ _ := le_refl _

noncomputable instance : OrderBot Unit where
  bot := ()
  bot_le _ := le_refl _

noncomputable instance : Domain Unit where

@[reducible] noncomputable def Ctx.denotSigma : Ctx → (D : Type) × Domain D
  | [] => ⟨Unit, inferInstance⟩
  | τ :: Γ =>
    let ⟨D, i⟩ := Ctx.denotSigma Γ
    ⟨〚τ〛 × D, @Prod.instDomain _ _ (Ty.instDomain τ) i⟩

@[reducible] noncomputable def Ctx.denot (Γ : Ctx) : Type := (Ctx.denotSigma Γ).1
noncomputable instance Ctx.instDomain (Γ : Ctx) : Domain (Ctx.denot Γ) :=
  (Ctx.denotSigma Γ).2

scoped notation:max "〚" Γ "〛" => Ctx.denot Γ

/-! Definition 24 — Lifted base-type operations on `Part Nat` and `Part Bool`. -/
noncomputable def succ_bot : Part Nat →𝒄 Part Nat :=
  ContinuousHom.ofFun (Part.map Nat.succ) (ContinuousHom.ωScottContinuous.map ωScottContinuous.id)
noncomputable def pred_bot : Part Nat →𝒄 Part Nat :=
  ContinuousHom.ofFun (fun n => n.bind fun k => if k = 0 then Part.none else Part.some (k - 1))
    (ContinuousHom.ωScottContinuous.bind ωScottContinuous.id
      (ωScottContinuous.of_apply₂ fun _ => ωScottContinuous.const))
noncomputable def zero?_bot : Part Nat →𝒄 Part Bool :=
  ContinuousHom.ofFun (Part.map (· = 0)) (ContinuousHom.ωScottContinuous.map ωScottContinuous.id)

scoped notation "succ⊥" => succ_bot
scoped notation "pred⊥" => pred_bot
scoped notation "zero?⊥" => zero?_bot

/-! A monotone function out of a flat domain `Part X` is automatically continuous:
every chain in `Part X` is eventually constant. -/
theorem Part.ωScottContinuous_of_monotone {X : Type*} {D : Type*} [OmegaCompletePartialOrder D]
    {f : Part X → D} (hf : Monotone f) : ωScottContinuous f := by
  rw [ωScottContinuous_iff_monotone_map_ωSup]
  refine ⟨hf, fun c => ?_⟩
  rcases Classical.em (∃ a, Part.some a ∈ c) with ⟨a, ha⟩ | hnone
  · have hsup : ωSup c = Part.some a := Part.ωSup_eq_some ha
    rw [hsup]
    apply le_antisymm
    · obtain ⟨i, hi⟩ := ha
      exact le_ωSup_of_le i (hf hi.le)
    · exact ωSup_le _ _ fun i => hf ((le_ωSup c i).trans hsup.le)
  · have hsup : ωSup c = Part.none := Part.ωSup_eq_none hnone
    rw [hsup]
    apply le_antisymm
    · refine le_ωSup_of_le 0 (hf ?_)
      rcases Part.eq_none_or_eq_some (c 0) with h | ⟨b, hb⟩
      · exact h.ge
      · exact absurd ⟨b, 0, hb.symm⟩ hnone
    · refine ωSup_le _ _ fun i => hf ?_
      rcases Part.eq_none_or_eq_some (c i) with h | ⟨b, hb⟩
      · exact h.le
      · exact absurd ⟨b, i, hb.symm⟩ hnone

/-! The semantic conditional `if : 𝔹⊥ × (D × D) → D` of Definition 24, curried as a continuous
map `𝔹⊥ →𝒄 (D × D →𝒄 D)`. -/
open Classical in
noncomputable def cond {D : Type} [Domain D] (b : Part Bool) : (D × D) →𝒄 D :=
  if h : b.Dom then (if b.get h then ContinuousHom.fst else ContinuousHom.snd)
  else (⊥ : (D × D) →𝒄 D)

noncomputable def cond_bot {D : Type} [Domain D] : Part Bool →𝒄 ((D × D) →𝒄 D) :=
  ContinuousHom.ofFun cond <| Part.ωScottContinuous_of_monotone <| by
    intro b b' hbb'
    rcases Part.eq_none_or_eq_some b with hb | ⟨v, hv⟩
    · subst hb
      simp only [cond, Part.not_none_dom, dite_eq_right, not_false_iff]
      exact bot_le
    · have : b' = Part.some v := Part.eq_some_iff.mpr (hbb' v (Part.eq_some_iff.mp hv))
      rw [hv, this]

/-! Variable lookup as a continuous projection out of the context product. -/
noncomputable def Ctx.proj {τ : Ty} : (Γ : Ctx) → (x : ℕ) → (Γ[x]? = some τ) → (〚Γ〛 →𝒄 〚τ〛)
  | [], _, h => by simp at h
  | _ :: _, 0, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ContinuousHom.fst
  | _ :: Γ', x + 1, h => by
      simp only [List.getElem?_cons_succ] at h
      exact (Ctx.proj Γ' x h).comp ContinuousHom.snd

/-! Drop the slot inserted at position `Γ₁.length`, taking an environment for `Γ₁ ++ σ :: Γ₂`
to one for `Γ₁ ++ Γ₂`. -/
noncomputable def Ctx.dropEnv {Γ₂ : Ctx} {σ : Ty} : (Γ₁ : Ctx) → 〚Γ₁ ++ σ :: Γ₂〛 → 〚Γ₁ ++ Γ₂〛
  | [] => fun ρ => ρ.2
  | _ :: Γ₁' => fun ρ => (ρ.1, dropEnv Γ₁' ρ.2)

/-! Insert a value `d : 〚σ〛` at position `Γ₁.length`, taking an environment for `Γ₁ ++ Γ₂` to
one for `Γ₁ ++ σ :: Γ₂`. -/
noncomputable def Ctx.insertEnv {Γ₂ : Ctx} {σ : Ty} (d : 〚σ〛) :
    (Γ₁ : Ctx) → 〚Γ₁ ++ Γ₂〛 → 〚Γ₁ ++ σ :: Γ₂〛
  | [] => fun ρ => (d, ρ)
  | _ :: Γ₁' => fun ρ => (ρ.1, insertEnv d Γ₁' ρ.2)

/-! Definition 25 — Denotation of a typing derivation `Γ ⊢ t : τ` as a continuous map
`〚Γ〛 →𝒄 〚τ〛`. -/
noncomputable def HasType.denot {Γ : Ctx} {t : Tm} {τ : Ty} : (Γ ⊢ t : τ) → (〚Γ〛 →𝒄 〚τ〛)
  | zero => ContinuousHom.const (Part.some 0)
  | succ ht => succ⊥.comp ht.denot
  | pred ht => pred⊥.comp ht.denot
  | «true» => ContinuousHom.const (Part.some Bool.true)
  | «false» => ContinuousHom.const (Part.some Bool.false)
  | zero? ht => zero?⊥.comp ht.denot
  | «if» hb h₁ h₂ =>
      ContinuousHom.eval.comp
        (ContinuousHom.pair (cond_bot.comp hb.denot) (ContinuousHom.pair h₁.denot h₂.denot))
  | @var _ x _ h => Ctx.proj Γ x h
  | @abs _ σ _ _ he => ContinuousHom.curry he.denot
  | app hf hu => ContinuousHom.eval.comp (ContinuousHom.pair hf.denot hu.denot)
  | fix hf => ContinuousHom.fix.comp hf.denot

scoped notation:max "〚" h "〛" => HasType.denot h

/-! Remark 12 — denotation of a closed well-typed term as an element of `〚τ〛`, identifying
`〚[]〛 = Unit` with a point. -/
noncomputable def Pcf.denot {τ : Ty} (t : Pcf τ) : 〚τ〛 := 〚t.hasType〛 ()

/-! Since a well-typed term has a unique derivation (Remark 10), the denotation only depends on
the term: any two derivations of judgements with equal terms have equal denotations. -/
theorem HasType.denot_congr {Γ : Ctx} {t₁ t₂ : Tm} {τ : Ty} (e : t₁ = t₂)
    (h₁ : Γ ⊢ t₁ : τ) (h₂ : Γ ⊢ t₂ : τ) : 〚h₁〛 = 〚h₂〛 := by
  cases e; rw [HasType.subsingleton h₁ h₂]

/-! Pointwise computation rules for the denotation, following Definitions 24-26. -/
section DenotApply
variable {Γ : Ctx} {t b t₁ t₂ f u e : Tm} {σ τ : Ty}

@[simp] theorem HasType.denot_zero (ρ : 〚Γ〛) :
    〚(HasType.zero : Γ ⊢ _ : ℕ)〛 ρ = Part.some 0 := rfl
@[simp] theorem HasType.denot_true (ρ : 〚Γ〛) :
    〚(HasType.true : Γ ⊢ _ : 𝔹)〛 ρ = Part.some Bool.true := rfl
@[simp] theorem HasType.denot_false (ρ : 〚Γ〛) :
    〚(HasType.false : Γ ⊢ _ : 𝔹)〛 ρ = Part.some Bool.false := rfl
@[simp] theorem HasType.denot_succ (ht : Γ ⊢ t : ℕ) (ρ : 〚Γ〛) :
    〚(HasType.succ ht)〛 ρ = succ⊥ (〚ht〛 ρ) := rfl
@[simp] theorem HasType.denot_pred (ht : Γ ⊢ t : ℕ) (ρ : 〚Γ〛) :
    〚(HasType.pred ht)〛 ρ = pred⊥ (〚ht〛 ρ) := rfl
@[simp] theorem HasType.denot_zero? (ht : Γ ⊢ t : ℕ) (ρ : 〚Γ〛) :
    〚(HasType.zero? ht)〛 ρ = zero?⊥ (〚ht〛 ρ) := rfl
@[simp] theorem HasType.denot_if (hb : Γ ⊢ b : 𝔹) (h₁ : Γ ⊢ t₁ : τ) (h₂ : Γ ⊢ t₂ : τ) (ρ : 〚Γ〛) :
    〚(HasType.if hb h₁ h₂)〛 ρ = cond (〚hb〛 ρ) (〚h₁〛 ρ, 〚h₂〛 ρ) := rfl
@[simp] theorem HasType.denot_var {x : ℕ} (h : Γ[x]? = some τ) (ρ : 〚Γ〛) :
    〚(HasType.var h)〛 ρ = Ctx.proj Γ x h ρ := rfl
@[simp] theorem HasType.denot_abs (he : (σ :: Γ) ⊢ e : τ) (ρ : 〚Γ〛) (a : 〚σ〛) :
    〚(HasType.abs he)〛 ρ a = 〚he〛 (a, ρ) := rfl
@[simp] theorem HasType.denot_app (hf : Γ ⊢ f : σ →' τ) (hu : Γ ⊢ u : σ) (ρ : 〚Γ〛) :
    〚(HasType.app hf hu)〛 ρ = (〚hf〛 ρ) (〚hu〛 ρ) := rfl
@[simp] theorem HasType.denot_fix (hf : Γ ⊢ f : τ →' τ) (ρ : 〚Γ〛) :
    〚(HasType.fix hf)〛 ρ = ContinuousHom.fix (〚hf〛 ρ) := rfl

end DenotApply

theorem Ctx.proj_succ {α τ : Ty} {Γ' : Ctx} {x : ℕ}
    (h : (α :: Γ')[x + 1]? = some τ) (h' : Γ'[x]? = some τ) :
    Ctx.proj (α :: Γ') (x + 1) h = (Ctx.proj Γ' x h').comp ContinuousHom.snd := rfl

theorem Ctx.proj_zero {α : Ty} {Γ' : Ctx} (h : (α :: Γ')[0]? = some α) :
    Ctx.proj (α :: Γ') 0 h = ContinuousHom.fst := rfl

theorem Ctx.proj_dropEnv_lt {Γ₂ : Ctx} {σ τ : Ty} (Γ₁ : Ctx) {x : ℕ} (hx : x < Γ₁.length)
    (h1 : (Γ₁ ++ σ :: Γ₂)[x]? = some τ) (h2 : (Γ₁ ++ Γ₂)[x]? = some τ) (ρ' : 〚Γ₁ ++ σ :: Γ₂〛) :
    Ctx.proj (Γ₁ ++ σ :: Γ₂) x h1 ρ' = Ctx.proj (Γ₁ ++ Γ₂) x h2 (Ctx.dropEnv Γ₁ ρ') := by
  induction Γ₁ generalizing x with
  | nil => exact absurd hx (by simp)
  | cons α Γ₁' ih =>
      cases x with
      | zero =>
          obtain rfl : α = τ := by simpa using h1
          rfl
      | succ k => exact ih (by simpa using hx) (by simpa using h1) (by simpa using h2) ρ'.2

theorem Ctx.proj_dropEnv_ge {Γ₂ : Ctx} {σ τ : Ty} (Γ₁ : Ctx) {x : ℕ} (hx : Γ₁.length ≤ x)
    (h1 : (Γ₁ ++ σ :: Γ₂)[x + 1]? = some τ) (h2 : (Γ₁ ++ Γ₂)[x]? = some τ) (ρ' : 〚Γ₁ ++ σ :: Γ₂〛) :
    Ctx.proj (Γ₁ ++ σ :: Γ₂) (x + 1) h1 ρ' = Ctx.proj (Γ₁ ++ Γ₂) x h2 (Ctx.dropEnv Γ₁ ρ') := by
  induction Γ₁ generalizing x with
  | nil => rfl
  | cons α Γ₁' ih =>
      cases x with
      | zero => simp at hx
      | succ k => exact ih (by simpa using hx) (by simpa using h1) (by simpa using h2) ρ'.2

theorem Ctx.proj_insertEnv_eq {Γ₂ : Ctx} {σ : Ty} (Γ₁ : Ctx)
    (h : (Γ₁ ++ σ :: Γ₂)[Γ₁.length]? = some σ) (d : 〚σ〛) (ρ : 〚Γ₁ ++ Γ₂〛) :
    Ctx.proj (Γ₁ ++ σ :: Γ₂) Γ₁.length h (Ctx.insertEnv d Γ₁ ρ) = d := by
  induction Γ₁ with
  | nil => rfl
  | cons α Γ₁' ih => exact ih (by simp) ρ.2

theorem Ctx.proj_insertEnv_lt {Γ₂ : Ctx} {σ τ : Ty} (Γ₁ : Ctx) {x : ℕ} (hx : x < Γ₁.length)
    (h1 : (Γ₁ ++ σ :: Γ₂)[x]? = some τ) (h2 : (Γ₁ ++ Γ₂)[x]? = some τ) (d : 〚σ〛) (ρ : 〚Γ₁ ++ Γ₂〛) :
    Ctx.proj (Γ₁ ++ σ :: Γ₂) x h1 (Ctx.insertEnv d Γ₁ ρ) = Ctx.proj (Γ₁ ++ Γ₂) x h2 ρ := by
  induction Γ₁ generalizing x with
  | nil => exact absurd hx (by simp)
  | cons α Γ₁' ih =>
      cases x with
      | zero =>
          obtain rfl : α = τ := by simpa using h1
          rfl
      | succ k => exact ih (by simpa using hx) (by simpa using h1) (by simpa using h2) ρ.2

theorem Ctx.proj_insertEnv_gt {Γ₂ : Ctx} {σ τ : Ty} (Γ₁ : Ctx) {x : ℕ} (hx : Γ₁.length ≤ x)
    (h1 : (Γ₁ ++ σ :: Γ₂)[x + 1]? = some τ) (h2 : (Γ₁ ++ Γ₂)[x]? = some τ) (d : 〚σ〛)
    (ρ : 〚Γ₁ ++ Γ₂〛) :
    Ctx.proj (Γ₁ ++ σ :: Γ₂) (x + 1) h1 (Ctx.insertEnv d Γ₁ ρ) = Ctx.proj (Γ₁ ++ Γ₂) x h2 ρ := by
  induction Γ₁ generalizing x with
  | nil => rfl
  | cons α Γ₁' ih =>
      cases x with
      | zero => simp at hx
      | succ k => exact ih (by simpa using hx) (by simpa using h1) (by simpa using h2) ρ.2

/-! Semantic weakening: the denotation of a weakened derivation drops the inserted slot. -/
theorem HasType.denot_shift {Γ₂ : Ctx} {σ : Ty} (Γ₁ : Ctx) (ρ' : 〚Γ₁ ++ σ :: Γ₂〛) {t : Tm}
    {τ : Ty} : (ht : (Γ₁ ++ Γ₂) ⊢ t : τ) →
    〚(ht.shift Γ₁ Γ₂ σ)〛 ρ' = 〚ht〛 (Ctx.dropEnv Γ₁ ρ')
  | zero => rfl
  | «true» => rfl
  | «false» => rfl
  | succ ht => by
      change succ⊥ (〚(ht.shift Γ₁ Γ₂ σ)〛 ρ') = succ⊥ (〚ht〛 (Ctx.dropEnv Γ₁ ρ'))
      rw [HasType.denot_shift Γ₁ ρ' ht]
  | pred ht => by
      change pred⊥ (〚(ht.shift Γ₁ Γ₂ σ)〛 ρ') = pred⊥ (〚ht〛 (Ctx.dropEnv Γ₁ ρ'))
      rw [HasType.denot_shift Γ₁ ρ' ht]
  | zero? ht => by
      change zero?⊥ (〚(ht.shift Γ₁ Γ₂ σ)〛 ρ') = zero?⊥ (〚ht〛 (Ctx.dropEnv Γ₁ ρ'))
      rw [HasType.denot_shift Γ₁ ρ' ht]
  | «if» hb h₁ h₂ => by
      change cond (〚(hb.shift Γ₁ Γ₂ σ)〛 ρ')
          (〚(h₁.shift Γ₁ Γ₂ σ)〛 ρ', 〚(h₂.shift Γ₁ Γ₂ σ)〛 ρ')
        = cond (〚hb〛 (Ctx.dropEnv Γ₁ ρ'))
          (〚h₁〛 (Ctx.dropEnv Γ₁ ρ'), 〚h₂〛 (Ctx.dropEnv Γ₁ ρ'))
      rw [HasType.denot_shift Γ₁ ρ' hb, HasType.denot_shift Γ₁ ρ' h₁, HasType.denot_shift Γ₁ ρ' h₂]
  | app hf hu => by
      change (〚(hf.shift Γ₁ Γ₂ σ)〛 ρ') (〚(hu.shift Γ₁ Γ₂ σ)〛 ρ')
        = (〚hf〛 (Ctx.dropEnv Γ₁ ρ')) (〚hu〛 (Ctx.dropEnv Γ₁ ρ'))
      rw [HasType.denot_shift Γ₁ ρ' hf, HasType.denot_shift Γ₁ ρ' hu]
  | fix hf => by
      change ContinuousHom.fix (〚(hf.shift Γ₁ Γ₂ σ)〛 ρ')
        = ContinuousHom.fix (〚hf〛 (Ctx.dropEnv Γ₁ ρ'))
      rw [HasType.denot_shift Γ₁ ρ' hf]
  | @abs _ α _ _ he => by
      apply ContinuousHom.ext
      intro a
      change 〚he.shift (α :: Γ₁) Γ₂ σ〛 (a, ρ') = 〚he〛 (a, Ctx.dropEnv Γ₁ ρ')
      exact HasType.denot_shift (α :: Γ₁) (a, ρ') he
  | @var _ x _ hlook => by
      by_cases hx : x < Γ₁.length
      · have e : (Tm.var x).shift Γ₁.length = Tm.var x := by
          simp only [Tm.shift]; rw [ite_eq_left hx]
        have hlk : (Γ₁ ++ σ :: Γ₂)[x]? = some τ := by
          rw [List.getElem?_append_left hx]
          rw [List.getElem?_append_left hx] at hlook
          exact hlook
        rw [HasType.denot_congr e ((HasType.var hlook).shift Γ₁ Γ₂ σ) (HasType.var hlk)]
        exact Ctx.proj_dropEnv_lt Γ₁ hx hlk hlook ρ'
      · push Not at hx
        have e : (Tm.var x).shift Γ₁.length = Tm.var (x + 1) := by
          simp only [Tm.shift]; rw [ite_eq_right (by omega)]
        have hlk : (Γ₁ ++ σ :: Γ₂)[x + 1]? = some τ := by
          rw [List.getElem?_append_right (by omega : Γ₁.length ≤ x + 1),
            show x + 1 - Γ₁.length = (x - Γ₁.length) + 1 from by omega]
          rw [List.getElem?_append_right hx] at hlook
          exact hlook
        rw [HasType.denot_congr e ((HasType.var hlook).shift Γ₁ Γ₂ σ) (HasType.var hlk)]
        exact Ctx.proj_dropEnv_ge Γ₁ hx hlk hlook ρ'

/-! Proposition 27 — Substitution property of the semantic function. -/
theorem HasType.denot_subst {Γ₂ : Ctx} {σ : Ty} (Γ₁ : Ctx) {u : Tm} (hu : (Γ₁ ++ Γ₂) ⊢ u : σ)
    (ρ : 〚Γ₁ ++ Γ₂〛) {t : Tm} {τ : Ty} : (ht : (Γ₁ ++ σ :: Γ₂) ⊢ t : τ) →
    〚(HasType.subst Γ₁ Γ₂ σ hu ht)〛 ρ = 〚ht〛 (Ctx.insertEnv (〚hu〛 ρ) Γ₁ ρ)
  | zero => rfl
  | «true» => rfl
  | «false» => rfl
  | succ ht => by
      change succ⊥ (〚(HasType.subst Γ₁ Γ₂ σ hu ht)〛 ρ)
        = succ⊥ (〚ht〛 (Ctx.insertEnv (〚hu〛 ρ) Γ₁ ρ))
      rw [HasType.denot_subst Γ₁ hu ρ ht]
  | pred ht => by
      change pred⊥ (〚(HasType.subst Γ₁ Γ₂ σ hu ht)〛 ρ)
        = pred⊥ (〚ht〛 (Ctx.insertEnv (〚hu〛 ρ) Γ₁ ρ))
      rw [HasType.denot_subst Γ₁ hu ρ ht]
  | zero? ht => by
      change zero?⊥ (〚(HasType.subst Γ₁ Γ₂ σ hu ht)〛 ρ)
        = zero?⊥ (〚ht〛 (Ctx.insertEnv (〚hu〛 ρ) Γ₁ ρ))
      rw [HasType.denot_subst Γ₁ hu ρ ht]
  | «if» hb h₁ h₂ => by
      change cond (〚(HasType.subst Γ₁ Γ₂ σ hu hb)〛 ρ)
          (〚(HasType.subst Γ₁ Γ₂ σ hu h₁)〛 ρ, 〚(HasType.subst Γ₁ Γ₂ σ hu h₂)〛 ρ)
        = cond (〚hb〛 (Ctx.insertEnv (〚hu〛 ρ) Γ₁ ρ))
          (〚h₁〛 (Ctx.insertEnv (〚hu〛 ρ) Γ₁ ρ), 〚h₂〛 (Ctx.insertEnv (〚hu〛 ρ) Γ₁ ρ))
      rw [HasType.denot_subst Γ₁ hu ρ hb, HasType.denot_subst Γ₁ hu ρ h₁,
        HasType.denot_subst Γ₁ hu ρ h₂]
  | app hf ha => by
      change (〚(HasType.subst Γ₁ Γ₂ σ hu hf)〛 ρ) (〚(HasType.subst Γ₁ Γ₂ σ hu ha)〛 ρ)
        = (〚hf〛 (Ctx.insertEnv (〚hu〛 ρ) Γ₁ ρ)) (〚ha〛 (Ctx.insertEnv (〚hu〛 ρ) Γ₁ ρ))
      rw [HasType.denot_subst Γ₁ hu ρ hf, HasType.denot_subst Γ₁ hu ρ ha]
  | fix hf => by
      change ContinuousHom.fix (〚(HasType.subst Γ₁ Γ₂ σ hu hf)〛 ρ)
        = ContinuousHom.fix (〚hf〛 (Ctx.insertEnv (〚hu〛 ρ) Γ₁ ρ))
      rw [HasType.denot_subst Γ₁ hu ρ hf]
  | @abs _ α _ _ he => by
      apply ContinuousHom.ext
      intro a
      rw [show 〚hu〛 ρ = 〚hu.shift [] (Γ₁ ++ Γ₂) α〛 (a, ρ) from
        (HasType.denot_shift [] (a, ρ) hu).symm]
      exact HasType.denot_subst (α :: Γ₁) (hu.shift [] (Γ₁ ++ Γ₂) α) (a, ρ) he
  | @var _ x _ hlook => by
      rcases lt_trichotomy x Γ₁.length with hlt | heq | hgt
      · have e : Tm.subst Γ₁.length u (Tm.var x) = Tm.var x := by
          simp only [Tm.subst]; rw [ite_eq_right (by omega), ite_eq_left hlt]
        have hlk : (Γ₁ ++ Γ₂)[x]? = some τ := by
          rw [List.getElem?_append_left hlt]
          rw [List.getElem?_append_left hlt] at hlook
          exact hlook
        rw [HasType.denot_congr e (HasType.subst Γ₁ Γ₂ σ hu (HasType.var hlook)) (HasType.var hlk)]
        exact (Ctx.proj_insertEnv_lt Γ₁ hlt hlook hlk (〚hu〛 ρ) ρ).symm
      · subst heq
        have hστ : σ = τ := by
          have h := hlook
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h
          exact Option.some.inj h
        subst hστ
        have e : Tm.subst Γ₁.length u (Tm.var Γ₁.length) = u := ite_eq_left rfl
        rw [HasType.denot_congr e (HasType.subst Γ₁ Γ₂ σ hu (HasType.var hlook)) hu]
        exact (Ctx.proj_insertEnv_eq Γ₁ hlook (〚hu〛 ρ) ρ).symm
      · obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
        have e : Tm.subst Γ₁.length u (Tm.var (k + 1)) = Tm.var k := by
          simp only [Tm.subst]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
        have hlk : (Γ₁ ++ Γ₂)[k]? = some τ := by
          rw [List.getElem?_append_right (by omega : Γ₁.length ≤ k)]
          rw [List.getElem?_append_right (by omega : Γ₁.length ≤ k + 1),
            show k + 1 - Γ₁.length = (k - Γ₁.length) + 1 from by omega] at hlook
          simpa using hlook
        rw [HasType.denot_congr e (HasType.subst Γ₁ Γ₂ σ hu (HasType.var hlook)) (HasType.var hlk)]
        exact (Ctx.proj_insertEnv_gt Γ₁ (by omega) hlook hlk (〚hu〛 ρ) ρ).symm

/-! §6.4 — Soundness. Auxiliary computations on the lifted base operations. -/
theorem succ_bot_apply (x : Part Nat) : succ⊥ x = x.map Nat.succ := rfl
theorem pred_bot_apply (x : Part Nat) :
    pred⊥ x = x.bind (fun k => if k = 0 then Part.none else Part.some (k - 1)) := rfl

theorem pred_bot_succ_bot (x : Part Nat) : pred⊥ (succ⊥ x) = x := by
  rw [succ_bot_apply, pred_bot_apply]
  apply Part.ext
  intro n
  simp only [Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨a, ⟨m, hm, rfl⟩, hn⟩
    rw [ite_eq_right (Nat.succ_ne_zero m), Part.mem_some_iff, Nat.succ_sub_one] at hn
    rw [hn]; exact hm
  · intro hn
    exact ⟨n + 1, ⟨n, hn, rfl⟩, by
      rw [ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]; exact Part.mem_some n⟩

theorem zero?_bot_some_zero : zero?⊥ (Part.some 0) = Part.some Bool.true := rfl

theorem zero?_bot_succ_bot {x : Part Nat} (h : x.Dom) :
    zero?⊥ (succ⊥ x) = Part.some Bool.false := by
  rw [← Part.some_get h]
  rfl

theorem cond_true {D : Type} [Domain D] (p : D × D) : cond (Part.some Bool.true) p = p.1 := by
  rw [cond, dite_eq_left (show (Part.some Bool.true).Dom from trivial), Part.get_some]
  rfl

theorem cond_false {D : Type} [Domain D] (p : D × D) : cond (Part.some Bool.false) p = p.2 := by
  rw [cond, dite_eq_left (show (Part.some Bool.false).Dom from trivial), Part.get_some]
  rfl

/-! The result of a (big-step) evaluation is a value. -/
theorem Eval.isValue {t v : Tm} (h : t ⇓ v) : IsValue v := by
  induction h with
  | val hv => exact hv
  | succ _ ih => exact IsValue.succ ih
  | pred _ ih => cases ih with | succ hv => exact hv
  | zeroZ _ _ => exact IsValue.true
  | zeroS _ _ => exact IsValue.false
  | ifT _ _ _ ih => exact ih
  | ifF _ _ _ ih => exact ih
  | app _ _ _ ih => exact ih
  | fix _ ih => exact ih

/-! Type preservation (subject reduction) for closed terms. -/
noncomputable def HasType.preservation {t v : Tm} (h : t ⇓ v) :
    ∀ {τ}, ([] ⊢ t : τ) → ([] ⊢ v : τ) := by
  induction h with
  | val _ => intro _ ht; exact ht
  | succ _ ih => intro _ (succ ht'); exact (ih ht').succ
  | pred _ ih =>
      intro _ (pred ht')
      cases ih ht' with | succ hw => exact hw
  | zeroZ _ _ => intro _ (zero? _); exact HasType.true
  | zeroS _ _ => intro _ (zero? _); exact HasType.false
  | ifT _ _ _ ih1 => intro _ («if» _ h1 _); exact ih1 h1
  | ifF _ _ _ ih2 => intro _ («if» _ _ h2); exact ih2 h2
  | app _ _ ihf ih =>
      intro _ (app hf hu)
      cases ihf hf with
      | abs hbody => exact ih (HasType.subst ([] : Ctx) ([] : Ctx) _ hu hbody)
  | fix _ ih => intro _ (fix hf); exact ih (hf.app hf.fix)

/-! A value of ground type `ℕ` has a defined denotation (it is a numeral). -/
theorem HasType.valDom_nat {v : Tm} (hval : IsValue v) :
    ∀ (hv : [] ⊢ v : ℕ) (ρ : 〚([] : Ctx)〛), (〚hv〛 ρ).Dom := by
  induction hval with
  | zero => intro hv ρ; cases hv; trivial
  | succ _ ih => intro hv ρ; cases hv with | succ hv' => exact ih hv' ρ
  | «true» => intro hv _; cases hv
  | «false» => intro hv _; cases hv
  | abs => intro hv _; cases hv

/-! Theorem 28 — Soundness: if `t ⇓ v` then `t` and `v` have equal denotations. -/
theorem HasType.soundness {t v : Tm} (h : t ⇓ v) :
    ∀ {τ} (ht : [] ⊢ t : τ) (hv : [] ⊢ v : τ) (ρ : 〚([] : Ctx)〛), 〚ht〛 ρ = 〚hv〛 ρ := by
  induction h with
  | val _ => intro _ ht hv _; rw [HasType.subsingleton ht hv]
  | succ _ ih =>
      intro _ (succ ht') (succ hv') ρ
      change succ⊥ (〚ht'〛 ρ) = succ⊥ (〚hv'〛 ρ)
      rw [ih ht' hv' ρ]
  | pred _ ih =>
      intro _ (pred ht') hv ρ
      change pred⊥ (〚ht'〛 ρ) = 〚hv〛 ρ
      rw [ih ht' (HasType.succ hv) ρ]
      exact pred_bot_succ_bot _
  | zeroZ _ ih =>
      intro _ (zero? ht') hv ρ
      change zero?⊥ (〚ht'〛 ρ) = 〚hv〛 ρ
      rw [ih ht' HasType.zero ρ, HasType.subsingleton hv HasType.true]
      rfl
  | @zeroS _ w h ih =>
      intro _ (zero? ht') hv ρ
      cases HasType.preservation h ht' with
      | succ hw =>
        change zero?⊥ (〚ht'〛 ρ) = 〚hv〛 ρ
        rw [ih ht' (HasType.succ hw) ρ, HasType.subsingleton hv HasType.false]
        change zero?⊥ (succ⊥ (〚hw〛 ρ)) = Part.some Bool.false
        have hval : IsValue w := by cases h.isValue with | succ hvw => exact hvw
        exact zero?_bot_succ_bot (HasType.valDom_nat hval hw ρ)
  | ifT _ _ ihb ih1 =>
      intro _ («if» htb ht1 ht2) hv ρ
      change cond (〚htb〛 ρ) (〚ht1〛 ρ, 〚ht2〛 ρ) = 〚hv〛 ρ
      rw [ihb htb HasType.true ρ]
      change cond (Part.some Bool.true) (〚ht1〛 ρ, 〚ht2〛 ρ) = 〚hv〛 ρ
      rw [cond_true]
      exact ih1 ht1 hv ρ
  | ifF _ _ ihb ih2 =>
      intro _ («if» htb ht1 ht2) hv ρ
      change cond (〚htb〛 ρ) (〚ht1〛 ρ, 〚ht2〛 ρ) = 〚hv〛 ρ
      rw [ihb htb HasType.false ρ]
      change cond (Part.some Bool.false) (〚ht1〛 ρ, 〚ht2〛 ρ) = 〚hv〛 ρ
      rw [cond_false]
      exact ih2 ht2 hv ρ
  | app hf _ ihf ihev =>
      intro _ (app htf htu) hv ρ
      cases HasType.preservation hf htf with
      | abs hbody =>
        change (〚htf〛 ρ) (〚htu〛 ρ) = 〚hv〛 ρ
        rw [ihf htf (HasType.abs hbody) ρ]
        exact (HasType.denot_subst ([] : Ctx) htu ρ hbody).symm.trans
          (ihev (HasType.subst ([] : Ctx) ([] : Ctx) _ htu hbody) hv ρ)
  | fix _ ih =>
      intro _ (fix htf) hv ρ
      change ContinuousHom.fix (〚htf〛 ρ) = 〚hv〛 ρ
      rw [← ih (htf.app htf.fix) hv ρ]
      change ContinuousHom.fix (〚htf〛 ρ) = (〚htf〛 ρ) (ContinuousHom.fix (〚htf〛 ρ))
      exact (fix_eq (〚htf〛 ρ)).symm

/-! Proposition 29 — Divergence: a closed nat-term with denotation `⊥` cannot evaluate. -/
theorem HasType.divergence {t : Tm} (ht : [] ⊢ t : ℕ) (h : 〚ht〛 () = ⊥) : Diverges t := by
  intro v hv
  have htv := HasType.preservation hv ht
  have hdom : (〚htv〛 ()).Dom := HasType.valDom_nat hv.isValue htv ()
  rw [← HasType.soundness hv ht htv (), h] at hdom
  exact hdom

/-! Compositionality: the denotation of a filled evaluation context depends on the hole only
through its denotation. Hence denotationally equal terms are interchangeable in every context. -/
theorem HasTypeCtx.compositionality {Δ : Ctx} {σ : Ty} {t₁ t₂ : Tm}
    (h₁ : Δ ⊢ t₁ : σ) (h₂ : Δ ⊢ t₂ : σ) (he : 〚h₁〛 = 〚h₂〛)
    {Γ : Ctx} {τ : Ty} {C : EvCtx} (hC : Γ ⊢[Δ, σ] C : τ) :
    〚hC.fill h₁〛 = 〚hC.fill h₂〛 := by
  induction hC with
  | hole => exact he
  | succ _ ih
  | pred _ ih
  | zero? _ ih
  | ifC _ _ _ ih
  | ifT _ _ _ ih
  | ifF _ _ _ ih
  | abs _ ih
  | appL _ _ ih
  | appR _ _ ih
  | fix _ ih => simp only [HasTypeCtx.fill, HasType.denot]; rw [ih h₁ h₂ he]

set_option hygiene false in
scoped notation:50 d "<| " t " : " τ => Approx τ d t

/-! Definition 30 — Formal approximation (the logical relation underlying computational
adequacy). `d ◁ t : τ` relates a semantic value `d : 〚τ〛` to a closed term `t`. At base types it
says every defined value of `d` is realised by an evaluation of `t`; at function types it is the
usual logical lifting. `⊥` approximates every term, the base clauses being vacuous when `d` is
undefined. -/
def Approx : (τ : Ty) → 〚τ〛 → Tm → Type
  | .nat, d, t => ∀ n : ℕ, d = Part.some n → t ⇓ Tm.numeral n
  | .bool, d, t => ∀ b : Bool, d = Part.some b → t ⇓ (if b then true else false)
  | .arrow σ τ, f, t => ∀ (d : 〚σ〛) (u : Tm), (d <| u : σ) → (f d <| t u : τ)

set_option hygiene false in
scoped notation:50 ρ " <|ₛ " γ " : " Γ => Approx.Subst Γ ρ γ

/-! Formal approximation for parallel substitutions. An environment `ρ : 〚Γ〛` is approximated by
a substitution `γ` when, slot by slot, each component value of `ρ` approximates the term that `γ`
assigns to that variable. -/
def Approx.Subst : (Γ : Ctx) → 〚Γ〛 → Subst → Type
  | [], _, _ => Unit
  | τ :: Γ, ρ, γ => (ρ.1 <| γ 0 : τ) × (ρ.2 <|ₛ (fun x => γ (x + 1)) : Γ)

end PCF
