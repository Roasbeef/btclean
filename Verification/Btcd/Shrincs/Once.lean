import Shrincs.TopLayer

/-!
  # The top layer's initialization flag

  A fresh key owns the whole receiver, so its first lock acquisition is
  uncontended. Once the jobs have run, a fractional share of the receiver
  suffices to read the completion flag.

  Checked claims:
  - `wpOnce` proves both cases of `OnceContract` from the translated methods.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
namespace ShrincsGo

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [sync.Assumptions]

private theorem wpAtomicRead (p : Loc) (v : w32) (dq : DFrac) :
    {{ (p ↦{dq} v : IProp GF) }}
      (App (Val (@! sync.atomic.LoadUint32)) (Val #p))
    {{ RET #v; p ↦{dq} v }} := by
  wp_start as Hv
  wp_apply_core wp_load_bytes_typed _ _ p dq v $$ Hv
  iintro Hv
  iapply HΦ $$ Hv

private theorem wpAtomicWrite (p : Loc) (v : w32) :
    {{ (p ↦ v : IProp GF) }}
      (App (App (Val (@! sync.atomic.StoreUint32)) (Val #p)) (Val #(W32 1)))
    {{ RET #(); p ↦ (W32 1) }} := by
  wp_start as Hv
  wp_apply_core wp_swap_bytes_typed _ _ p v (W32 1) $$ Hv
  iintro Hv
  wp_pures
  iapply HΦ $$ Hv

private theorem wpAtomicCAS (p : Loc) (v w : w32) :
    {{ (p ↦ v : IProp GF) }}
      (App (App (App (Val (@! sync.atomic.CompareAndSwapInt32)) (Val #p)) (Val #v)) (Val #w))
    {{ RET #true; p ↦ w }} := by
  wp_start as Hv
  wp_apply_core wp_cmpxchg_bytes_suc_typed p v v w _ _ rfl $$ Hv
  iintro Hv
  wp_pures
  iapply HΦ $$ Hv

private theorem wpReadFlag (p : Loc) (b : sync.atomic.Bool') (dq : DFrac) :
    {{ (p ↦{dq} b : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType sync.atomic.Bool'.ty @!! go!"Load")) (Val #()))
    {{ RET #(!decide (b.v' = W32 0)); p ↦{dq} b }} := by
  wp_start as Hb
  ihave %Hn := typedPointsto_not_null _ _ _ $$ Hb
  iStructNamed Hb
  wp_auto
  wp_apply wpAtomicRead _ b.v' dq $$ v with Hv
  iapply HΦ
  iapply typedPointsto_combine _ _ _ Hn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

private theorem wpSetFlag (p : Loc) (b : sync.atomic.Bool') :
    {{ (p ↦ b : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType sync.atomic.Bool'.ty @!! go!"Store")) (Val #true))
    {{ RET #(); p ↦ { b with v' := W32 1 } }} := by
  wp_start as Hb
  ihave %Hn := typedPointsto_not_null _ _ _ $$ Hb
  iStructNamed Hb
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  wp_apply wpAtomicWrite _ b.v' $$ v with Hv
  iapply HΦ
  iapply typedPointsto_combine _ _ _ Hn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

private theorem wpInternalAcquire (p : Loc) :
    {{ (p ↦ (zeroValDef : internal.sync.Mutex) : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType internal.sync.Mutex.ty @!! go!"Lock")) (Val #()))
    {{ RET #(); p ↦ { (zeroValDef : internal.sync.Mutex) with state' := W32 1 } }} := by
  wp_start as Hm
  ihave %Hn := typedPointsto_not_null _ _ _ $$ Hm
  simp only [internal.sync.mutexLocked]
  wp_auto
  wp_for
  iStructNamed Hm
  simp only [show (zeroValDef : internal.sync.Mutex).state' = W32 0 from rfl]
  wp_apply wpAtomicCAS _ (W32 0) (W32 1) $$ state with Hstate
  cleanup_bool_decide
  wp_auto
  iapply HΦ
  iapply typedPointsto_combine _ _ _ Hn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

private theorem wpInternalRelease (p : Loc) :
    {{ (p ↦ { (zeroValDef : internal.sync.Mutex) with state' := W32 1 } : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType internal.sync.Mutex.ty @!! go!"Unlock")) (Val #()))
    {{ RET #(); p ↦ (zeroValDef : internal.sync.Mutex) }} := by
  wp_start as Hm
  ihave %Hn := typedPointsto_not_null _ _ _ $$ Hm
  iStructNamed Hm
  simp only [internal.sync.mutexLocked]
  wp_auto
  wp_apply wpAtomicCAS _ (W32 1) (W32 0) $$ state with Hstate
  iapply HΦ
  iapply typedPointsto_combine _ _ _ Hn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

/-- This is the mutex immediately after an uncontended first acquisition. -/
noncomputable def lockedMutex : sync.Mutex :=
  { (zeroValDef : sync.Mutex) with
    mu' := { (zeroValDef : internal.sync.Mutex) with state' := W32 1 } }

/-- Locking a fresh mutex succeeds on the first compare-and-swap. -/
theorem wpAcquireFresh (p : Loc) :
    {{ (p ↦ (zeroValDef : sync.Mutex) : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType sync.Mutex.ty @!! go!"Lock")) (Val #()))
    {{ RET #(); p ↦ lockedMutex }} := by
  wp_start as Hm
  ihave %Hn := typedPointsto_not_null _ _ _ $$ Hm
  iStructNamed Hm
  wp_auto
  wp_apply wpInternalAcquire _ $$ mu with Hmu
  iapply HΦ
  iapply typedPointsto_combine _ _ _ Hn
  simp only [TypedPointsto.typedPointstoDef, lockedMutex]
  iframe

/-- Releasing the uncontended lock restores the mutex to its initial state. -/
theorem wpReleaseFresh (p : Loc) :
    {{ (p ↦ lockedMutex : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType sync.Mutex.ty @!! go!"Unlock")) (Val #()))
    {{ RET #(); p ↦ (zeroValDef : sync.Mutex) }} := by
  wp_start as Hm
  ihave %Hn := typedPointsto_not_null _ _ _ $$ Hm
  iStructNamed Hm
  wp_auto
  simp only [lockedMutex]
  wp_apply wpInternalRelease _ $$ mu with Hmu
  iapply HΦ
  iapply typedPointsto_combine _ _ _ Hn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

private noncomputable def initialized : sync.Once :=
  { (zeroValDef : sync.Once) with
    done' := { (zeroValDef : sync.atomic.Bool') with v' := W32 1 } }

private theorem wpOnceSlow (p : Loc) (f : GoFunc) (P Q : IProp GF) :
    {{ (p ↦ (zeroValDef : sync.Once) ∗ P ∗
        (P -∗ WP (App (Val #f) (Val #())) {{ fun v => iprop(⌜v = #()⌝ ∗ Q) }}) : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType sync.Once.ty @!! go!"doSlow")) (Val #f))
    {{ RET #(); p ↦ initialized ∗ Q }} := by
  wp_start as ⟨Ho, HP, Hf⟩
  ihave %Hn := typedPointsto_not_null _ _ _ $$ Ho
  iStructNamed Ho
  wp_apply wp_with_defer as %defer Hdefer
  wp_apply wpAcquireFresh _ $$ m with Hm
  wp_apply wpReadFlag _ (zeroValDef : sync.atomic.Bool') (DFrac.own 1) $$ done with Hdone
  wp_bind (App (Val #f) (Val #()))
  iapply wp_wand $$ (Hf $$ HP)
  iintro %v ⟨%Hv, HQ⟩
  subst v
  wp_auto
  wp_apply wpSetFlag _ _ $$ Hdone with Hdone
  wp_apply wpReleaseFresh _ $$ Hm with Hm
  iapply HΦ
  iframe HQ
  iapply typedPointsto_combine _ _ _ Hn
  simp only [TypedPointsto.typedPointstoDef, initialized]
  iframe

/-- A fresh Once invokes the closure and records completion, while a completed
Once preserves any fractional share of its receiver without invoking the closure. -/
theorem wpOnce : OnceContract (GF := GF) := by
  constructor
  · intro p f P Q
    wp_start as ⟨Ho, HP, Hf⟩
    ihave %Hn := typedPointsto_not_null _ _ _ $$ Ho
    iStructNamed Ho
    wp_auto
    wp_apply wpReadFlag _ (zeroValDef : sync.atomic.Bool') (DFrac.own 1) $$ done with Hdone
    wp_apply wpOnceSlow p f P Q $$ [«_#0» Hdone m HP Hf] as ⟨Ho, HQ⟩
    · iframe HP Hf
      iapply typedPointsto_combine _ _ _ Hn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    iapply HΦ
    iframe
    ipureintro; exact (by decide : W32 1 ≠ W32 0)
  · intro p f b dq hd
    wp_start as Ho
    ihave %Hn := typedPointsto_not_null _ _ _ $$ Ho
    iStructNamed Ho
    wp_auto
    wp_apply wpReadFlag _ b.done' dq $$ done with Hdone
    simp only [hd, decide_false, Bool.not_false, Bool.not_true]
    wp_auto
    iapply HΦ
    iapply typedPointsto_combine _ _ _ Hn
    simp only [TypedPointsto.typedPointstoDef]
    iframe

end ShrincsGo
end Perennial
