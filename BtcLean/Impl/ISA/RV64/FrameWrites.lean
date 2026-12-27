import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.RV64.HasherEnv
import BtcLean.Impl.ISA.RV64.HasherPoint

/-!
  # Frame writes whose values do not matter on RV64

  A compiler copies small objects to the frame byte by byte. A proof that needs
  only the changed ranges can forget the written values. It then follows a long
  block without a growing term for the memory.

  Checked claims:
  * A block goes on after a store to the frame for every memory that differs
    from the first one only in the listed ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Hasher

open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE)
open StackBlock (spots spotStore)

variable {R : Routine} {p : Permissions} {sp o v pc : Word} {os : List (Word × Nat)}
  {m heap : Memory} {n : Nat} {r : Nat → Word} {post : State → Prop}

/-- One of the listed ranges includes the slot. -/
def Listed (os : List (Word × Nat)) (o : Word) (n : Nat) : Prop :=
  ∃ r ∈ os, (o - r.1).toNat + n ≤ r.2

instance (os : List (Word × Nat)) (o : Word) (n : Nat) : Decidable (Listed os o n) :=
  inferInstanceAs (Decidable (∃ r ∈ os, (o - r.1).toNat + n ≤ r.2))

/-- A store to a listed range of the frame, after which the block goes on for
every memory that differs in these ranges only. -/
theorem Env.toss (env : Env R p sp m) (done : Changes (spots sp os) m heap) (slot : Slot R o n)
    (listed : Listed os o n)
    (run : ∀ heap, Changes (spots sp os) m heap → CheckedArrives p ⟨pc, r, heap⟩ post) :
    DataAccess p.writable (sp + o) n ∧
      CheckedArrives p ⟨pc, r, storeLE n heap (sp + o) v⟩ post := by
  obtain ⟨q, own, fit⟩ := listed
  exact ⟨⟨(env.get slot).1, env.store o n slot.1⟩,
    run _ (done.trans (spotStore own fit heap v))⟩

/-- The same with a fact about the memory that the store establishes. -/
theorem Env.hold {J : Memory → Prop} (env : Env R p sp m) (done : Changes (spots sp os) m heap)
    (slot : Slot R o n) (listed : Listed os o n) (now : J (storeLE n heap (sp + o) v))
    (run : ∀ heap, Changes (spots sp os) m heap → J heap → CheckedArrives p ⟨pc, r, heap⟩ post) :
    DataAccess p.writable (sp + o) n ∧
      CheckedArrives p ⟨pc, r, storeLE n heap (sp + o) v⟩ post := by
  obtain ⟨q, own, fit⟩ := listed
  exact ⟨⟨(env.get slot).1, env.store o n slot.1⟩,
    run _ (done.trans (spotStore own fit heap v)) now⟩

/-- Follow one store to the frame and forget its value. The first names are the
environment, the changes so far, the mapped code, the access to it, the entry
and the linked bytes. The listed facts rewrite registers to offsets from the
stack pointer. -/
scoped macro "rv_toss " env:ident done:ident code:ident ex:ident base:ident image:ident
    " with " "[" facts:ident,* "]" : tactic =>
  `(tactic|
    (simp (config := { failIfUnchanged := false }) only [$[$facts:term],*]
     refine Env.toss $env $done (by decide) (by decide) ?_
     clear $code $done
     intro _ $done:ident
     have $code:ident : BtcLean.Impl.Btcd.RiscV.Text.Mapped $base $image _ :=
       (Env.within $env $done (by decide)).text.1
     rv_window $code $ex))

/-- Follow one store to the frame and keep a fact about the memory. The names
are those of `rv_toss` with the name of the fact and its proof after the store.
The listed facts rewrite registers to offsets from the stack pointer. -/
scoped macro "rv_hold " env:ident done:ident code:ident ex:ident base:ident image:ident fact:ident
    " with " "[" facts:ident,* "]" " := " now:term : tactic =>
  `(tactic|
    (simp (config := { failIfUnchanged := false }) only [$[$facts:term],*]
     refine Env.hold $env $done (by decide) (by decide) $now ?_
     clear $code $done $fact
     intro _ $done:ident $fact:ident
     have $code:ident : BtcLean.Impl.Btcd.RiscV.Text.Mapped $base $image _ :=
       (Env.within $env $done (by decide)).text.1
     rv_window $code $ex))

/-- Discharge the access conditions at the front of the goal with the listed
proofs. -/
scoped macro "rv_loads " "[" proofs:term,* "]" : tactic =>
  `(tactic| repeat refine And.intro (by first $[| exact $proofs]*) ?_)

end BtcLean.Impl.ISA.RV64.Hasher
