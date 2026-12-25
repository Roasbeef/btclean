import BtcLean.Impl.ISA.RV64.CheckSchnorrFrame
import BtcLean.Impl.ISA.RV64.CheckSchnorrStack
import BtcLean.Impl.ISA.RV64.XOnlyCtorFrame
import BtcLean.Impl.ISA.RV64.XOnlyVerifyFrame
import BtcLean.Impl.ISA.StackNested

/-!
  # The code and the stack of RV64 CheckSchnorrSignature

  The function calls the signature hash and two methods of XOnlyPubKey.
  Their frames and the stack of all further calls lie below its own frame.

  Checked claims:
  * Each of the four routines gets its environment from one block of the
    stack.
  * The code survives writes to writable ranges.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open CoreSha (Service)
open Hasher (Routine Env)
open StackBlock (Nested)

/-- The linked code outside libsecp256k1. -/
structure Texts (p : Permissions) (m : Memory) : Prop where
  /-- The four routines. -/
  routines : ∀ R ∈ [routine, SchnorrHash.routine, XOnly.ctorRoutine, XOnly.verifyRoutine],
    Mapped R.base R.code m ∧ TextAccess p R.base R.code.size
  /-- The services that hash and copy. -/
  services : ∀ k : Service, Mapped k.base k.code m ∧ TextAccess p k.base k.code.size

variable {p : Permissions} {sp d : Word} {m heap : Memory} {rs : List (Word × Nat)}

/-- The code survives writes to writable ranges. -/
theorem Texts.after (h : Texts p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : Texts p heap := by
  have apart {b : Word} {k : Nat} (ex : Span p.executable b k) : Clear rs b k :=
    fun r mem => Eval.WitnessHash.codeAway (own r mem) ex
  exact ⟨fun R mem => ⟨keep.mapped (apart (h.routines R mem).2.2) (h.routines R mem).1,
      (h.routines R mem).2⟩,
    fun k => ⟨keep.mapped (apart (h.services k).2.2) (h.services k).1, (h.services k).2⟩⟩

/-- The environment of a routine whose frame starts at offset `d`. -/
theorem Stack.env (h : Stack p sp) (texts : Texts p m) (R : Routine)
    (mem : R ∈ [routine, SchnorrHash.routine, XOnly.ctorRoutine, XOnly.verifyRoutine])
    (fit : Nested block R.zone d) (even : d.toNat % 16 = 0) : Env R p (sp + d) m := by
  have shift : sp + d + Eval.WitnessHash.below.1 = sp + (d + Eval.WitnessHash.below.1) :=
    BitVec.add_assoc ..
  refine ⟨texts.routines R mem, texts.services, h.even even, ?_, ?_⟩
  · rw [shift]; exact Stack.part h.read _ _ fit
  · rw [shift]; exact Stack.part h.write _ _ fit

end BtcLean.Impl.ISA.RV64.CheckSchnorr
