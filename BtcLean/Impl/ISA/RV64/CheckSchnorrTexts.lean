import BtcLean.Impl.ISA.RV64.CheckSchnorrFrame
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

/-- The stack block of the function and of all calls. The method of the
key needs 144 bytes for its frame and 48 KiB below it. -/
abbrev block : Word × Nat := (18446744073709502320#64, 49504)

/-- The linked code outside libsecp256k1. -/
structure Texts (p : Permissions) (m : Memory) : Prop where
  /-- The four routines. -/
  routines : ∀ R ∈ [routine, SchnorrHash.routine, XOnly.ctorRoutine, XOnly.verifyRoutine],
    Mapped R.base R.code m ∧ TextAccess p R.base R.code.size
  /-- The services that hash and copy. -/
  services : ∀ k : Service, Mapped k.base k.code m ∧ TextAccess p k.base k.code.size

/-- The stack that the function needs. -/
structure Stack (p : Permissions) (sp : Word) : Prop where
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : sp.toNat % 16 = 0
  /-- The block is readable. -/
  read : Span p.readable (sp + block.1) block.2
  /-- The block is writable. -/
  write : Span p.writable (sp + block.1) block.2

variable {p : Permissions} {sp d : Word} {m heap : Memory} {rs : List (Word × Nat)}

/-- The code survives writes to writable ranges. -/
theorem Texts.after (h : Texts p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : Texts p heap := by
  have apart {b : Word} {k : Nat} (ex : Span p.executable b k) : Clear rs b k :=
    fun r mem => Eval.WitnessHash.codeAway (own r mem) ex
  exact ⟨fun R mem => ⟨keep.mapped (apart (h.routines R mem).2.2) (h.routines R mem).1,
      (h.routines R mem).2⟩,
    fun k => ⟨keep.mapped (apart (h.services k).2.2) (h.services k).1, (h.services k).2⟩⟩

/-- A range of the block can be accessed. -/
theorem Stack.part {ok : Word → Prop} (h : Span ok (sp + block.1) block.2) (o : Word) (n : Nat)
    (fit : (o - block.1).toNat + n ≤ block.2) : Span ok (sp + o) n := by
  have := h.field (o - block.1).toNat n fit
  rwa [StackBlock.rebase block] at this

/-- A frame at an offset divisible by 16 is aligned. -/
theorem Stack.even (h : Stack p sp) (fit : d.toNat % 16 = 0) : (sp + d).toNat % 16 = 0 := by
  have := h.aligned
  rw [BitVec.toNat_add]
  omega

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
