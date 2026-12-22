import BtcLean.Impl.ISA.RV64.VerifyKeyHashReadStack
import BtcLean.Impl.ISA.RV64.VerifyVectorLiteral

/-!
  # Reserving the saved vector during a literal read

  Checked claims:
  * The reader does not disturb any of the three active headers or their payloads.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
variable {hash signature key : List UInt8} {ptr address array fresh : Word} {w u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a : State}
open Core.SequencePool (payload)
open BtcLean.Impl.ISA.SpendImages
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)
open Core.StackItems (prior)
open Eval.Payload (Kept)
variable {reserved : Word → Prop} {flags : Word}
  {outer : (Nat → Word) → Memory → Prop}

/-- Extending the set of live bytes must keep all three active
items separate from the additional region. -/
def VectorReservation (reserved : Word → Prop) (ptr address array : Word)
    (signature key : List UInt8) : Prop :=
  let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
  (∀ a, live a → reserved a) ∧
    ∀ {mem regs}, Eval.Payload.Sequence.Incoming permissions live mem regs items array 4 →
      Eval.Payload.Sequence.Incoming permissions reserved mem regs items array 4

/-- All original live spans remain protected by the reservation. -/
theorem VectorReservation.span (res : VectorReservation reserved ptr address array signature key)
    {a : Word} {n : Nat} (fit : a.toNat + n ≤ 0x1000000) : Span reserved a n :=
  (kept fit).mono res.1

/-- The checked reader updates its own vector and slots, preserving
the stack header, its three occupied slots and all their payloads. -/
theorem LiteralRead.vectorStoreFrom
    (run : LiteralRead ptr address array hash signature key w u reserved)
    (cont : VectorContinued ptr address array hash signature key t w flags outer)
    (res : VectorReservation reserved ptr address array signature key)
    (size : hash.length = 20) :
    let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
    Eval.Payload.Initial.Slots permissions reserved u.mem (sp + 56) items array 4 (reader 20)
      20 := by
  obtain ⟨_, _, _, _, _, _, dst, _, regs, stack, _⟩ := cont
  have stack := res.2 stack
  obtain ⟨_, _, keep, _, _, _, fresh, _⟩ := run.2
  rw [regs.1.1] at keep
  change Core.Heap.Fresh _ _ _ _ _ _ hash.length at fresh
  rw [size] at fresh
  have child : Span reserved (child sp + -112) 112 := res.span (by decide)
  have frame : Span reserved (Verify.child sp) 1744 := res.span (by decide)
  have vec : Span reserved (sp + 56) 24 := res.span (by decide)
  obtain ⟨contents, owned, slots⟩ := stack.contents
  have head := stack.header
  rw [dst] at head
  refine ⟨stack.pos, stack.fits, Kept.header keep (protectSpan vec) (away (by decide))
    (away (by decide)) head, ⟨contents.after (Core.StackItems.headersOfReads ?_)
      (owned.protectedReads ?_), owned, slots⟩, fresh⟩
  · intro i k fit
    have bound := fit.trans (Nat.mul_le_mul_left 24 stack.fits)
    exact Kept.external keep ((regionSpan _ slots.2.1.1).field _ _ bound)
      ((slots.apart (prior _ child)).flip.field _ _ bound)
      ((slots.apart (prior _ frame)).flip.field _ _ bound)
  exact fun _ _ span gap =>
    Kept.external keep (span.mono fun _ hx => .inl hx) (gap _ _ child) (gap _ _ frame)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
