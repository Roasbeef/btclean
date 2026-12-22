import BtcLean.Impl.ISA.RV64.VerifyKeyHashReadCalls
import BtcLean.Impl.ISA.RV64.VerifyVectorReadStack

/-!
  # The commitment allocation and byte transfer

  Checked claims:
  * The allocator and move receive the checked arguments from the direct push.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open VerifySequenceFixture (kept)
open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {w u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a out : State}
open Core.SequencePool (payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Eval.Payload.Sequence (protectSpan)
open Eval.Payload.Sequence (retain retainedSpan)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open Eval.Payload.Sequence (SpareNew)
variable {reserved : Word → Prop} {flags : Word}
  {outer : (Nat → Word) → Memory → Prop}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The memmove call target and its linked stub survive stack
publication and the read of the twenty commitment bytes. -/
theorem LiteralRead.vectorMoveFrom
    (run : LiteralRead ptr address array hash signature key w u reserved)
    (cont : VectorContinued ptr address array hash signature key t w flags outer)
    (stack : VectorStacked ptr address array fresh signature key out t)
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (res : VectorReservation reserved ptr address array signature key)
    (size : hash.length = 20) :
    Memmove.Resolved permissions 0 0x5300 u.mem := by
  obtain ⟨code, ex, read, target, bit⟩ := origin.move size
  have loaded := stack.mapped (kept (by decide)) (away (by decide)) (away (by decide)) code
  obtain ⟨_, _, mem, _, _, _, _, _, regs, _⟩ := cont
  have same := stack.read (kept (a := coreRV64MemmoveSlot) (n := 8) (by decide))
    (away (by decide)) (away (by decide))
  rw [← mem] at loaded same
  obtain ⟨path, _, _, keep, _⟩ := run
  rw [regs.1.1] at keep
  refine ⟨Eval.Numeric.ViaNew.mapped path loaded ex (protectSpan (res.span (by decide))),
    ex, read, ?_, bit⟩
  exact (Kept.external keep (protectSpan (res.span (by decide))) (away (by decide))
    (away (by decide))).trans (same.trans target)

/-- The original heap service now handles the fourth payload.
The array stays in place and memmove copies the full commitment. -/
theorem LiteralRead.vectorCallsFrom
    (run : LiteralRead ptr address array hash signature key w u reserved)
    (cont : VectorContinued ptr address array hash signature key t w flags outer)
    (stack : VectorStacked ptr address array fresh signature key out t)
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (supply : Supply ptr address array signature key w reserved)
    (res : VectorReservation reserved ptr address array signature key)
    (size : hash.length = 20) :
    let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
    let owned := retain reserved items (reader 20) 20
    SpareNew permissions owned respond coreRV64EvalScriptBase (child sp) array 4 hash.length u ∧
    Eval.Payload.Spare.Library permissions (during owned (child sp))
      respond 0 0x5300 array 4 hash.length u.mem := by
  have resolved := run.vectorMoveFrom cont stack origin res size
  obtain ⟨_, _, _, _, _, _, _, _, regs, _⟩ := cont
  have top := (run.registers regs).1.1
  obtain ⟨_, _, _, insert⟩ := supply
  obtain ⟨_, _, req⟩ := insert (reader 20) u run.1
  rw [Eval.Payload.Sequence.InsertHeap, ite_eq_right (by decide), top] at req
  rw [size]
  exact ⟨req.1, fun many => ⟨resolved,
    duringSpan (retainedSpan (res.span (by decide))) (away (by decide)),
    duringSpan (retainedSpan (res.span (by decide))) (away (by decide)), req.2 many⟩⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
