import BtcLean.Impl.ISA.RV64.VerifyKeyHashReadLayout

/-!
  # The RV64 Core insertion services after the commitment read

  The private counter remains at three. The reader call can
  change the payload buffer without retargeting the copy stub.

  Checked claims:
  * The copy stub and resolved memmove target survive the reader call.
  * The insertion can use the existing array with the reached allocator.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}


open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)

open Eval.Payload.Sequence (SpareNew)

variable {reserved : Word → Prop} {flags : Word}
  {outer : (Nat → Word) → Memory → Prop}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The memmove call target and its linked stub survive stack
publication and the read of the twenty commitment bytes. -/
theorem LiteralRead.moveFrom
    (run : LiteralRead ptr address array hash signature key w u reserved)
    (cont : Continued ptr address array hash signature key t w flags outer)
    (stack : Stacked ptr address array fresh signature key out t)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (res : Reservation reserved ptr address array signature key)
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

/-- The clear-flag call retains the memmove target. -/
theorem LiteralRead.move (run : LiteralRead ptr address array hash signature key w u)
    (cont : Continued ptr address array hash signature key t w)
    (stack : Stacked ptr address array fresh signature key out t)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) :
    Memmove.Resolved permissions 0 0x5300 u.mem :=
  run.moveFrom cont stack origin.history .original size

/-- The original heap service now handles the fourth payload.
The array stays in place and memmove copies the full commitment. -/
theorem LiteralRead.callsFrom
    (run : LiteralRead ptr address array hash signature key w u reserved)
    (cont : Continued ptr address array hash signature key t w flags outer)
    (stack : Stacked ptr address array fresh signature key out t)
    (origin : HandlerHistory sig hash signature key ptr address array fresh out)
    (supply : Supply ptr address array signature key w reserved)
    (res : Reservation reserved ptr address array signature key)
    (size : hash.length = 20) :
    let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
    let owned := retain reserved items (reader 20) 20
    SpareNew permissions owned respond coreRV64EvalScriptBase (child sp) array 4 hash.length u ∧
    Eval.Payload.Spare.Library permissions (during owned (child sp))
      respond 0 0x5300 array 4 hash.length u.mem := by
  have resolved := run.moveFrom cont stack origin res size
  obtain ⟨_, _, _, _, _, _, _, _, regs, _⟩ := cont
  have top := (run.registers regs).1.1
  obtain ⟨_, _, _, insert⟩ := supply
  obtain ⟨_, _, req⟩ := insert (reader 20) u run.1
  rw [Eval.Payload.Sequence.InsertHeap, ite_eq_right (by decide), top] at req
  rw [size]
  exact ⟨req.1, fun many => ⟨resolved,
    duringSpan (retainedSpan (res.span (by decide))) (away (by decide)),
    duringSpan (retainedSpan (res.span (by decide))) (away (by decide)), req.2 many⟩⟩

/-- The clear-flag reader supplies both spare-slot services. -/
theorem LiteralRead.calls (run : LiteralRead ptr address array hash signature key w u)
    (cont : Continued ptr address array hash signature key t w)
    (stack : Stacked ptr address array fresh signature key out t)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (supply : Supply ptr address array signature key w)
    (size : hash.length = 20) :
    let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
    let owned := retain live items (reader 20) 20
    SpareNew permissions owned respond coreRV64EvalScriptBase (child sp) array 4 hash.length u ∧
    Eval.Payload.Spare.Library permissions (during owned (child sp))
      respond 0 0x5300 array 4 hash.length u.mem :=
  run.callsFrom cont stack origin.history supply .original size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
