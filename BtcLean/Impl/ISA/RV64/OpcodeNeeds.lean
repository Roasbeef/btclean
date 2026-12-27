import BtcLean.Impl.ISA.LoopWrap
import BtcLean.Impl.ISA.RV64.LoopFees
import BtcLean.Impl.ISA.RV64.LoopLinked
import BtcLean.Impl.ISA.Timelock

/-!
  # What the opcodes of btcd need besides the state of the loop on RV64

  These are the premises of all opcode proofs for one script, apart from the
  signature opcodes. They concern the linked image, the library, the heap budget
  and the transaction.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.ISA.Handler (TimeGiven)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Tokenizer (Permitted rvData)
open BtcLean.Script (SpendContext)

/-- The premises for one script. A hash function may use `depth` bytes of stack
and take `cost` from the heap. The amount `inner` pays for each opcode without
its VERIFY form. -/
structure OpcodeNeeds (j : Job) (lib : Library) (spend : SpendContext) (depth cost inner : Nat) :
    Prop where
  /-- The linked image is among the inputs. -/
  image : ∀ I m, j.extra I m → LoopImage j.p I m
  /-- The library meets the contracts. -/
  calls : LoopLibrary j.p lib j.H depth cost
  /-- The engine holds the transaction and the index of the input. -/
  times : ∀ I m, j.extra I m → TimeGiven j.p I spend j.ctx.checker j.pl.vm m
  /-- The engine can be written. -/
  write : Span j.p.writable j.pl.vm 440
  /-- The constant data can be read. -/
  data : Permitted j.p.readable rvData
  /-- The heap budget. -/
  fees : LoopFees j.H j.ctx.script.length j.growth cost inner j.fee
  /-- The stack for all opcodes and their callees. -/
  deep : 1064 ≤ j.need ∧ 304 + depth ≤ j.need

/-- The part of the budget of an opcode that is left to its plain form. The
frame of the VERIFY form has 48 bytes. -/
def _root_.BtcLean.Impl.ISA.Loop.Job.plain (j : Job) (inner : Nat) : Job :=
  { j with fee := inner, need := j.need - 48 }

/-- The VERIFY form has the budget of the opcode. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Job.plain_under {j : Job} {inner : Nat}
    (deep : 48 ≤ j.need) : ((j.plain inner).pay j.fee).under 48 = j := by
  obtain ⟨p, H, ctx, pl, extra, steady, fee, need, grow, sign⟩ := j
  change (⟨p, H, ctx, pl, extra, steady, fee, need - 48 + 48, grow, sign⟩ : Job) = _
  rw [Nat.sub_add_cancel deep]

end BtcLean.Impl.ISA.RV64.Loop
