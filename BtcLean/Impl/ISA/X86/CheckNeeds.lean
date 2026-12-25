import BtcLean.Impl.ISA.LoopGiven
import BtcLean.Impl.ISA.X86.CheckGiven
import BtcLean.Script.Interpreter

/-!
  # What btcd's x86-64 signature opcodes need from the loop

  The record joins the premises of OP_CHECKSIG and OP_CHECKMULTISIG for a loop
  over a legacy script. The premises about the memory follow from the condition
  `extra` of the loop.

  The hash of a transaction uses a type assertion of the Go runtime. Its cache
  belongs to the records of the runtime, so no input of the loop covers it. The
  heap budget carries this fact instead. A heap view may count a budget of zero
  for a memory without a valid cache.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

/-- The loop runs a legacy script and checks the input `index` of the spending
transaction. The library calls get `d` bytes of stack and take at most the four
fees from the heap. -/
structure CheckNeeds (j : Job) (lib : Library) (d fee shaFee checkFee askFee : Nat)
    (ctx : SpendContext) (index : Nat) : Prop where
  /-- The script is a legacy script. -/
  base : j.ctx.sigVersion = .base
  /-- The Script rule checks signatures for the spending transaction. -/
  checker : j.ctx.checker = ctx.signatureChecker none none
  /-- The code, the transaction and the library calls. -/
  known : ∀ I m, j.extra I m →
    CheckGiven j.p lib j.H d fee shaFee checkFee askFee ctx j.pl.vm index I m
  /-- The list of scripts is a valid Go slice, and it is aligned. -/
  list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0
  /-- The stack covers the frames of the opcodes and all callees. -/
  deep : 2200 + d ≤ j.need
  /-- With enough heap for one opcode the cache of the type assertion is
  valid. -/
  cached : ∀ m, j.fee ≤ j.H.room m → writerAssert.Cached j.p j.H m

end BtcLean.Impl.ISA.X86
