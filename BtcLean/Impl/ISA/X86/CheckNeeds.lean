import BtcLean.Impl.ISA.LoopGiven
import BtcLean.Impl.ISA.X86.CheckGiven
import BtcLean.Impl.ISA.X86.SegwitGiven
import BtcLean.Script.Interpreter

/-!
  # What btcd's x86-64 signature opcodes need from the loop

  The record joins the premises of OP_CHECKSIG and OP_CHECKMULTISIG for a loop
  over a legacy script or over the script of a version-zero witness program. The
  premises about the memory follow from the condition `extra` of the loop.

  The hash of a transaction uses a type assertion of the Go runtime. Its cache
  belongs to the records of the runtime, so no input of the loop covers it. The
  heap budget carries this fact instead. A heap view may count a budget of zero
  for a memory without a valid cache.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

/-- The loop runs a script with ECDSA signatures and checks the input `index` of
the spending transaction. The library calls get `d` bytes of stack and take at
most the five fees from the heap. The signature cache of the engine is one that
`C I m` allows, for the inputs `I` and the memory `m` of each opcode. -/
structure CheckNeeds (j : Job) (lib : Library) (d fee shaFee checkFee askFee wireFee : Nat)
    (ctx : SpendContext) (index : Nat)
    (C : (Word → Prop) → Memory → Word → Prop := fun _ _ sc => sc = 0) : Prop where
  /-- The script is no tapscript. -/
  ecdsa : j.ctx.sigVersion ≠ .tapscript
  /-- The Script rule checks signatures for the spending transaction. -/
  checker : j.ctx.checker = ctx.signatureChecker none none
  /-- The code, the transaction and the library calls. -/
  known : ∀ I m, j.extra I m →
    CheckGiven j.p lib j.H d fee shaFee checkFee askFee ctx j.pl.vm index I m (C I m)
  /-- The values for the BIP143 signature hash in a witness program. -/
  segwit : j.ctx.sigVersion = .witnessV0 → ∀ I m, j.extra I m →
    SegwitGiven j.p lib j.H d wireFee I ctx j.pl.vm m
  /-- The list of scripts is a valid Go slice, and it is aligned. -/
  list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0
  /-- The stack covers the frames of the opcodes and all callees. -/
  deep : 2200 + d ≤ j.need
  /-- With enough heap for one opcode the cache of the type assertion is
  valid. -/
  cached : ∀ m, j.fee ≤ j.H.room m → writerAssert.Cached j.p j.H m

end BtcLean.Impl.ISA.X86
