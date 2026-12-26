import BtcLean.Impl.ISA.RV64.LoopGiven
import BtcLean.Impl.ISA.RV64.OpcodeNeeds
import BtcLean.Impl.ISA.RV64.SignatureNeeds

/-!
  # The premises of btcd's Execute on RV64

  All proofs of the opcodes and of the loop name their own premises. For a
  whole input these are enough: the linked image and the transaction are inputs,
  the library meets its contracts, and there is enough heap and stack.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Tokenizer (Permitted rvData)
open BtcLean.Script (SpendContext)

/-- The stack that is left to an opcode function below executeOpcode and the
dispatcher. Their frames have 72 and 104 bytes. -/
def _root_.BtcLean.Impl.ISA.Loop.Job.core (j : Job) : Job := { j with need := j.need - 176 }

/-- The premises for all scripts of an input under the legacy rules. The services
are the signature hash, the secp256k1 package and errors.As. A hash function may
use `depth` bytes of stack and take `cost` from the heap, and a call of the
signature hash may use `e` bytes and take `sum`. The amount `inner` pays for each
opcode without its VERIFY form. -/
structure LoopNeeds (j : Job) (lib : Library) (S V E : Service) (spend : SpendContext)
    (index : Nat) (scripts : Scripts) (mark : Word) (depth cost inner e sum : Nat) : Prop where
  /-- The inputs have the right values. -/
  given : ∀ I m, j.extra I m → LoopGiven j.p S V E spend index j.pl scripts mark I m
  /-- The library meets the contracts of the loop. -/
  calls : LoopLibrary j.p lib j.H depth cost
  /-- The signature opcodes have what they need. -/
  signatures : SignatureNeeds (j.core.plain inner) lib S V E spend index e sum
  /-- The engine can be read and written. -/
  engine : Span j.p.readable j.pl.vm 440 ∧ Span j.p.writable j.pl.vm 440
  /-- The constant data can be read. -/
  data : Permitted j.p.readable rvData
  /-- The scripts run under the legacy rules. -/
  rules : j.ctx.sigVersion = .base ∧ j.pl.tap = 0
  /-- The heap budget for one opcode. -/
  fees : LoopFees j.H 10000 cost inner j.fee
  /-- The stack for Step and its callees. -/
  deep : 1240 ≤ j.need ∧ 480 + depth ≤ j.need
  /-- The list of scripts. -/
  list : j.pl.count < 2 ^ 61 ∧ j.pl.table.toNat % 8 = 0
  /-- Step adds the sizes of the two stacks as signed numbers of 32 bits. -/
  sums : j.pl.rows + 1000 < 2 ^ 31
  /-- btcd has parsed each script, and none is too long. -/
  sizes : ∀ i < j.pl.count, (scripts i).1.length ≤ 10000 ∧ Spend.Parses (scripts i).1

end BtcLean.Impl.ISA.RV64.Loop
