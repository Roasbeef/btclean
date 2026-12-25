import BtcLean.Impl.ISA.LoopJob
import BtcLean.Impl.ISA.RV64.CheckGiven
import BtcLean.Impl.ISA.RV64.OpCheckSigCalls
import BtcLean.Impl.ISA.RV64.SegwitGiven
import BtcLean.Impl.ISA.RV64.WitnessServices

/-!
  # The premises of btcd's RV64 signature opcodes in the script loop

  The two opcodes share almost all premises. Each opcode adds a bound on what
  it takes from the heap. The script is a legacy script or belongs to a
  version-zero witness program.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.ISA.Loop (Job)
open BtcLean.Impl.ISA.Multisig (Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

/-- What OP_CHECKSIG and OP_CHECKMULTISIG need besides the state of the loop. The
services are the signature hash, the secp256k1 package and errors.As. A call that
the double hash makes may use `e` bytes of stack and take `fee` from the heap. -/
structure CheckNeeds (j : Job) (lib : Library) (S V E : Service) (ctx : SpendContext)
    (index e fee : Nat) : Prop where
  /-- The script runs under the legacy rules or in a version-zero witness
  program. -/
  ecdsa : j.ctx.sigVersion ≠ .tapscript
  /-- The Script rule checks signatures for the spending transaction. -/
  checker : j.ctx.checker = ctx.signatureChecker none none
  /-- The code, the constants and the transaction. -/
  known : ∀ I m, j.extra I m → CheckGiven j.p S V E ctx j.pl.vm index I m
  /-- The list of scripts is a valid Go slice, and it is aligned. -/
  list : j.pl.count < 2 ^ 63 ∧ (j.pl.table + word (24 * j.pl.index)).toNat % 8 = 0
  /-- The stack covers the frames of the opcodes and all callees. -/
  deep : 1480 + S.depth + V.depth ≤ j.need ∧ 1056 + E.depth ≤ j.need ∧ 1176 + e ≤ j.need
  /-- The hash call covers the frames of its first steps. -/
  hash : 296 ≤ S.depth
  /-- The library calls. -/
  calls : OpCheckSig.Calls j.p lib j.H S V E e fee
  /-- The double hash runs from machine code. -/
  covers : Digest.Covers j.p j.H S e fee
  /-- The BIP143 hash of a witness program. -/
  segwit : j.ctx.sigVersion = .witnessV0 → ∀ I m, j.extra I m →
    SegwitGiven j.p lib j.H e fee I ctx j.pl.vm m
  /-- The verifier that OP_CHECKSIG uses in a witness program. Its code can be
  read. -/
  serves : j.ctx.sigVersion = .witnessV0 → ∀ I m, j.extra I m →
    OpCheckSig.WitnessServices j.p lib j.H V (Seen j.p I) e fee m

end BtcLean.Impl.ISA.RV64
