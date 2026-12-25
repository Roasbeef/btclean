import BtcLean.Impl.ISA.MultisigFilled
import BtcLean.Impl.ISA.RV64.CheckNeeds
import BtcLean.Impl.ISA.RV64.MultisigRun
import BtcLean.Impl.ISA.RV64.OpCheckSigRun

/-!
  # What the signature opcodes need for every legacy script on RV64

  A P2SH input runs three scripts. The premises of OP_CHECKSIG and of
  OP_CHECKMULTISIG name the script only in the bounds on the heap. Here the
  bounds hold for every script of at most 10000 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.ISA.Loop (Job)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Script (SpendContext)

/-- The premises of the signature opcodes for all scripts of a legacy input. The
services are the signature hash, the secp256k1 package and errors.As. A call that
the double hash makes may use `e` bytes of stack and take `cost` from the heap. -/
structure SignatureNeeds (j : Job) (lib : Library) (S V E : Service) (spend : SpendContext)
    (index e cost : Nat) : Prop where
  /-- The Script rule checks signatures for the spending transaction. -/
  checker : j.ctx.checker = spend.signatureChecker none none
  /-- The code, the constants and the transaction. -/
  known : ∀ I m, j.extra I m → CheckGiven j.p S V E spend j.pl.vm index I m
  /-- The stack covers the frames of the opcodes and all callees. -/
  deep : 1480 + S.depth + V.depth ≤ j.need ∧ 1056 + E.depth ≤ j.need ∧ 1176 + e ≤ j.need
  /-- The hash call covers the frames of its first steps. -/
  hash : 296 ≤ S.depth
  /-- The library calls. -/
  calls : OpCheckSig.Calls j.p lib j.H S V E e cost
  /-- The double hash runs from machine code. -/
  covers : Digest.Covers j.p j.H S e cost
  /-- The heap for OP_CHECKSIG. -/
  single : ∀ I m a (c : OpCheckSig.Call) code sig, j.extra I m → c.vm = j.pl.vm →
    code.length ≤ 10000 → sig.length ≤ 520 →
      OpCheckSig.checkCost j.H S V E a c code sig m + j.H.charge 1 ≤ j.fee
  /-- The heap for the operands of OP_CHECKMULTISIG. -/
  operands : ∀ n k, k ≤ n → n ≤ 20 → Multisig.operandCost j.H n k ≤ j.fee
  /-- The heap for OP_CHECKMULTISIG. -/
  several : ∀ I m (c : Multisig.Call) code, j.extra I m → c.vm = j.pl.vm → code.length ≤ 10000 →
    c.keys.length ≤ 20 → c.sigs.length ≤ c.keys.length → (∀ x ∈ c.sigs, x.bytes.length ≤ 520) →
      Multisig.multisigCost j.H S V cost c code m ≤ j.fee

end BtcLean.Impl.ISA.RV64.Loop
