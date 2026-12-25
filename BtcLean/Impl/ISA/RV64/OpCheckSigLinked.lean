import BtcLean.Impl.ISA.RV64.OpCheckSigCalls

/-!
  # The RV64 signature hash and CHECKSIG from linked machine code

  The theorems on calcSignatureHash and opcodeCheckSig leave the transaction
  copy and the double hash to contracts. Both contracts are proved from the
  linked code. This module removes them.

  Checked claims:
  * calcSignatureHash returns the legacy signature hash for every script code,
    transaction, input and hash type. The preimage is serialized and hashed by
    the linked code.
  * opcodeCheckSig answers what the Script rule for one ECDSA signature check
    says, for every signature, key and legacy script.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Spend (checkSigAnswer)
open BtcLean.Impl.ISA.Spend.TxRead (count)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {a : StackArea}
  {c : Call} {flags : Script.Flags} {code script sig key : List UInt8} {method : UInt8}
  {e fee : Nat} {s : State} {ctx : SpendContext} {o : Legacy.Call}

/-- calcSignatureHash returns the legacy signature hash. -/
theorem signatureHash_linked (entry : Legacy.Entry o code method s)
    (env : Legacy.Env p H S o code s.mem) (frame : Legacy.Frame p H S o code.length)
    (parses : Spend.Parses code) (valid : o.index < count s.mem (o.tx + 8))
    (room : Legacy.callCost H S code.length s.mem o.tx ≤ H.room s.mem)
    (covers : Digest.Covers p H S e fee) (calls : Calls p lib H S V E e fee) :
    Served p lib (Legacy.Answer p H o
      (legacyBody code (Spend.TxRead.body s.mem o.tx) o.index method.toUInt32)
      (Legacy.callCost H S code.length s.mem o.tx) s.mem) s :=
  Legacy.calcSignatureHash_run entry env frame parses valid room calls.moves calls.slices calls.hash
    (Clone.copies calls.tables) (calls.hashes covers)

/-- opcodeCheckSig reaches the answer of the Script rule for one ECDSA
signature check. -/
theorem checkSig_linked (plain : c.witness = false) (entry : Entry a.sp c sig.length s)
    (env : Env p H S V E a c flags script sig key s.mem)
    (slots : Slots a.sp c key.length sig.length s.mem)
    (frame : Frame p H S V E a c script sig key) (code : Spend.Parses (script.drop c.cur.sep))
    (tx : Spend.TxRead.body s.mem (c.vm + 8) = ctx.tx.body) (index : c.index = ctx.index)
    (valid : c.index < count s.mem (c.vm + 8 + 8))
    (room : checkCost H S V E a c (script.drop c.cur.sep) sig s.mem ≤ H.room s.mem)
    (covers : Digest.Covers p H S e fee) (calls : Calls p lib H S V E e fee) :
    Served p lib (Answered p H S V E a c flags script sig key
      (checkSigAnswer flags ctx .base (script.drop c.cur.sep) sig key)
      (checkCost H S V E a c (script.drop c.cur.sep) sig s.mem) s.mem) s :=
  checkSig_run plain entry env slots frame code tx index valid room calls.moves calls.slices
    calls.hash (Clone.copies calls.tables) (calls.hashes covers) calls.verifies calls.parses
    calls.boxes calls.target calls.classifies

end BtcLean.Impl.ISA.RV64.OpCheckSig
