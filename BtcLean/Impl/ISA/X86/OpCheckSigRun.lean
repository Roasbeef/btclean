import BtcLean.Impl.ISA.X86.OpCheckSigChecked
import BtcLean.Impl.ISA.X86.OpCheckSigGiven

/-!
  # The answer of btcd's CHECKSIG opcode for any script code on x86-64

  This joins opcodeCheckSig with all its callees, from the end of the two pops
  to the point where the opcode knows its answer. The signature, the key, the
  script and the position after the last executed OP_CODESEPARATOR are
  arbitrary, and so are the transaction, the input and all addresses. The
  script is a legacy script, so this covers P2PK, P2PKH, bare scripts and P2SH.

  The instructions of the Go runtime, of the secp256k1 package, of errors.As
  and of the double hash stay outside the proof. Contracts take their place.

  Checked claims:
  * The opcode answers what the Script rule for one ECDSA signature check
    says: true, false or the DER error.
  * Only the stack area and free heap memory change.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Spend (checkSigAnswer)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args parseCost)
open BtcLean.Impl.ISA.X86.SigVerify (sigVerify_run)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link : Word}
  {depth fee hashFee checkFee askFee index : Nat} {I : Word → Prop} {start : Memory}
  {q : Args} {cur : Cursor} {flags : Script.Flags} {script sig key : List UInt8} {s : State}
  {ctx : SpendContext} {C : Word → Prop}

/-- What one call takes from the heap at most. -/
def checkCost (H : GoHeap) (fee hashFee checkFee askFee : Nat) (q : Args) (cur : Cursor)
    (script sig : List UInt8) (m : Memory) : Nat :=
  parseCost H fee + (BaseVerify.charge H hashFee checkFee (SigParse.Verifier.made q cur)
    (script.drop cur.sep) sig m + (H.charge 24 + askFee))

/-- Every run from the end of the pops reaches the answer of the Script rule
for one ECDSA signature check. The script code is the script after the last
executed OP_CODESEPARATOR, and it must parse, as btcd's engine checks before it
runs a script. The memory holds the spending transaction. The signature cache
of the engine is one that `C` allows, for the same `C` as in the needs. -/
theorem checkSig_run (entry : Entry sp g q sig s)
    (h : Kept p H layout sp g depth I start s.mem (popped q link key) 0 s.mem)
    (needs : Needs p lib H depth fee hashFee checkFee askFee I start C)
    (canonical : link.toNat < 2 ^ 47)
    (given : Given p H ⟨sp, depth, layout.top⟩ s.mem q cur flags script sig key index C)
    (tx : Spend.TxRead.body s.mem (q.vm + 8) = ctx.tx.body) (at_ : index = ctx.index)
    (room : checkCost H fee hashFee checkFee askFee q cur script sig s.mem ≤ H.room s.mem) :
    Served p lib (Answered p H sp g depth I start s.mem q link flags sig
      (checkSigAnswer flags ctx .base (script.drop cur.sep) sig key)
      (checkCost H fee hashFee checkFee askFee q cur script sig s.mem)) s := by
  obtain ⟨d, deep, verifier⟩ := needs.verify
  obtain ⟨_, _, build⟩ := needs.build
  refine checkSig_by (w := false) (version := .base) entry h needs build.constructor canonical
    given.toFacts ⟨given.legacy.1, fun some => absurd given.legacy.2 some, nofun⟩ nofun ?_ room
  intro t mid taken filled keyed before k mem_ run tag fields room
  refine checked_by before k mem_ needs run given.toFacts filled keyed tag fields deep
    fun u enter _ k1 less u0 source tag lent => ?_
  have same : ∀ x, Reads p H ⟨sp, depth, layout.top⟩ s.mem x → u.mem x = s.mem x :=
    fun _ => k1.byte
  have cost : BaseVerify.charge H hashFee checkFee (SigParse.Verifier.made q cur)
      (script.drop cur.sep) sig u.mem = BaseVerify.charge H hashFee checkFee
      (SigParse.Verifier.made q cur) (script.drop cur.sep) sig s.mem := by
    rw [BaseVerify.charge, BaseVerify.charge, Legacy.charge, Legacy.charge]
    exact congrArg (fun n => Removal.charge H _ sig + (H.charge _ + (n + (H.charge 32 + hashFee))) +
      checkFee) (Legacy.charge_kept (H := H) same given.tx).2.2
  refine (sigVerify_run enter needs.dispatch verifier le_rfl u0 source tag lent
    (by rw [cost]; omega)).mono fun v ⟨back, bit, effect⟩ => ⟨back, ?_, cost ▸ effect⟩
  exact bit.trans (BaseVerify.verdict_checkEcdsa
    (List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos filled))
    ((given.tx.body same).trans tx) at_)

end BtcLean.Impl.ISA.X86.OpCheckSig
