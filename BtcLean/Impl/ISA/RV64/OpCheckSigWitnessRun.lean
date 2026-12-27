import BtcLean.Impl.ISA.RV64.OpCheckSigRun
import BtcLean.Impl.ISA.RV64.OpCheckSigWitness
import BtcLean.Impl.ISA.RV64.WitnessTools

/-!
  # The answer of the RV64 CHECKSIG opcode in a version-zero witness program

  This is the counterpart of the legacy answer for the scripts of P2WPKH and
  P2WSH outputs. The signature hash is the one of BIP143. It covers the amount
  of the spent output, and no signature is deleted from the script code.

  The instructions of the Go runtime, of the secp256k1 package, of errors.As
  and of SHA-256 stay outside the proof. Contracts take their place.

  Checked claims:
  * The opcode answers what the Script rule for one witness signature check
    says: true, false or the DER error.
  * Only the stack area and free heap memory change.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.SigParse (parseCost)
open BtcLean.Impl.ISA.RV64.WitnessVerify (segwitCost)
open BtcLean.Impl.ISA.Spend (checkSigAnswer)
open BtcLean.Impl.ISA.Spend.TxRead (count)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {a : StackArea}
  {c : Call} {flags : Script.Flags} {script sig key : List UInt8} {e fee : Nat} {s : State}
  {ctx : SpendContext}

/-- What one call takes from the heap at most. -/
def witnessCost (H : GoHeap) (V E : Service) (fee : Nat) : Nat :=
  parseCost H V + (segwitCost H V fee + (H.charge 24 + E.fee))

/-- Every run from the end of the pops reaches the answer of the Script rule
for one witness signature check. The script code is the script after the last
executed OP_CODESEPARATOR. It must not have the form of a P2WPKH program, which
btcd replaces with the P2PKH script. The memory holds the spending transaction
and the amount. Every run keeps a property `K`, and with `K` a memory with room
for the check has a valid assertion cache. -/
theorem checkSig_segwit {K : State → Prop} (witness : c.witness = true)
    (entry : Entry a.sp c sig.length s)
    (env : Env p H S V E a c flags script sig key s.mem)
    (slots : Slots a.sp c key.length sig.length s.mem)
    (frame : Frame p H S V E a c script sig key)
    (serves : WitnessServices p lib H V (a.Input p H s.mem) e fee s.mem)
    (deep : e + 776 ≤ a.depth)
    (steady : ∀ {post : State → Prop}, Served p lib post s →
      Served p lib (fun t => post t ∧ K t) s)
    (cached : ∀ t, K t → segwitCost H V fee ≤ H.room t.mem → writerAssert.Cached p H t.mem)
    (hashes : CachedHashes (a.Input p H s.mem) s.mem (readLE s.mem (c.vm + 96) 8) ctx.tx.body)
    (other : ¬WitnessScriptCode.KeyHash (script.drop c.cur.sep))
    (tx : Spend.TxRead.body s.mem (c.vm + 8) = ctx.tx.body) (index : c.index = ctx.index)
    (amount : UInt64.ofBitVec (readLE s.mem (c.vm + 416) 8) = ctx.amount)
    (valid : c.index < count s.mem (c.vm + 8 + 8))
    (room : witnessCost H V E fee ≤ H.room s.mem) (parses : Ecdsa.Parses p lib H V)
    (boxes : Boxes p lib H) (target : MakesTarget p lib H) (classifies : Classifies p lib H E) :
    Served p lib (Answered p H S V E a c flags script sig key
      (checkSigAnswer flags ctx .witnessV0 (script.drop c.cur.sep) sig key)
      (witnessCost H V E fee) s.mem) s := by
  refine checkSig_by entry env slots frame steady
    (fun t method last paused keeps pc stack thread nil object left parsed => ?_) room boxes parses
    target classifies
  have route := env.route.1
  rw [witness] at object route
  exact paused.verifyWitness env frame serves deep hashes (cached t keeps left) pc stack thread nil
    object route.2.2 last frame.limit.1 tx index amount valid other left parsed

/-- The same for a script code without the 22 bytes of a P2WPKH program, when no
reply of a library damages the assertion cache. -/
theorem checkSig_witness (witness : c.witness = true) (entry : Entry a.sp c sig.length s)
    (env : Env p H S V E a c flags script sig key s.mem)
    (slots : Slots a.sp c key.length sig.length s.mem)
    (frame : Frame p H S V E a c script sig key)
    (tools : WitnessTools p lib H V (a.Input p H s.mem) e fee s.mem) (deep : e + 776 ≤ a.depth)
    (cached : writerAssert.Cached p H s.mem)
    (hashes : CachedHashes (a.Input p H s.mem) s.mem (readLE s.mem (c.vm + 96) 8) ctx.tx.body)
    (other : (script.drop c.cur.sep).length ≠ 22)
    (tx : Spend.TxRead.body s.mem (c.vm + 8) = ctx.tx.body) (index : c.index = ctx.index)
    (amount : UInt64.ofBitVec (readLE s.mem (c.vm + 416) 8) = ctx.amount)
    (valid : c.index < count s.mem (c.vm + 8 + 8))
    (room : witnessCost H V E fee ≤ H.room s.mem) (parses : Ecdsa.Parses p lib H V)
    (boxes : Boxes p lib H) (target : MakesTarget p lib H) (classifies : Classifies p lib H E) :
    Served p lib (Answered p H S V E a c flags script sig key
      (checkSigAnswer flags ctx .witnessV0 (script.drop c.cur.sep) sig key)
      (witnessCost H V E fee) s.mem) s :=
  checkSig_segwit witness entry env slots frame tools.toWitnessServices deep
    (fun run => tools.steady.served run cached) (fun _ held _ => held) hashes
    (fun form => other form.1) tx index amount valid room parses boxes target classifies

end BtcLean.Impl.ISA.RV64.OpCheckSig
