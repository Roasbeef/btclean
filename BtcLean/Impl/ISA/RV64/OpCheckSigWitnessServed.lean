import BtcLean.Impl.ISA.RV64.OpCheckSigServed
import BtcLean.Impl.ISA.RV64.OpCheckSigWitnessRun

/-!
  # The RV64 CHECKSIG opcode in a witness script from entry to return

  In the script of a version-zero witness program the opcode checks the BIP143
  signature hash. The pops and the push of the answer are those of a legacy
  script.

  Checked claims:
  * The opcode reaches its return for every key, signature and stack depth.
  * A pushed item is the verdict of the Script rule for one witness signature
    check.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.Spend (checkSigAnswer)
open BtcLean.Impl.ISA.Spend.TxRead (count)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {a : StackArea}
  {c : Call} {flags : Script.Flags} {script sig key : List UInt8} {s : State}
  {ctx : SpendContext} {main : Word} {d e fee : Nat}

/-- Every run of opcodeCheckSig in the script of a version-zero witness program
returns with the answer of the Script rule for one ECDSA signature check. -/
theorem Operands.served_witness (witness : c.witness = true)
    (ops : Operands p (a.sp - word 136) main c key.length sig.length d s)
    (env : Env p H S V E a c flags script sig key (storeLE 8 s.mem (c.vm + 296) (word d)))
    (frame : Frame p H S V E a c script sig key)
    (room : Room p main c d (storeLE 8 s.mem (c.vm + 296) (word d)))
    (keep : Span (a.Input p H (storeLE 8 s.mem (c.vm + 296) (word d)))
      (StackPush.slot main d) 24)
    (type : Span (a.Input p H (storeLE 8 s.mem (c.vm + 296) (word d))) btcdRV64TrueTypeBase
        btcdRV64TrueType.size ∧
      Mapped btcdRV64TrueTypeBase btcdRV64TrueType (storeLE 8 s.mem (c.vm + 296) (word d)))
    (serves : WitnessServices p lib H V (a.Input p H (storeLE 8 s.mem (c.vm + 296) (word d))) e fee
      (storeLE 8 s.mem (c.vm + 296) (word d)))
    (cached : ∀ m, WitnessVerify.segwitCost H V fee ≤ H.room m → writerAssert.Cached p H m)
    (hashes : CachedHashes (a.Input p H (storeLE 8 s.mem (c.vm + 296) (word d)))
      (storeLE 8 s.mem (c.vm + 296) (word d))
      (readLE (storeLE 8 s.mem (c.vm + 296) (word d)) (c.vm + 96) 8) ctx.tx.body)
    (other : ¬WitnessScriptCode.KeyHash (script.drop c.cur.sep))
    (tx : Spend.TxRead.body (storeLE 8 s.mem (c.vm + 296) (word d)) (c.vm + 8) = ctx.tx.body)
    (index : c.index = ctx.index)
    (amount : UInt64.ofBitVec (readLE (storeLE 8 s.mem (c.vm + 296) (word d)) (c.vm + 416) 8) =
      ctx.amount)
    (valid : c.index < count (storeLE 8 s.mem (c.vm + 296) (word d)) (c.vm + 8 + 8))
    (deep : e + 776 ≤ a.depth)
    (left : witnessCost H V E fee + H.charge 1 ≤
      H.room (storeLE 8 s.mem (c.vm + 296) (word d)))
    (calls : Calls p lib H S V E e fee) :
    Served p lib (Returned p H a c main d flags sig
      (checkSigAnswer flags ctx .witnessV0 (script.drop c.cur.sep) sig key)
      (witnessCost H V E fee + H.charge 1) (storeLE 8 s.mem (c.vm + 296) (word d))) s := by
  refine ops.answered (K := fun _ => True) env frame room keep type (by omega) left calls.digest
    (fun run => run.mono fun _ done => ⟨done, trivial⟩) fun t _ entry now slots step => ?_
  obtain ⟨body, ins, -⟩ := env.tx_after (size := 0) step
  have grown := step.grown.room
  have sub : ∀ x, a.Input p H (storeLE 8 s.mem (c.vm + 296) (word d)) x → a.Input p H t.mem x :=
    fun _ h => h.after step
  exact checkSig_segwit witness entry now slots frame (serves.now sub fun _ => step.byte) deep
    (fun run => run.mono fun _ done => ⟨done, trivial⟩) (fun u _ => cached u.mem) (by
      rw [show readLE t.mem (c.vm + 96) 8 = _ from step.read (env.engine.field 96 8 (by decide))]
      exact hashes.now sub fun _ => step.byte) other (body.trans tx) index (by
      rw [show readLE t.mem (c.vm + 416) 8 = _ from step.read (env.engine.field 416 8 (by decide))]
      exact amount) (by rw [ins]; exact valid) (by omega) calls.parses calls.boxes calls.target
    calls.classifies

end BtcLean.Impl.ISA.RV64.OpCheckSig
