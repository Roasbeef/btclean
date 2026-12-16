import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyPreserved

/-!
  # Reading the checked local copies at the x86-64 hash decision

  At this point R15 holds the transaction and RBX holds the script.
  The saved registers now name the checker, public key and shortened
  signature. The full hash type is read from the four-byte local slot,
  even on branches where only the low five bits determined control.

  Checked claims:
  * Both copies still contain the bytes from the unlocking script.
  * The functional check at the reached branch equals the independent
    clear-flags Script verdict under the block and coin hypotheses.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open Eval.LegacyHash (AtChoice destination)
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8} {d : State}

open Core.Legacy.Readback (checkLocal checkSignature)

/-- Read the expected check from the actual saved checker, key and
signature pointers, current script register and local method slot. -/
def decisionTest (d : State) : Bool :=
  let stack := d.regs 4
  checkLocal d.mem (readLE d.mem (stack + 744) 8) (d.regs 3)
    (readLE d.mem (stack + 784) 8) (readLE d.mem (stack + 768) 8)
    (UInt32.ofBitVec ((readLE d.mem (stack + 44) 4).truncate 32))

/-- The shortened vector has its original header and every payload
byte below the final method. -/
theorem LegacyDecision.shorter
    (h : LegacyDecision tx i coin hash signature key ptr address array method v u t d)
    (bound : signature.length ≤ 520) :
    Core.Output.Holds d.mem (checkerSP + 16) (payload 4)
      (payload 4 + word signature.length) signature.dropLast := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call⟩ := h.entry.reached.path
  have vec : DisjointRead hashSP 792 (checkerSP + 16) 24 :=
    separate (by decide) (by decide) (by decide)
  have data : DisjointRead hashSP 792 (payload 4) 520 :=
    separate (by decide) (by decide) (by decide)
  refine ⟨call.shorter.1.after (fun j hj => h.choice.frame _ _ (vec.field j 8 hj)), ?_⟩
  intro j hj
  have fit : j < 520 := by rw [List.length_dropLast] at hj; omega
  exact (h.choice.frame.byte data fit).trans (call.shorter.2 j hj)

/-- The saved local key, shortened signature and full method at the
branch give the same check as the two original stack vectors. -/
theorem LegacyDecision.sameTest
    (h : LegacyDecision tx i coin hash signature key ptr address array method v u t d)
    (size : hash.length = 20) (good : Spend.HasKeyShape key) (bound : signature.length ≤ 520) :
    decisionTest d = checkSignature d.mem checker (d.regs 3) array := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call⟩ := h.entry.reached.path
  obtain ⟨bx, _, _, vec, _, pub⟩ := h.choice.saves
  rw [decisionTest, h.choice.top, bx, vec, pub, h.choice.slots.2.1,
    call.call.saved.2.2.1, call.call.saved.2.2.2.2.1, h.entry.args.2, methodRegister]
  apply Core.Legacy.Readback.checkLocal_eq good h.entry.reached.last bound
    (h.memory size bound).stack.storage.1 (h.shorter bound)
  have gap : DisjointRead hashSP 792 (t.regs 15) 65 := by
    rw [call.args.2.1]
    exact separate (by decide) (by decide) (by decide)
  have fit : key.length ≤ 65 := by
    by_contra bad
    exact Spend.badShape_of_length (by omega) (by omega) good
  intro j hj
  exact (h.choice.frame.byte gap (hj.trans_le fit)).trans (h.entry.reached.localKey j hj)

/-- The functional check read back at either branch agrees with
the selected clear-flags Script input in the given block. -/
theorem LegacyDecision.agrees {b : BtcLean.Block} {coins : List Coin}
    {signature key : Script.Token}
    (h : LegacyDecision tx i coin hash signature.data key.data ptr address array method v u t d)
    (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (orderedCoins : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (good : Spend.HasKeyShape key.data) :
    decisionTest d = Script.scriptCheck .none coins i tx := by
  let _ := Core.Legacy.caller tx i coin
  have bound := (seq.bounds signature (by simp)).2
  have data := h.memory size bound
  obtain ⟨storage, script⟩ := data.legacyScript size
  rw [h.sameTest size good bound, h.arguments.1]
  exact Core.Legacy.Readback.agrees_of_weight weight member orderedCoins selected spent seq pk
    size same (data.source.keepsLegacy size) data.stack.storage.1 storage script

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
