import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDecision
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyPreserved

/-!
  # Memory at the flagged signing decision

  All prologue writes stay below the checker. We recover the original
  transaction through the installed witness header and retain the local
  signature copy for both branches.

  Checked claims:
  * The selected transaction, checker and amount survive the prologue.
  * The local vector still holds every signature byte before the method.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.Legacy (checker transaction BodyAt image)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word}
  {flags : Script.Flags} {origin target u t d : State}
  {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8}

/-- Whichever branch the machine took, its frame leaves both original
operands, the active script, caller and interpreter data available. -/
theorem MethodDecision.memory
    (h : MethodDecision flags tx i coin hash signature key ptr address method origin target u t d)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    CheckerData hash signature key (Core.SequencePool.headers 4) ptr address d.mem := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, call⟩ := h.entry.reached.path
  exact call.memory.belowHelper
    (fun _ _ gap => h.choice.frame _ _ (gap.storeField 2840 792 (by decide))) size bound

/-- The selected input, spent amount, amount address and body bytes
still match the caller at the chosen hash destination. -/
theorem MethodDecision.fields
    (h : MethodDecision flags tx i coin hash signature key ptr address method origin target u t d)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    Core.CheckerFields d.mem checker transaction i coin.output.value.toBitVec ∧
    BodyAt d.mem tx.body ∧ readLE d.mem (d.regs 9) 8 = coin.output.value.toBitVec := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have initial := witnessKeepsLegacy (image tx.body i coin) (tx.inputWitness i).isEmpty
  obtain ⟨args, body⟩ := Core.Legacy.fields limits selected fun a ha =>
    ((h.memory size bound).source.keepsLegacy size a ha).trans (initial a ha)
  refine ⟨args, body, ?_⟩
  rw [h.arguments.2.2.2.2.1]
  exact args.amountValue

/-- The shortened vector has its original header and every payload
byte below the final method. -/
theorem MethodDecision.shorter
    (h : MethodDecision flags tx i coin hash signature key ptr address method origin target u t d)
    (bound : signature.length ≤ 520) :
    Core.Output.Holds d.mem (checkerSP + 16) (Core.SequencePool.payload 4)
      (Core.SequencePool.payload 4 + word signature.length) signature.dropLast := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, call⟩ := h.entry.reached.path
  have vec : DisjointRead hashSP 792 (checkerSP + 16) 24 :=
    separate (by decide) (by decide) (by decide)
  have data : DisjointRead hashSP 792 (Core.SequencePool.payload 4) 520 :=
    separate (by decide) (by decide) (by decide)
  refine ⟨call.shorter.1.after (fun j hj => h.choice.frame _ _ (vec.field j 8 hj)), ?_⟩
  intro j hj
  have fit : j < 520 := by rw [List.length_dropLast] at hj; omega
  exact (h.choice.frame.byte data fit).trans (call.shorter.2 j hj)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
