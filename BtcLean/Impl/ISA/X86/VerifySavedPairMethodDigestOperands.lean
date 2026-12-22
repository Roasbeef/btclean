import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDigest

/-!
  # The original operands at the flagged digest return

  Use the two disjoint write intervals to preserve the header
  between the serializer and digest. The caller additionally keeps
  the copied key and every byte of the shortened signature.

  Checked claims:
  * The restored R13 and R15 point to the original shortened signature and key.
  * The reached branch and checked epilogue carry the caller through both paths.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash (Restored)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word}
  {flags : Script.Flags} {origin target u t d r y : State}
  {tx : Tx} {i : Nat} {coin : Coin} {method : UInt8}

/-- The restored R13 still names the original shortened signature
and R15 points at all bytes of the second push. -/
theorem MethodDecision.operands
    (decision : MethodDecision flags tx i coin hash signature key ptr address method
      origin target u t d)
    (h : DigestChanges d.mem y.mem) (ret : Restored permissions t r y)
    (bound : signature.length ≤ 520) (shape : Spend.HasKeyShape key) :
    Core.Output.Holds y.mem (y.regs 13) (Core.SequencePool.payload 4)
      (Core.SequencePool.payload 4 + word signature.length) signature.dropLast ∧
      ∀ j, ∀ hj : j < key.length, y.mem (y.regs 15 + word j) = key[j].toBitVec := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, call⟩ := decision.entry.reached.path
  rw [ret.kept.2.2.2.1, call.call.saved.2.2.2.2.1, ret.kept.2.2.2.2.2]
  have header : DisjointRead (scratchAt (countLink true)) 4944 (checkerSP + 16) 24 :=
    separate (by decide) (by decide) (by decide)
  have below : DisjointRead digestBuffer 32 (checkerSP + 16) 24 :=
    separate (by decide) (by decide) (by decide)
  have shorter := decision.shorter bound
  refine ⟨⟨shorter.1.after (fun j hj => h _ _ (header.field j 8 hj) (below.field j 8 hj)),
    ?_⟩, ?_⟩
  · intro j hj
    have fit : j < 520 := by rw [List.length_dropLast] at hj; omega
    exact (h.byte (a := Core.SequencePool.payload 4) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) fit).trans (shorter.2 j hj)
  have saved : DisjointRead hashSP 792 (t.regs 15) 65 := by
    rw [call.args.2.1]
    exact separate (by decide) (by decide) (by decide)
  have fit := methodKeyFits shape
  intro j hj
  refine (h.byte (a := t.regs 15) ?_ ?_ (hj.trans_le fit)).trans
    ((decision.choice.frame.byte saved (hj.trans_le fit)).trans
      (decision.entry.reached.localKey j hj))
  all_goals rw [call.args.2.1]; exact separate (by decide) (by decide) (by decide)

/-- The checked epilogue and exact write bounds retain the original
P2SH backup, checker and local operands for the selected digest. -/
theorem MethodDecision.finish
    (h : MethodDecision flags tx i coin hash signature key ptr address method origin target u t d)
    (restored : Restored permissions t r y) (changes : DigestChanges d.mem y.mem)
    (size : hash.length = 20) (bound : signature.length ≤ 520) (good : Spend.HasKeyShape key)
    (digest : ShaReply.argument y.mem (y.regs 0) 32 =
      (Script.Sighash.legacy (Spend.keyHashCode hash signature) tx i method.toUInt32).bytes) :
    MethodDigest flags tx i coin hash signature key ptr address method origin target u t d r y := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨caller, saved⟩ := h.caller changes good
  obtain ⟨shorter, pub⟩ := h.operands changes restored bound good
  refine ⟨h, restored, changes, ?_, caller, saved, shorter, pub, digest⟩
  exact (h.memory size bound).belowWriter (fun _ _ gap =>
    changes _ _ (gap.storeField 0 4944 (by decide))
      (gap.storeField 5080 32 (by decide))) size bound

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
