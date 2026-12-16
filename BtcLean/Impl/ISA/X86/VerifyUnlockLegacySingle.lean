import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyDecisionTest
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyReturned

/-!
  # The selected missing-output transaction returns to the x86-64 checker

  The output pointer names the checker's 32-byte local result. It
  follows the shortened signature header and ends immediately before
  the public key. Neither operand is overwritten by the vector stores.

  Checked claims:
  * A selected missing-output SINGLE reaches the common return
    contract with the independent legacy digest bytes at RAX.
  * The checker retains the active script, shortened signature and
    public key in the same memory as that result.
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

open Core.Legacy.Readback (resultTest)
open Eval.LegacyHash (Restored oneStore oneStore_frame)

variable {y : State}

/-- The checker receives the actual special digest after both linked
loads and stores, a guard check, six pops and a checked RET. -/
theorem LegacyDecision.returnOne
    (h : LegacyDecision tx i coin hash signature key ptr address array method v u t d)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (shape : Spend.HasKeyShape key) (single : Script.Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i) :
    ∃ y, LegacyHashReturn tx i coin hash signature key ptr address array method v u t d y := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call⟩ := h.entry.reached.path
  have data := h.memory size bound
  obtain ⟨image, read⟩ := data.source.legacyOne size
  have special : AtChoice permissions coreAMD64SignatureHashBase hashSP t i method d 2143 := by
    simpa [destination, single, missing] using h.choice
  have output : t.regs 7 = checkerSP + 48 := call.call.buffers.1
  have tls : t.fsBase = 0x6000 := call.args.2.2.2.1
  obtain ⟨y, ret, mem, bytes⟩ :=
    special.returnOne h.entry.text.1 h.entry.text.2 call.call.stack.1
      (by rw [call.call.stack.2.1]; decide)
      (readable (by decide)) (by rw [tls]; exact readable (by decide)) image read
      (by rw [output]; exact writable (by decide) (by decide))
      (by rw [output]; exact separate (by decide) (by decide) (by decide))
      (by rw [output, tls]; exact separate (by decide) (by decide) (by decide))
      (by rw [tls]; exact separate (by decide) (by decide) (by decide))
  rw [output] at mem
  have frame : Scan.Framed d.mem y.mem (checkerSP + 48) 32 := mem.symm ▸ oneStore_frame _ _
  refine ⟨y, h, ret, frame, data.belowHelper
    (fun _ _ gap => frame _ _ (gap.storeField 3704 32 (by decide))) size bound, ?_, ?_, ?_⟩
  · rw [ret.kept.2.2.2.1, call.call.saved.2.2.2.2.1]
    have header : DisjointRead (checkerSP + 48) 32 (checkerSP + 16) 24 :=
      separate (by decide) (by decide) (by decide)
    have buf : DisjointRead (checkerSP + 48) 32 (payload 4) 520 :=
      separate (by decide) (by decide) (by decide)
    have shorter := h.shorter bound
    refine ⟨shorter.1.after (fun j hj => frame _ _ (header.field j 8 hj)), ?_⟩
    intro j hj
    have fit : j < 520 := by rw [List.length_dropLast] at hj; omega
    exact (frame.byte buf fit).trans (shorter.2 j hj)
  · rw [ret.kept.2.2.2.2.2]
    have saved : DisjointRead hashSP 792 (t.regs 15) 65 := by
      rw [call.args.2.1]
      exact separate (by decide) (by decide) (by decide)
    have after : DisjointRead (checkerSP + 48) 32 (t.regs 15) 65 := by
      rw [call.args.2.1]
      exact separate (by decide) (by decide) (by decide)
    have fit : key.length ≤ 65 := by
      by_contra bad
      exact Spend.badShape_of_length (by omega) (by omega) shape
    intro j hj
    rw [frame.byte after (hj.trans_le fit), h.choice.frame.byte saved (hj.trans_le fit)]
    exact h.entry.reached.localKey j hj
  rw [Script.Sighash.legacy_single_bug _ _ single missing]
  exact ShaReply.reads (by rw [Script.Sighash.one_bytes]; rfl)
    (by rw [Script.Sighash.one_bytes]; decide) bytes

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
