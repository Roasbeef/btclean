import BtcLean.Impl.ISA.X86.VerifyUnlockWriterEntry
import BtcLean.Impl.ISA.Core.LegacyVersion
import BtcLean.Impl.ISA.X86.VerifyUnlockModeVersion

/-!
  # The independent version prefix at the x86-64 writer

  The checked load and copy determine the first four bytes.
  The temporary and link lie outside the initialized receiver.
  Version equality here is a conclusion about memory at Write.

  Checked claims:
  * RDI still points to the initialized receiver at the actual Write entry.
  * The actual RSI and RDX argument equals the preimage's first four bytes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {method : UInt8}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}

/-- All changes since the branch lie within the nested writer frame. -/
theorem ModeInitialized.frame (h : ModeInitialized method d ctor back) :
    Scan.Framed d.mem back.mem writerLow 752 := by
  intro a n gap
  have obj : DisjointRead writerContext 104 a n := gap.storeField 648 104 (by decide)
  have slot : DisjointRead writerLow 8 a n := by simpa using gap.storeField 0 8 (by decide)
  rw [h.mem, Eval.Hash.initializedRead obj slot, h.start.frame a n gap]

/-- The local version copy and the pushed link are in the same
frame as the writer. All other reads remain unchanged. -/
theorem ModeVersion.frame (h : ModeVersion method d ctor back call) :
    Scan.Framed d.mem call.mem writerLow 752 := by
  intro a n gap
  have link : DisjointRead writerLink 8 a n := gap.storeField 16 8 (by decide)
  have copy : DisjointRead versionCell 4 a n := gap.storeField 164 4 (by decide)
  rw [h.mem]
  exact (link.read_store ..).trans ((copy.read_store ..).trans (h.initialized.frame a n gap))

/-- The stack writes do not overlap the 104-byte receiver. -/
theorem ModeVersion.initial (h : ModeVersion method d ctor back call) :
    Core.Sha.Initial call.mem (call.regs 7) := by
  rw [h.receiver.1, h.mem, versionFrame]
  apply Core.Sha.Initial.after _ (fun _ _ gap => gap.read_store _ _)
    (separate (by decide) (by decide) (by decide))
  exact h.initialized.init.after (fun _ _ gap => gap.read_store _ _)
    (separate (by decide) (by decide) (by decide))

/-- The loaded version survives the four-byte copy and pushed return
word. The exact selected argument is the first independent preimage field. -/
theorem ModeVersion.argument (h : ModeVersion method d ctor back call)
    (header : Core.Legacy.HeaderAt d.mem tx.body) (code : List UInt8) (i : Nat) :
    ShaReply.argument call.mem (call.regs 6) (call.regs 2) =
      (Script.Sighash.legacyPreimage code tx.body i method.toUInt32).take 4 := by
  have link : DisjointRead (hashSP - 8) 8 (hashSP + 140) 4 :=
    separate (by decide) (by decide) (by decide)
  have old := h.initialized.frame (transaction + 48) 4
    (separate (by decide) (by decide) (by decide))
  rw [h.args.1, h.args.2]
  apply header.version_copy
  rw [h.mem, versionFrame, versionCell, link.read_store, readWriterWord, old, header.version]
  simp [resize, BitVec.zeroExtend, BitVec.truncate]

/-- The four-byte version call has the exact checked ABI and full
scratch permissions at the first return site. -/
theorem ModeVersion.entry (h : ModeVersion method d ctor back call) :
    WriterEntry call writerLink (coreAMD64SignatureHashBase + 262) := by
  refine writerEntry (.inl rfl) ⟨h.pc, h.text⟩ h.top ?_ (by decide)
    h.thread h.receiver.1 ?_ ?_ ?_
  · rw [h.mem, versionFrame, writerLink, Scan.read_eight]
  all_goals rw [h.args.1, h.args.2]
  · exact readable (by decide)
  all_goals exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
