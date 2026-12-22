import BtcLean.Impl.ISA.X86.VerifySavedPairCopyPath

/-!
  # The flagged copy preserves the active pair and the outer links

  The entire write interval consists of the 184-byte helper frame
  and the builder return link. The earlier backup and caller
  fields lie outside that interval.

  Checked claims:
  * The two active vectors and the external loader are unchanged.
  * The return words name EvalChecksig +539 and EvalScript +13704.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.CheckSig

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Scan (Framed)
variable {items : Core.StackItems.Items}

/-- Only the 184-byte frame and eight-byte outgoing link are changed. -/
theorem CopyPath.frame (path : CopyPath s t) :
    Framed s.mem t.mem (helperSP - 8) 192 := by
  obtain ⟨b, _, mem, _, entered⟩ := path.via
  obtain ⟨heap, copy, _, store⟩ := entered.stores
  intro a n gap
  have link : DisjointRead (helperSP - 8) 8 a n :=
    fun i hi => le_trans (by decide) (gap i hi)
  have localGap : DisjointRead helperSP 184 a n := gap.storeField 8 184 (by decide)
  rw [store, builderRead _ link (localGap.storeField 80 32 (by decide)),
    copy _ _ (localGap.storeField 48 25 (by decide)), mem]
  exact Eval.CheckSig.localFrame _ _ _ _ _ _ _ localGap

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original input and static script and helper images survive
the frame setup and the nested call. -/
theorem CopyPath.source (path : CopyPath s t) (src : Source hash s.mem) :
    Source hash t.mem :=
  src.after fun a n external => path.frame _ _ (external.2.storeField 3872 192 (by decide))
omit supplied in
/-- Both payloads, their headers and the actual four-slot allocation
survive the argument setup. -/
theorem CopyPath.stack (path : CopyPath s t)
    (stack : MainStack permissions live s.mem sp array 4 items) :
    MainStack permissions live t.mem sp array 4 items := by
  apply stack.after
  · apply stack.header.after
    intro i hi
    exact path.frame _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead (helperSP - 8) 192 (sp + 1984#64) 24).field i _ hi)
  intro a n away
  exact path.frame _ _ (away _ _ (held (by decide)))

omit supplied in
/-- The nested CALL saves the point after the signature insertion,
and the original EvalChecksig return still targets EvalScript +13704. -/
theorem CopyPath.links (path : CopyPath s t)
    (link : readLE s.mem (sp - 40) 8 = coreAMD64EvalScriptBase + 13704) :
    readLE t.mem (t.regs 4) 8 = coreAMD64EvalCheckSigBase + 539 ∧
    readLE t.mem (sp - 40) 8 = coreAMD64EvalScriptBase + 13704 := by
  obtain ⟨_, _, _, _, entry⟩ := path.via
  obtain ⟨_, _, _, store⟩ := entry.stores
  constructor
  · rw [entry.top, store, atBuilder, Scan.read_eight]
  rw [path.frame _ _ (separate (by decide) (by decide) (by decide)), link]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
