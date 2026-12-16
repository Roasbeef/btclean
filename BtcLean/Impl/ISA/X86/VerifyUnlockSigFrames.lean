import BtcLean.Impl.ISA.X86.VerifyUnlockSigPath

/-!
  # The x86-64 EvalChecksig caller and builder frames

  The new frame and return link are strictly below the incoming
  helper link. The verifier's stack and both previously saved frames
  must survive as the nested call begins.

  Checked claims:
  * The path leaves every read outside its own 192 bytes unchanged.
  * Both links, the earlier frames and the original stack remain live.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

open Eval.CheckSig
open Scan (Framed)

variable {s : State}

/-- Only the 184-byte frame and eight-byte outgoing link are changed. -/
theorem BuilderPath.frame (path : BuilderPath s t) :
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
theorem BuilderPath.source (path : BuilderPath s t) (src : Source hash s.mem) :
    Source hash t.mem :=
  src.after fun a n external => path.frame _ _ (external.2.storeField 3872 192 (by decide))

omit supplied in
/-- Both callers still have their guard slots, register saves and
return links. -/
theorem BuilderPath.caller (path : BuilderPath s t) (saved : Caller s.mem) :
    Caller t.mem :=
  saved.after fun a n _ gap _ _ _ => path.frame _ _ (gap.storeField 3872 192 (by decide))

omit supplied in
/-- Both payloads, their headers and the actual four-slot allocation
survive the argument setup. -/
theorem BuilderPath.stack (path : BuilderPath s t)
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
theorem BuilderPath.links (path : BuilderPath s t)
    (link : readLE s.mem (sp - 40) 8 = coreAMD64EvalScriptBase + 13704) :
    readLE t.mem (t.regs 4) 8 = coreAMD64EvalCheckSigBase + 539 ∧
    readLE t.mem (sp - 40) 8 = coreAMD64EvalScriptBase + 13704 := by
  obtain ⟨_, _, _, _, entry⟩ := path.via
  obtain ⟨_, _, _, store⟩ := entry.stores
  constructor
  · rw [entry.top, store, atBuilder, Scan.read_eight]
  rw [path.frame _ _ (separate (by decide) (by decide) (by decide)), link]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
