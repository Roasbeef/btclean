import BtcLean.Impl.ISA.RV64.EvalPayloadResume
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceSetup

/-!
  # The live RV64 frame across repeated pushes

  Checked claims:
  * The reader preserves the interpreter registers and protected frame.
  * Both insertion paths preserve every caller field outside the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- The interpreter retains the caller, base version and opcode position. -/
def Registers (r : Nat → Word) (sp stop : Word) (index : Nat) (regs : Nat → Word) : Prop :=
  Live r sp regs ∧ regs 22 = 0 ∧ regs 23 = word index ∧ regs 24 = -1 ∧ regs 27 = stop

/-- The reader returns the live interpreter registers unchanged. -/
theorem Registers.afterRead (state : Registers r sp stop n s.regs)
    (args : ReaderCall base s.regs s.mem t) (keep : GetOp.Restored t.regs regs) :
    Registers r sp stop n regs := by
  obtain ⟨⟨top, gp, tp, obj, script, err⟩, ver, idx, active, last⟩ := state
  obtain ⟨_, st, g, th, _, stk, loc, status, _, _, version, pos, flag, _, _, endReg⟩ := keep
  have held := args.2.2.2.2.2.2.2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (disch := decide) only [st, g, th, stk, loc, status, version, pos, flag, endReg,
      held, top, gp, tp, obj, script, err, ver, idx, active, last]

/-- The reader also keeps the register that selects the signature version. -/
theorem versionAfterRead (args : ReaderCall base s.regs s.mem t)
    (keep : GetOp.Restored t.regs regs) (zero : s.regs 21 = 0) : regs 21 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, same, _⟩ := keep
  have held := args.2.2.2.2.2.2.2
  simp (disch := decide) only [same, held, zero]

/-- The stable memory fields exclude the updated reader and main stack. -/
structure Stable (p : Permissions) (live : Word → Prop) (base sp guard canary : Word)
    (r : Nat → Word) (m heap : Memory) : Prop where
  /-- The three references name the same reader fields. -/
  refs : References heap sp
  /-- No conditional has been opened. -/
  depth : readLE heap (sp + 96) 8 = 0
  /-- Pushes do not consume the operation budget. -/
  count : readLE heap (sp + 72) 8 = 0
  /-- The opcode mask and the arguments of a signature check keep their values. -/
  constants : ∃ data n, Storage m (r 11) data n ∧ n < 2 ^ 31 ∧ Constants r sp data heap
  /-- The minimal-data check stays disabled. -/
  minimal : readLE heap (sp + 112) 8 = 0
  /-- The alternative stack has no backing store. -/
  alt : readLE heap (sp + 336) 8 = 0
  /-- The alternative stack remains empty. -/
  last : readLE heap (sp + 344) 8 = 0
  /-- External data outside the status and execution fields is unchanged. -/
  prior : CopiedReads live r sp m heap
  /-- The guard pointer and the pointed-to value remain available. -/
  check : Canary p heap base sp guard canary r
  /-- The saved words still equal those from the actual prologue. -/
  saved : ∃ saved, Saved saved sp canary r ∧ ∀ off : Word,
    1624 ≤ off.toNat → off.toNat + 8 ≤ 1744 →
    readLE heap (sp + off) 8 = readLE saved (sp + off) 8

/-- The reader can change its vector, opcode and cursor while
preserving the same protected caller frame and remaining inputs. -/
theorem Stable.afterRead (prev : Stable p live base sp guard canary r m heap)
    (copy : Eval.Copy.Site p live m r base sp guard canary)
    (frame : Span live sp 1744) (keep : Kept live sp heap out) :
    Stable p live base sp guard canary r m out := by
  obtain ⟨saved, save, words⟩ := prev.saved
  obtain ⟨_, _, store, size, held⟩ := prev.constants
  have slot := keep.slot frame
  refine ⟨keep.refs frame prev.refs,
    (slot _ (by decide) (by decide) (by decide)).trans prev.depth,
    (slot _ (by decide) (by decide) (by decide)).trans prev.count,
    ⟨_, _, store, size, held.after (slot _ (by decide) (by decide) (by decide))
      ⟨slot _ (by decide) (by decide) (by decide), slot _ (by decide) (by decide) (by decide),
        slot _ (by decide) (by decide) (by decide), slot _ (by decide) (by decide) (by decide)⟩⟩,
    (slot _ (by decide) (by decide) (by decide)).trans prev.minimal,
    (slot _ (by decide) (by decide) (by decide)).trans prev.alt,
    (slot _ (by decide) (by decide) (by decide)).trans prev.last,
    fun _ _ span low high stack =>
      (keep.external span low high).trans (prev.prior _ _ span low high stack),
    canaryAt copy prev.check keep (fun _ _ _ _ _ => rfl),
    saved, save, fun off lo hi => (slot off hi (by omega) (by omega)).trans (words off lo hi)⟩

/-- A push preserves the interpreter frame independently of the initial stack. -/
theorem Stable.insertAt (prev : Stable p live base sp guard canary r m heap)
    (copy : Eval.Copy.Site p live m r base sp guard canary)
    (keep : Eval.Copy.Kept live sp (r 10) heap out) :
    Stable p live base sp guard canary r m out := by
  obtain ⟨saved, save, words⟩ := prev.saved
  obtain ⟨_, _, store, size, held⟩ := prev.constants
  have slot := Eval.Copy.slot keep copy.reserved
  refine ⟨?_, (slot _ (by decide)).trans prev.depth, (slot _ (by decide)).trans prev.count,
    ⟨_, _, store, size, held.after (slot _ (by decide))
      ⟨slot _ (by decide), slot _ (by decide), slot _ (by decide), slot _ (by decide)⟩⟩,
    (slot _ (by decide)).trans prev.minimal,
    (slot _ (by decide)).trans prev.alt, (slot _ (by decide)).trans prev.last,
    fun _ _ span low high stack =>
      (keep _ _ span low stack).trans (prev.prior _ _ span low high stack),
    canaryAt copy prev.check (fun _ _ _ => rfl) keep,
    saved, save, fun off lo hi => (slot off hi).trans (words off lo hi)⟩
  simp (disch := decide) only [References, slot]
  exact prev.refs

/-- An insertion may rewrite the main stack but cannot change the
active interpreter frame, original script or saved return address. -/
theorem Stable.afterInsert (prev : Stable p live base sp guard canary r m heap)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (keep : Eval.Copy.Kept live sp (r 10) heap out) :
    Stable p live base sp guard canary r m out :=
  prev.insertAt copy.site keep

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
