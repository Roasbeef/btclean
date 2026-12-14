import BtcLean.Impl.ISA.RV64.VerifyUnlockSequence
import BtcLean.Impl.ISA.RV64.VerifyDupTable
import BtcLean.Impl.ISA.RV64.VerifySplitContext
import BtcLean.Impl.ISA.RV64.EvalDupPrefix

/-!
  # A nonempty RV64 stack at a locking OP_DUP

  Checked claims:
  * The saved locking arguments and s5 survive the first dispatch.
  * The live dispatch entry leads to OP_DUP with the inherited
    array, every payload and the whole unread suffix intact.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

variable {m heap : Memory} {remaining : Word → Prop} {items : Items}
  {low code : Word} {regs : Nat → Word}

variable {bias fn move data stop witness : Word} {op : UInt8} {tail : List UInt8}
  {enabled empty p2sh : Bool} {u : State} {tokens : List Script.Token}

/-- The stack that arrived at the second interpreter call has
all the resources needed to preserve the occupied prefix across
the first opcode read. -/
theorem MainStack.inherited
    (view : MainStack p live s.mem sp array capacity items)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (frame : Span live sp 720) :
    Eval.Payload.Sequence.Inherited p live s.mem s.regs items array capacity := by
  obtain ⟨_, _, dst, _, _, _, _, record, _⟩ := call
  refine ⟨List.length_pos_iff.mpr view.nonempty, view.fits, ?_,
    ⟨view.entries, view.owned, view.slots⟩, ?_, ?_⟩
  · rw [dst]
    exact view.header
  · rw [record, BitVec.add_assoc]
    exact frame.field 380 4 (by decide)
  · rw [record, BitVec.add_assoc]
    exact frame.field 377 1 (by decide)

/-- For any represented locking suffix the second call reaches
the charged OP_DUP handler with all inherited payloads intact.
The remaining bytes start at the advanced cursor. The caller can
also recover the saved signature arguments. -/
theorem MainStack.enterDup
    (view : MainStack p live s.mem sp array capacity items)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (space : child sp = low + 144)
    (keep : ∀ a k, Protected live sp low (r 15) a k → readLE s.mem a k = readLE m a k)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (0x76 :: tail))
    (small : (0x76 :: tail).length ≤ 10000)
    (object : Span live (r 11) 32) (script : Span live data (0x76 :: tail).length)
    (reach : DisjointRead low 144 (r 11) 32)
    (apart : DisjointRead low 144 data (0x76 :: tail).length)
    (text : Span live (bias + coreRV64EvalScriptBase + 0xa50a) TokenizerImages.coreRV64GetOp.size)
    (maximum : Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (copy : Zero p live remaining m bias sp guard canary r)
    (legacy : Legacy p live remaining m bias sp low guard r)
    (gaps : SplitGaps p bias low)
    (dispatch : DupTable p live m bias sp low (r 15))
    (key : DisjointRead low 144 guard 8)
    (cell : Protected live sp low (r 15) (bias + coreRV64EvalScriptBase + 0x6bba48#64) 8)
    (carry : Bool := false) :
    CheckedArrives p s (fun t =>
      WithInputs carry (Eval.Dup.Prefix p s.mem s.regs (bias + coreRV64EvalScriptBase)
        (child sp) guard canary data stop t) (Eval.SigInputs s.regs (child sp) data t) ∧
      Eval.Payload.Sequence.Inherited p live t.mem s.regs items array capacity ∧
      ScriptRange t.mem (data + 1) stop tail) := by
  have now := legacy.loaded loaded frames gaps.write keep
  have init := legacy.restore gaps.write copy.reserved.image key env keep
  have pk := locking.protectedReads gaps.write ⟨object, reach, locking.object⟩
    ⟨script, apart, locking.script⟩ text cell keep
  have help := copy.protectedReads init gaps.write maximum gaps.inverse gaps.maximum keep
  have same : Preserved sp (r 15) s.mem s.mem := fun _ _ _ => rfl
  have prog := pk.program now frames init call same
  have fields : Fields sp (r 15) s.regs :=
    ⟨.inr call.2.2.2.2.2.2.2.1, call.2.2.2.2.2.2.2.2.1⟩
  have site := help.siteAt (s := s) init call.2.2.1 fields same
  obtain ⟨table, gap, reader, read⟩ := dispatch.after space call keep
  obtain ⟨t, trace, state, args⟩ := Eval.Dup.enterPrefix prog small table gap reader read true
  have target := call.1
  rw [eval_location] at target
  rw [← target] at trace
  have prior := view.inherited call (copy.frame.1.mono copy.subset)
  obtain ⟨_, _, _, _, _, _, _, _, frame, _⟩ := state.1
  exact ⟨t, trace, WithInputs.intro state args,
    prior.afterRead site frame (fun _ _ _ => rfl), state.suffix prog⟩

end BtcLean.Impl.ISA.RV64.Verify
