import BtcLean.Impl.ISA.X86.EvalNopReturn

/-!
  # The x86-64 singleton loop after a numeric insertion

  The reader fits inside the move helper's live region. The fresh
  payload byte and its separately allocated header therefore miss
  the reader, the opcode counters and the two output slots.

  Checked claims:
  * Every counted iteration preserves the exact Script number.
  * The initial token fields survive both allocations.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Copy (LoopAccess ItemFrame ItemSite NopInputs)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r regs : Nat → Word}
  {f : Flags} {m heap out : Memory} {base low sp fs err canary ret data stop buf fresh : Word}
  {n count : Nat} {op : UInt8} {tail : List UInt8} {response : State → Option State}

/-- The two fresh allocations and the caller's stack header satisfy
all permissions and separation conditions for later OP_NOPs. -/
theorem Positive.loopAccess (env : Positive p live m r base sp low fs err canary n)
    (pos : 0 < n) (bound : n ≤ 16)
    (byte : Number.Allocation live p buf)
    (alloc : StackMove.Allocation (owned live buf) p fresh) :
    LoopAccess p (fun mem => Output.Holds mem fresh buf (buf + 1) (Script.ScriptNum.encode n))
      low sp (r 7) fs := by
  refine ⟨env.depth, env.safe.key.2.1, env.safe.empty.2.1, env.move.output.2.1, ?_⟩
  intro m out writes item
  have child : Span live (sp - 96) 96 := by
    rw [readerBase env.depth]
    have span := env.move.frame.field 8 96 (by decide)
    rw [BitVec.add_assoc] at span
    exact span
  have parent : Span live sp 1848 := by
    simpa using env.reserved.frame.field 0 1848 (by decide)
  refine ⟨item.1.after ?_, ?_⟩
  · intro i hi
    exact writes.externalRead
      ((alloc.apart (child.mono (fun _ h => .inl h))).flip.field i 8 hi)
      ((alloc.apart (parent.mono (fun _ h => .inl h))).flip.field i 8 hi)
  intro i hi
  have length : (Script.ScriptNum.encode n).length = 1 := by
    rw [RV64.Eval.Numeric.encode_positive pos bound]
    rfl
  have eq := writes.externalRead (byte.apart child).flip (byte.apart parent).flip
  rw [readByte, readByte] at eq
  have value : out buf = m buf := by
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  have same := item.2 i hi
  have zero : i = 0 := by omega
  subst i
  simpa [word, value] using same

/-- After the first positive push the count is still zero and the
cursor is one byte beyond the original script pointer. -/
theorem numberFrame {s : State}
    (decoded : Decoded base sp fs data stop op r s)
    (count : (readLE s.mem (sp + 100#64) 4).truncate 32 = 0)
    (frame : AfterRead r m s.mem sp err)
    (exit : ExitFrame p out base sp fs ret err r)
    (reader : Btcd.RiscV.Text.Mapped (base + 0xd3b0) TokenizerImages.coreAMD64GetOp out)
    (reserved : LiveExit live base sp (r 7) err) (top : sp = low + 136)
    (keep : Preserved live low sp (r 7) s.mem out)
    (header : Output.Header out (r 7) fresh (fresh + 24) (fresh + 24))
    (item : Output.Holds out fresh buf (buf + 1) (Script.ScriptNum.encode n)) :
    ItemFrame (fun mem => Output.Holds mem fresh buf (buf + 1) (Script.ScriptNum.encode n))
      p live r m base low sp fs err ret stop fresh out ∧
    readLE out (sp + 184#64) 8 = data + 1 ∧
    (readLE out (sp + 100#64) 4).truncate 32 = 0 := by
  obtain ⟨_, _, _, _, cursor, _, empty, depth, active, _, last, stack, ver, refs⟩ := decoded
  have slot := keep.slot reserved top
  refine ⟨⟨exit, reader, ?_, ?_, ?_, (slot _ _ (by decide) (by decide)).trans last,
    (slot _ _ (by decide) (by decide)).trans stack, ?_, ?_, header, item, ?_⟩,
    (slot _ _ (by decide) (by decide)).trans cursor, ?_⟩
  · simp (disch := decide) only [References, slot]
    exact refs
  · rw [slot _ _ (by decide) (by decide), depth]
  · rw [slot _ _ (by decide) (by decide), active]
  · rw [slot _ _ (by decide) (by decide), ver]
  · apply empty.after
    intro i hi
    simp only [BitVec.add_assoc]
    rw [slot _ _ _ _]
    all_goals simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · intro a n region safe
    exact (keep _ _ ⟨region.1, region.2.1, safe.storeField 352 24 (by decide)⟩ region.2.2).trans
      (frame _ _ (childGap top region.2.1) safe)
  rw [slot _ _ (by decide) (by decide), count]

end BtcLean.Impl.ISA.X86.Eval.Numeric
