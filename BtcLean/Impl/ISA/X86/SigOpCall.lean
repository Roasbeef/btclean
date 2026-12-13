import BtcLean.Impl.ISA.X86.SigOpEnd
import BtcLean.Impl.ISA.Core.CounterFrame

/-!
  # The x86-64 signature counter's reader call

  The linked call sets both output references inside the caller's
  frame and requests no payload copy. Its target is the same relocated
  function as in the reader proof.

  Checked claims:
  * Calling the linked reader returns to the actual result test with
    the token result, saved count and previous opcode.
  * The nested frame and the two output references fit below the
    caller's guard. Disjoint reads retain their original values.
-/

namespace BtcLean.Impl.ISA.X86.SigOps

open BtcLean.Script BtcLean.Impl.ISA.Core.Count
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small word_sub)

set_option maxRecDepth 8192

variable {p stop base sp fs : Word} {m : Memory} {op prev : UInt8} {acc : Nat}
  {r initial : Nat → Word} {accurate : Bool}

/-- The linked displacement reaches the relocated opcode reader. -/
abbrev target (base : Word) := base + (-688)

/-- The caller reserves eight bytes for the return PC below RSP.
The opcode reader then allocates another 88 bytes. -/
abbrev Live (base sp fs : Word) (initial : Nat → Word) (m : Memory) (stop : Word) : Prop :=
  Site sp 96 m base coreAMD64SigOps (target base) coreAMD64GetOp (initial 7) stop (fs + 40)

/-- Every call returns at the Boolean test with the counter registers
intact and the output fields specified by the reader. -/
def ReadBack (base sp fs : Word) (initial : Nat → Word) (accurate : Bool)
    (m : Memory) (p : Word) (bytes : List UInt8) (prev : UInt8) (acc : Nat) (t : State) : Prop :=
  t.pc = base + 103 ∧ Held sp initial accurate t.regs ∧ t.fsBase = fs ∧
    t.regs 5 = word prev.toNat ∧ t.regs 3 = zx (word acc) ∧ Changes sp 96 m t.mem ∧
    ReadResult bytes p (readLE t.mem (sp + 16) 8) (readLE t.mem (sp + 12) 4) (t.regs 0)

variable {bytes : List UInt8}

private theorem returnSlot (sp : Word) : (outputs sp 96).Clear 88 (sp - 8) 8 := by
  unfold Area.Clear outputs
  simp only [BitVec.sub_eq_add_neg]
  exact ⟨DisjointRead.atOffsets sp (by decide), DisjointRead.atOffsets sp (by decide),
    DisjointRead.atOffsets sp (by decide)⟩

private theorem invoke (r : Nat → Word) (f : Flags)
    (live : Live base sp fs initial m stop)
    (keep : Held sp initial accurate (put r 4 sp))
    (old : r 5 = word prev.toNat) (count : r 3 = zx (word acc))
    (view : ScriptRange m p stop bytes) (data : Outside sp 96 p bytes.length)
    (pos : readLE m (sp + 16) 8 = p) (slot : r 4 = sp - 8) (it : r 7 = sp + 16)
    (last : r 6 = stop) (dst : r 2 = sp + 12) (null : r 1 = 0) :
    Arrives ⟨target base, r, f, store64 m (sp - 8) (base + 103), fs⟩
      (ReadBack base sp fs initial accurate m p bytes prev acc) := by
  let pushed := store64 m (sp - 8) (base + 103)
  have frame : Changes sp 96 m pushed := by
    intro a n safe
    have sep := safe.storeField 88 8 (by decide)
    rw [show sp - word 96 + BitVec.ofNat 64 88 = sp - 8 by unfold word; bv_decide] at sep
    exact sep.read_store m _
  have area : GetOp.area r = outputs sp 96 := by
    unfold GetOp.area outputs
    rw [slot, it, dst, show sp - 8 - 88 = sp - word 96 by unfold word; bv_decide]
  have atTarget : base - coreAMD64SigOpsBase + coreAMD64GetOpBase = target base := by
    unfold target coreAMD64SigOpsBase coreAMD64GetOpBase
    bv_decide
  have reader := GetOp.returns_getScriptOp (base - coreAMD64SigOpsBase) r fs f pushed p bytes
  rw [atTarget, area, last, slot] at reader
  have cursor : readLE pushed (sp + 16) 8 = p := by
    have sep : DisjointRead (sp - 8) 8 (sp + 16) 8 := by
      rw [BitVec.sub_eq_add_neg]
      exact DisjointRead.atOffsets sp (by decide)
    exact (sep.read_store m _).trans pos
  have input := view.after (out := pushed) (fun _ => frame.byte data)
  have site := live.after frame
  have run := reader (site.entry (by decide) input data cursor) (Count.clear site.canary
    (by decide)) (returnSlot sp) null
  obtain ⟨before, after, path, _, ret, pc, seg, regs, same, result⟩ := run
  rw [slot, show readLE pushed (sp - 8) 8 = base + 103 from Scan.read_eight ..] at pc
  rw [it, dst] at result
  rw [area] at same
  obtain ⟨stack, bx, bp, r12, r13, r14, r15⟩ := regs
  rw [slot, BitVec.sub_add_cancel] at stack
  refine ⟨after, path.tail ret, pc, ?_, seg, bp.trans old, bx.trans count,
    Count.join frame (changes same (by decide)), result⟩
  unfold Held
  rw [stack, r12, r13, r14, r15]
  exact keep

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The counter sets the arguments, pushes the return PC and reaches
the result test through the linked reader with the exact output fields. -/
theorem call (f : Flags) (live : Live base sp fs initial m stop)
    (keep : Held sp initial accurate r)
    (old : r 5 = word prev.toNat) (count : r 3 = zx (word acc))
    (view : ScriptRange m p stop bytes) (data : Outside sp 96 p bytes.length)
    (pos : readLE m (sp + 16) 8 = p) (last : r 6 = stop) :
    Arrives ⟨base + 88, r, f, m, fs⟩ (ReadBack base sp fs initial accurate m p bytes prev acc) := by
  have hm := live.counter
  x86_block hm
  simp only [zeroAdd, keep.1, keep.2.1]
  refine invoke _ _ live ?_ ?_ ?_ view data pos ?_ ?_ ?_ ?_ ?_
  · exact ⟨rfl, keep.2⟩
  · exact old
  · exact count
  · rfl
  · rfl
  · exact last
  · rfl
  · rfl

end BtcLean.Impl.ISA.X86.SigOps
