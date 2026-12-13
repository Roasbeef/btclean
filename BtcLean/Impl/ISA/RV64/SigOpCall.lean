import BtcLean.Impl.ISA.RV64.GetOpNull
import BtcLean.Impl.ISA.RV64.SigOpEnd
import BtcLean.Impl.ISA.Core.CounterFrame

/-!
  # The RV64 signature counter's reader call

  The linked call sets both output references inside the caller's
  frame and requests no payload copy. Its target is the same relocated
  function as in the reader proof.

  Checked claims:
  * Calling the linked reader returns to the actual result test with
    the token result, saved count and previous opcode.
  * The nested frame and the two output references fit below the
    caller's guard. Disjoint reads retain their original values.
  * With a map all reader instructions and memory accesses are checked.
-/

namespace BtcLean.Impl.ISA.RV64.SigOps

open BtcLean.Script BtcLean.Impl.ISA.Core.Count
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small word_sub)

set_option maxRecDepth 8192

variable {p stop base sp guard : Word} {m : Memory} {op prev : UInt8} {acc : Nat}
  {r initial : Nat → Word} {accurate : Bool}

/-- The reader immediately precedes the counter in the pinned image. -/
abbrev target (base : Word) := base + (-548)

/-- Both counter and reader use the same guard pointer slot. -/
abbrev slot (base : Word) := target base + 0x6b153e

/-- The shared slot and both symbols remain available throughout the scan.
C.JR must return to the instruction following the JAL. -/
def Live (base sp guard : Word) (initial : Nat → Word) (m : Memory) (stop : Word) : Prop :=
  Site sp 112 m base coreRV64SigOps (target base) coreRV64GetOp (initial 10) stop guard ∧
  Outside sp 112 (slot base) 8 ∧ readLE m (slot base) 8 = guard ∧
  (base + 104) &&& ~~~1 = base + 104

/-- Every call returns at the Boolean test with the counter registers
intact and the output fields specified by the reader. -/
def ReadBack (base sp guard : Word) (initial : Nat → Word) (accurate : Bool)
    (m : Memory) (p : Word) (bytes : List UInt8) (prev : UInt8) (acc : Nat) (t : State) : Prop :=
  t.pc = base + 104 ∧ Held sp guard initial accurate t.regs ∧
    t.regs 18 = word prev.toNat ∧ t.regs 9 = sx (word acc) ∧ Changes sp 112 m t.mem ∧
    ReadResult bytes p (readLE t.mem (sp + 16) 8) (readLE t.mem (sp + 12) 4) (t.regs 10)

variable {bytes : List UInt8} {out : Memory}

/-- The guard pointer survives every call under the same frame condition. -/
theorem Live.after (live : Live base sp guard initial m stop) (frame : Changes sp 112 m out) :
    Live base sp guard initial out stop :=
  ⟨live.1.after frame, live.2.1, (frame _ _ live.2.1).trans live.2.2.1, live.2.2.2⟩

/-- The two code images, guard, object fields and both frames have
the permissions needed for the full counter loop. -/
structure Access (perm : Permissions) (base sp guard obj : Word) : Prop where
  /-- The linked counter can execute. -/
  text : TextAccess perm base coreRV64SigOps.size
  /-- The linked reader can execute at the target of JAL. -/
  reader : TextAccess perm (target base) coreRV64GetOp.size
  /-- The shared pointer slot is readable. -/
  cell : DataAccess perm.readable (slot base) 8
  /-- The canary is readable. -/
  key : DataAccess perm.readable guard 8
  /-- The prevector has a readable data pointer field. -/
  pointer : DataAccess perm.readable obj 8
  /-- The prevector size discriminator is readable. -/
  tag : DataAccess perm.readable (obj + 28) 4
  /-- The stack is word aligned. -/
  aligned : sp.toNat % 8 = 0
  /-- The counter may read its 128-byte frame. -/
  read : Span perm.readable sp 128
  /-- The counter may write its 128-byte frame. -/
  write : Span perm.writable sp 128
  /-- The reader may read the next 112 bytes below the counter. -/
  below : Span perm.readable (sp - word 112) 112
  /-- The reader may write the next 112 bytes below the counter. -/
  save : Span perm.writable (sp - word 112) 112

/-- Both frame permissions and the current script range give the
accesses of a null-output call at the linked reader. -/
theorem Access.callee {perm : Permissions}
    (access : Access perm base sp guard (initial 10))
    (live : Live base sp guard initial m stop)
    (script : Span perm.readable p bytes.length)
    (area : GetOp.area r = outputs sp 112) (it : r 10 = sp + 16) (dst : r 12 = sp + 12) :
    GetOp.ReaderAccess perm (target base) r m p bytes.length := by
  have addr : GetOp.guardAddress (target base) m = guard := live.2.2.1
  refine ⟨access.reader, access.cell, addr.symm ▸ access.key, ?_, ?_, ?_, script, ?_, ?_, ?_⟩
  · rw [area]
    exact access.below
  · rw [area]
    exact access.save
  · rw [area]
    change (sp - word 112).toNat % 8 = 0
    have align := access.aligned
    rw [BitVec.toNat_sub, show (word 112).toNat = 112 by decide]
    omega
  · rw [it]
    exact Spend.rvSlot access.read access.aligned (by decide) (by decide) (by decide)
  · rw [it]
    exact Spend.rvSlot access.write access.aligned (by decide) (by decide) (by decide)
  · rw [dst]
    exact Spend.rvSlot access.write access.aligned (by decide) (by decide) (by decide)

private theorem invoke {mode : Option Permissions}
    (access : Need mode (fun a => Access a base sp guard (initial 10) ∧
      Span a.readable p bytes.length))
    (r : Nat → Word)
    (live : Live base sp guard initial m stop) (keep : Held sp guard initial accurate r)
    (old : r 18 = word prev.toNat) (count : r 9 = sx (word acc))
    (view : ScriptRange m p stop bytes) (data : Outside sp 112 p bytes.length)
    (pos : readLE m (sp + 16) 8 = p) (link : r 1 = base + 104) (it : r 10 = sp + 16)
    (last : r 11 = stop) (dst : r 12 = sp + 12) (null : r 13 = 0) :
    ArrivesWith mode ⟨target base, r, m⟩
      (ReadBack base sp guard initial accurate m p bytes prev acc) := by
  have area : GetOp.area r = outputs sp 112 := by
    unfold GetOp.area outputs
    rw [keep.1, it, dst, BitVec.add_neg_eq_sub]
    rfl
  have addr : GetOp.guardAddress (target base) m = guard := live.2.2.1
  have entry : (GetOp.area r).Entry 112 (target base) coreRV64GetOp m p (r 11) bytes := by
    rw [area, last]
    exact live.1.entry (by decide) view data pos
  have got : DisjointRead (GetOp.area r).sp 112 (target base + 0x6b153e) 8 := by
    rw [area]
    exact (Count.clear live.2.1 (by decide : 112 ≤ 112)).1
  have safe : (GetOp.area r).Clear 112 (GetOp.guardAddress (target base) m) 8 := by
    rw [area, addr]
    exact Count.clear live.1.canary (by decide)
  have aligned : r 1 &&& ~~~1 = r 1 := by rw [link]; exact live.2.2.2
  have returned : ArrivesWith mode ⟨target base, r, m⟩ (GetOp.Returned r m p bytes) := by
    cases mode with
    | none =>
      have atTarget : base - coreRV64SigOpsBase + coreRV64GetOpBase = target base := by
        unfold target coreRV64SigOpsBase coreRV64GetOpBase
        bv_decide
      have reader := GetOp.returns_getScriptOp (base - coreRV64SigOpsBase) r m p bytes
      rw [atTarget] at reader
      obtain ⟨_, after, path, _, ret, result⟩ := reader entry got safe aligned null
      exact ⟨after, path.tail ret, result⟩
    | some perm =>
      obtain ⟨frame, script⟩ := access perm rfl
      obtain ⟨_, after, path, _, ret, result⟩ :=
        GetOp.checked_getScriptOp entry got safe (frame.callee live script area it dst) aligned null
      exact ⟨after, path.tail ret, result⟩
  obtain ⟨after, path, pc, regs, same, result⟩ := returned
  rw [it, dst] at result
  rw [area] at same
  obtain ⟨_, stack, gp, tp, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := regs
  refine ⟨after, path, pc.trans link, ?_, s2.trans old, s1.trans count,
    changes same (by decide), result⟩
  unfold Held
  rw [stack, gp, tp, s0, s3, s4, s5, s6, s7, s8, s9, s10, s11]
  exact keep

/-- The counter runs the linked reader on the current suffix and resumes
at the result test with all accesses checked when a map is supplied. -/
theorem callWithAccess {mode : Option Permissions}
    (access : Need mode (fun a => Access a base sp guard (initial 10) ∧
      Span a.readable p bytes.length))
    (live : Live base sp guard initial m stop)
    (keep : Held sp guard initial accurate r)
    (old : r 18 = word prev.toNat) (count : r 9 = sx (word acc))
    (view : ScriptRange m p stop bytes) (data : Outside sp 112 p bytes.length)
    (pos : readLE m (sp + 16) 8 = p) (last : r 11 = stop) :
    ArrivesWith mode ⟨base + 94, r, m⟩
      (ReadBack base sp guard initial accurate m p bytes prev acc) := by
  have ex : Need mode (fun a => TextAccess a base coreRV64SigOps.size) :=
    fun a h => (access a h).1.text
  have hm := live.1.counter
  rv_block hm
  refine invoke access _ live ?_ ?_ ?_ view data pos ?_ ?_ ?_ ?_ ?_
  · exact keep
  · exact old
  · exact count
  · rfl
  · exact keep.2.2.2.2.2.1
  · exact last
  · exact keep.2.2.2.2.2.2.1
  · rfl

/-- The counter sets the arguments, calls the linked reader and returns
to the result test with the exact output fields on every path. -/
theorem call (live : Live base sp guard initial m stop)
    (keep : Held sp guard initial accurate r)
    (old : r 18 = word prev.toNat) (count : r 9 = sx (word acc))
    (view : ScriptRange m p stop bytes) (data : Outside sp 112 p bytes.length)
    (pos : readLE m (sp + 16) 8 = p) (last : r 11 = stop) :
    Arrives ⟨base + 94, r, m⟩ (ReadBack base sp guard initial accurate m p bytes prev acc) :=
  callWithAccess (mode := none) (by simp [Need])
    live keep old count view data pos last

end BtcLean.Impl.ISA.RV64.SigOps
