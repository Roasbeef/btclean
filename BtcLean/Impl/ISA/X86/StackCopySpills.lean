import BtcLean.Impl.ISA.X86.StackCopyCalls

/-!
  # The x86-64 constructor's saved words across nested calls

  The allocator and copy use the bottom of the private frame.
  Its capacity word sits between the last two argument spills.

  Checked claims:
  * The first response retains the source vector and saved caller state.
  * Writes to the first 24 bytes, the length spill at offset 32 and
    fresh memory preserve the capacity and saved registers.
-/

namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base bias sp fs canary fresh ptr buf fn : Word} {n : Nat}
  {live : Word → Prop} {response : State → Option State}


/-- The capacity chosen by the helper stays beside the saved frame. -/
def WaitingAt (live : Word → Prop) (sp canary capacity : Word) (r : Nat → Word)
    (m out : Memory) : Prop :=
  Heap.Preserved live sp 112 m out ∧ Saved out sp canary r ∧ readLE out (sp + 24#64) 8 = capacity

/-- The live bytes outside the frame, the capacity and all caller
registers that the epilogue will reload still have their values. -/
def Waiting (live : Word → Prop) (sp canary : Word) (r : Nat → Word) (m out : Memory) : Prop :=
  Heap.Preserved live sp 112 m out ∧ Saved out sp canary r ∧ readLE out (sp + 24#64) 8 = 1

/-- The nested calls can change the return word and two argument slots.
The other live bytes retain their earlier values. -/
def Spills (live : Word → Prop) (sp : Word) (m out : Memory) : Prop :=
  ∀ a k, Span live a k → DisjointRead sp 24 a k → DisjointRead (sp + 32#64) 8 a k →
    readLE out a k = readLE m a k

/-- The saved registers, capacity and protected caller memory survive
writes confined to the three nested call slots and non-live memory. -/
theorem WaitingAt.after {capacity : Word} (h : WaitingAt live sp canary capacity r m heap)
    (frame : Span live sp 120) (keep : Spills live sp heap out) :
    WaitingAt live sp canary capacity r m out := by
  refine ⟨fun a k live gap => ?_, ?_, ?_⟩
  · exact (keep a k live (Output.narrow gap (by decide))
      (gap.storeField 32 8 (by decide))).trans (h.1 a k live gap)
  · have same (off : Word) (lo : 48 ≤ off.toNat) (fits : off.toNat + 8 ≤ 120) :
        readLE out (sp + off) 8 = readLE heap (sp + off) 8 := by
      apply keep
      · simpa using frame.field off.toNat 8 fits
      · suffices sep : DisjointRead (sp + 0#64) 24 (sp + off) 8 by simpa using sep
        apply DisjointRead.atOffsets
        intro i
        rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      · apply DisjointRead.atOffsets
        intro i
        rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
    simp (disch := decide) only [Saved, same]
    exact h.2.1
  · have gap : DisjointRead (sp + 0#64) 24 (sp + 24#64) 8 :=
      DisjointRead.atOffsets sp (by decide)
    exact (keep _ _ (frame.field 24 8 (by decide)) (by simpa using gap)
      (DisjointRead.atOffsets sp (by decide))).trans h.2.2

/-- The first insertion preserves its capacity of one across the spills. -/
theorem Waiting.after (h : Waiting live sp canary r m heap)
    (frame : Span live sp 120) (keep : Spills live sp heap out) :
    Waiting live sp canary r m out :=
  WaitingAt.after (capacity := 1) h frame keep

/-- A protected source header and its bytes are unchanged outside the frame. -/
theorem sourceAfterAt {bytes : List UInt8} {limit : Word}
    (source : Span live (r 2) 24) (safe : DisjointRead sp 112 (r 2) 24)
    (payload : Output.Holds m (r 2) buf limit bytes)
    (src : Span live buf bytes.length) (gap : DisjointRead sp 112 buf bytes.length)
    (kept : Heap.Preserved live sp 112 m heap) :
    Output.Holds heap (r 2) buf limit bytes := by
  refine ⟨payload.1.after (fun i hi =>
    kept _ _ (source.field i 8 hi) (safe.field i 8 hi)), ?_⟩
  intro i hi
  exact (kept.byte src gap hi).trans (payload.2 i hi)

/-- The reader's first fully occupied vector survives the calls. -/
theorem sourceAfter {bytes : List UInt8} (env : Inputs p live m r base sp fs canary)
    (payload : Output.Holds m (r 2) buf (buf + word bytes.length) bytes)
    (src : Span live buf bytes.length) (gap : DisjointRead sp 112 buf bytes.length)
    (kept : Heap.Preserved live sp 112 m heap) :
    Output.Holds heap (r 2) buf (buf + word bytes.length) bytes :=
  sourceAfterAt env.source.1 (Output.narrow env.source.2.2.flip (by decide))
    payload src gap kept

/-- The first allocation supplies the uninitialized header. Its return
registers and private frame are ready for the nonempty source test. -/
theorem allocateHeader (env : Inputs p live m r base sp fs canary)
    (empty : Output.Header m (r 7) 0 0 0)
    (header : Runtime p live response base sp ⟨base, r, f, m, fs⟩) :
    ∃ fresh regs flags heap,
      Eval.Numeric.ViaNew p live response (base + 0x33d460) (base + 540) sp 24 fresh
        ⟨base, r, f, m, fs⟩ ⟨base + 540, regs, flags, heap, fs⟩ ∧
      StackMove.Allocation live p fresh ∧ Pending r regs ∧ regs 0 = fresh ∧
      regs 4 = sp + 8 ∧ readLE heap (sp + 16#64) 8 = r 2 ∧
      Waiting live sp canary r m heap := by
  obtain ⟨s, path, site, image, executable, stack, link, size, tls, across, offset, count,
    outer, localSaves⟩ := requestHeader (f := f) env empty
  obtain ⟨⟨addr, regs, flags, heap, thread⟩, reply, resume, fresh⟩ :=
    header s path site image executable stack env.aligned link size
  obtain ⟨back, top, segment, held, keep⟩ := id resume
  dsimp only at back top segment held keep fresh
  rw [stack, link] at back
  rw [stack] at top
  rw [tls] at segment
  subst addr thread
  refine ⟨_, regs, flags, heap, ⟨s, _, path, site, image, executable, stack, link, size, reply,
    resume, rfl, .refl⟩, fresh, ?_, rfl, top, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [Pending, held]
    exact across
  · exact (keep.read (env.frame.field 16 8 (by decide))).trans offset
  · exact (Heap.of_framed outer).respond keep
  · have same (off : Word) (fits : off.toNat + 8 ≤ 120) :
        readLE heap (sp + off) 8 = readLE s.mem (sp + off) 8 :=
      keep.read (by simpa using env.frame.field off.toNat 8 fits)
    simp (disch := decide) only [Saved, same]
    exact localSaves
  · exact (keep.read (env.frame.field 24 8 (by decide))).trans count

end BtcLean.Impl.ISA.X86.StackCopy
