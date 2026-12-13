import BtcLean.Impl.ISA.RV64.ExecuteNumberPush

/-!
  # The RV64 byte allocation in PushInt

  The number encoder uses the same makeslice helper as the
  constructor. The element type is now byte and the capacity
  is nine. Its result need only support byte accesses.

  Checked claims:
  * The first word of the pinned byte descriptor is one.
  * The trampoline reaches the linked allocator with the byte type,
    zero length and capacity nine.
  * A successful allocator response preserves the saved words.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat}

/-- The linked makeslice request, including the live byte descriptor. -/
def NumberCall (p : Permissions) (sp g : Word) (s : State) : Prop :=
  s.pc = btcdRV64MakeSliceBase ∧ s.regs 1 = btcdRV64PushIntBase + 74 ∧
  s.regs 2 = sp ∧ s.regs 27 = g ∧ s.regs 10 = btcdRV64ByteTypeBase ∧
  s.regs 11 = 0 ∧ s.regs 12 = 9 ∧
  Mapped btcdRV64MakeSliceBase btcdRV64MakeSlice s.mem ∧
  TextAccess p btcdRV64MakeSliceBase btcdRV64MakeSlice.size ∧
  Mapped btcdRV64ByteTypeBase btcdRV64ByteType s.mem ∧
  Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size ∧
  readLE s.mem (s.regs 10) 8 = 1

/-- The trampoline enters the runtime with a one-byte element type. -/
theorem numberJump (h : StackSetup p live old m)
    (elem : Loaded live old m btcdRV64ByteTypeBase btcdRV64ByteType
      (Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size))
    (back : r 1 = btcdRV64PushIntBase + 74) (top : r 2 = sp) (thread : r 27 = g)
    (ptr : r 10 = btcdRV64ByteTypeBase) (len : r 11 = 0) (size : r 12 = 9) :
    CheckedArrives p ⟨btcdRV64MakeSliceTrampolineBase, r, m⟩
      (fun t => NumberCall p sp g t ∧ t.mem = m) := by
  have mapped := h.jump.1
  have ex := h.jump.2.1
  have stride := Text.readText (by decide +kernel) elem.1 0 8 (by decide +kernel)
  rw [BitVec.add_zero] at stride
  rv_block mapped
  have one : readLE m (r 10) 8 = 1 := by rw [ptr, stride]; decide +kernel
  exact ⟨_, .refl, ⟨rfl, back, top, thread, ptr, len, size, h.allocator.1,
    h.allocator.2.1, elem.1, elem.2.1, one⟩, rfl⟩

/-- A nine-byte nonnil region, disjoint from the protected data
and from the PushInt frame and its two argument slots. -/
def ByteStorage (p : Permissions) (protect : Word → Prop) (sp buf : Word) : Prop :=
  Storage protect p.readable buf 9 ∧ Span p.writable buf 9 ∧ DisjointRead buf 9 sp 144

/-- At a reachable request the allocator returns a fresh region,
preserving the caller's live bytes, stack pointer and goroutine.
No property of the initial bytes or of the spend result is required. -/
def NumberRuntime (p : Permissions) (protect : Word → Prop) (respond : State → Option State)
    (sp g : Word) (start : State) : Prop :=
  ∀ s, CheckedTrace p start s → NumberCall p sp g s →
    ∃ t, respond s = some t ∧ Next.Resumes protect s t ∧ ByteStorage p protect sp (t.regs 10)

/-- Two checked traces separated by the single byte allocation. -/
def ViaNumber (p : Permissions) (protect : Word → Prop) (respond : State → Option State)
    (sp g buf : Word) (start stop : State) : Prop :=
  ∃ s t, CheckedTrace p start s ∧ NumberCall p sp g s ∧
    respond s = some t ∧ Next.Resumes protect s t ∧ t.regs 10 = buf ∧
    ByteStorage p protect sp buf ∧ CheckedTrace p t stop

/-- The checked trace following makeslice can include more client code. -/
theorem ViaNumber.append (h : ViaNumber p protect respond sp g buf start s)
    (run : CheckedTrace p s t) : ViaNumber p protect respond sp g buf start t := by
  obtain ⟨a, b, pre, call, ans, resume, dest, room, post⟩ := h
  exact ⟨a, b, pre, call, ans, resume, dest, room, post.trans run⟩

/-- The caller protects its link and the saved magnitude and inputs.
The rest of the local frame is available for runtime argument spills. -/
def NumberSlots (protect : Word → Prop) (sp : Word) : Prop :=
  Span protect sp 8 ∧ Span protect (sp + 104) 40

/-- The allocator leaves the link, magnitude, stack header pointer and
original number in the slots the linked continuation will read. -/
theorem NumberSlots.saved {link receiver val : Word} (h : NumberSlots protect sp)
    (keep : Keeps protect (numberFrame m sp link receiver val) heap) :
    readLE heap sp 8 = link ∧ readLE heap (sp + 104) 8 = val ∧
    readLE heap (sp + 128) 8 = receiver ∧ readLE heap (sp + 136) 8 = val := by
  have a := h.2.field 0 8 (by decide)
  have b := h.2.field 24 8 (by decide)
  have c := h.2.field 32 8 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat] at a b c
  have saved := numberFrame_saved m sp link receiver val
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at saved ⊢
  rw [keep.read h.1, keep.read a, keep.read b, keep.read c]
  exact saved

end BtcLean.Impl.ISA.RV64.Execute
