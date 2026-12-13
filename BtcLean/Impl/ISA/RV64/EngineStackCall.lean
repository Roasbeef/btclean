import BtcLean.Impl.ISA.RV64.EngineAssign

/-!
  # The RV64 engine's requests for stack storage

  The ordinary and alternate stacks contain byte slices. At each
  makeslice entry the constructor supplies the linked type, length
  zero and a capacity. The first word of the type descriptor gives
  the element size in bytes.

  Checked claims:
  * The linked descriptor gives a 24-byte stride for each stack.
  * With MINIMALDATA off, the first call requests capacity 1003.
  * The next call requests capacity 1000.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {sp vm g link : Word}
  {r : Nat → Word} {cap : Nat}

/-- The code and type information the two makeslice calls need. -/
structure StackSetup (p : Permissions) (live : Word → Prop) (sp : Word) (m : Memory) : Prop where
  /-- The linker trampoline is executable. -/
  jump : Loaded live sp m btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline
    (TextAccess p btcdRV64MakeSliceTrampolineBase btcdRV64MakeSliceTrampoline.size)
  /-- The makeslice entry is executable. -/
  allocator : Loaded live sp m btcdRV64MakeSliceBase btcdRV64MakeSlice
    (TextAccess p btcdRV64MakeSliceBase btcdRV64MakeSlice.size)
  /-- The runtime can read the element descriptor. -/
  element : Loaded live sp m btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType
    (Span p.readable btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size)

/-- The code and descriptor remain installed across writes that
preserve the live bytes outside the constructor frame. -/
theorem StackSetup.after (h : StackSetup p live sp m) (kept : Preserved live sp 296 m heap) :
    StackSetup p live sp heap :=
  ⟨h.jump.after kept, h.allocator.after kept, h.element.after kept⟩

/-- Each mapped stack element occupies 24 bytes. -/
theorem StackSetup.size (h : StackSetup p live sp m) :
    readLE m btcdRV64ByteSliceTypeBase 8 = 24 := by
  have obs := Text.readText (by decide +kernel) h.element.1 0 8 (by decide +kernel)
  rw [BitVec.add_zero] at obs
  rw [obs]
  decide +kernel

/-- A call to the linked makeslice with zero initial length and
the given capacity in units of the mapped slice type. -/
def StackCall (p : Permissions) (sp g link : Word) (cap : Nat) (s : State) : Prop :=
  s.pc = btcdRV64MakeSliceBase ∧ s.regs 1 = link ∧ s.regs 2 = sp ∧ s.regs 27 = g ∧
  s.regs 10 = btcdRV64ByteSliceTypeBase ∧ s.regs 11 = 0 ∧ s.regs 12 = word cap ∧
  Mapped btcdRV64MakeSliceBase btcdRV64MakeSlice s.mem ∧
  TextAccess p btcdRV64MakeSliceBase btcdRV64MakeSlice.size ∧
  Mapped btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType s.mem ∧
  Span p.readable btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size ∧
  readLE s.mem (s.regs 10) 8 = 24 ∧ 24 * cap < 2 ^ 63

private theorem stackJump (h : StackSetup p live sp m)
    (back : r 1 = link) (top : r 2 = sp) (thread : r 27 = g)
    (elem : r 10 = btcdRV64ByteSliceTypeBase) (len : r 11 = 0) (size : r 12 = word cap)
    (fits : 24 * cap < 2 ^ 63) :
    CheckedArrives p ⟨btcdRV64MakeSliceTrampolineBase, r, m⟩
      (fun t => StackCall p sp g link cap t ∧ t.mem = m) := by
  have mapped := h.jump.1
  have ex := h.jump.2.1
  rv_block mapped
  have stride : readLE m (r 10) 8 = 24 := by rw [elem, h.size]
  exact ⟨_, .refl, ⟨rfl, back, top, thread, elem, len, size, h.allocator.1,
    h.allocator.2.1, h.element.1, h.element.2.1, stride, fits⟩, rfl⟩

/-- With MINIMALDATA off, the constructor reaches makeslice with
capacity 1003 and unchanged memory. -/
theorem requestMain (h : StackSetup p live sp m)
    (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (flag : DataAccess p.readable vm 4) (minimal : readLE m vm 4 &&& 256 = 0)
    (top : r 2 = sp) (thread : r 27 = g) (ptr : r 13 = vm) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1056, r, m⟩
      (fun t => StackCall p sp g (btcdRV64NewEngineBase + 1096) 1003 t ∧ t.mem = m) := by
  rv_block mapped
  rw [ptr]
  refine ⟨flag, ?_⟩
  erw [minimal]
  rw [ite_eq_left (by decide)]
  rv_block mapped
  change CheckedArrives p ⟨btcdRV64MakeSliceTrampolineBase, _, _⟩ _
  exact stackJump h rfl top thread rfl rfl rfl (by decide)

/-- The second call reaches makeslice with capacity 1000. -/
theorem requestAlt (h : StackSetup p live sp m)
    (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (top : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1142, r, m⟩
      (fun t => StackCall p sp g (btcdRV64NewEngineBase + 1160) 1000 t ∧ t.mem = m) := by
  rv_block mapped
  change CheckedArrives p ⟨btcdRV64MakeSliceTrampolineBase, _, _⟩ _
  exact stackJump h rfl top thread rfl rfl rfl (by decide)

/-- The runtime responds to a reached stack request by returning to
the link with fresh aligned storage. The old live bytes are preserved.
No assumption is made about the initial contents of the new stack. -/
def StackRuntime (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (start : State) (sp g link : Word) (cap : Nat) : Prop :=
  ∀ s, CheckedTrace p start s → StackCall p sp g link cap s →
    ∃ t, respond s = some t ∧ Next.Resumes live s t ∧
      Allocated p live sp (t.regs 10) (24 * cap)

/-- The actual request and response separate two finite traces of
the linked constructor. The result names the fresh stack storage. -/
def ViaStack (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp g link : Word) (cap : Nat) (ptr : Word) (start stop : State) : Prop :=
  ∃ s t, CheckedTrace p start s ∧ StackCall p sp g link cap s ∧
    respond s = some t ∧ Next.Resumes live s t ∧ t.regs 10 = ptr ∧
    Allocated p live sp ptr (24 * cap) ∧ CheckedTrace p t stop

end BtcLean.Impl.ISA.RV64.NewEngine
