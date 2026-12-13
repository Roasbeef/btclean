import BtcLean.Impl.ISA.X86.EngineAssign

/-!
  # The x86-64 engine's requests for stack storage

  The ordinary and alternate stacks contain byte slices. At each
  makeslice entry the constructor supplies the linked type, length
  zero and a capacity. The first word of the type descriptor gives
  the element size in bytes.

  Checked claims:
  * The linked descriptor gives a 24-byte stride for each stack.
  * With MINIMALDATA off, the first call requests capacity 1003.
  * The next call requests capacity 1000.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {sp vm g link fs : Word}
  {f : Flags} {r : Nat → Word} {cap : Nat}

/-- The code and type information the two makeslice calls need. -/
structure StackSetup (p : Permissions) (live : Word → Prop) (sp : Word) (m : Memory) : Prop where
  /-- The makeslice entry is executable. -/
  allocator : Loaded live sp m btcdAMD64MakeSliceBase btcdAMD64MakeSlice
    (UserSpan p.executable btcdAMD64MakeSliceBase btcdAMD64MakeSlice.size)
  /-- The runtime can read the element descriptor. -/
  element : Loaded live sp m btcdAMD64ByteSliceTypeBase btcdAMD64ByteSliceType
    (UserSpan p.readable btcdAMD64ByteSliceTypeBase btcdAMD64ByteSliceType.size)

/-- The code and descriptor remain installed across writes that
preserve the live bytes outside the constructor frame. -/
theorem StackSetup.after (h : StackSetup p live sp m) (kept : Preserved live sp 296 m heap) :
    StackSetup p live sp heap :=
  ⟨h.allocator.after kept, h.element.after kept⟩

/-- Each mapped stack element occupies 24 bytes. -/
theorem StackSetup.size (h : StackSetup p live sp m) :
    readLE m btcdAMD64ByteSliceTypeBase 8 = 24 := by
  have obs := Btcd.RiscV.Text.readText (by decide +kernel) h.element.1 0 8 (by decide +kernel)
  rw [BitVec.add_zero] at obs
  rw [obs]
  decide +kernel

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- A linked makeslice request supplies a zero length, a capacity
in units of byte slices and a pushed link back into NewEngine. -/
def StackCall (p : Permissions) (sp g fs link : Word) (cap : Nat) (s : State) : Prop :=
  s.pc = btcdAMD64MakeSliceBase ∧ s.regs 4 = sp ∧ s.regs 5 = sp + 192 ∧ s.regs 14 = g ∧
  s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  UserSpan p.readable sp 8 ∧ readLE s.mem sp 8 = link ∧
  s.regs 0 = btcdAMD64ByteSliceTypeBase ∧ s.regs 3 = 0 ∧ s.regs 1 = word cap ∧
  Mapped btcdAMD64MakeSliceBase btcdAMD64MakeSlice s.mem ∧
  UserSpan p.executable btcdAMD64MakeSliceBase btcdAMD64MakeSlice.size ∧
  Mapped btcdAMD64ByteSliceTypeBase btcdAMD64ByteSliceType s.mem ∧
  UserSpan p.readable btcdAMD64ByteSliceTypeBase btcdAMD64ByteSliceType.size ∧
  readLE s.mem (s.regs 0) 8 = 24 ∧ 24 * cap < 2 ^ 63

/-- Pushing the link changes only the first word of the constructor frame. -/
theorem pushed_framed (m : Memory) (sp link : Word) :
    Framed m (storeLE 8 m sp link) sp 296 :=
  fun _ _ away => DisjointRead.read_store
    (fun j hj => le_trans (by decide : 8 ≤ 296) (away j hj)) _ _

private theorem pushed {s : State} (h : StackSetup p live sp m)
    (read : UserSpan p.readable sp 8)
    (pc : s.pc = btcdAMD64MakeSliceBase) (rsp : s.regs 4 = sp)
    (bp : s.regs 5 = sp + 192) (thread : s.regs 14 = g) (segment : s.fsBase = fs)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (typ : s.regs 0 = btcdAMD64ByteSliceTypeBase) (len : s.regs 3 = 0)
    (size : s.regs 1 = word cap) (fits : 24 * cap < 2 ^ 63)
    (mem : s.mem = storeLE 8 m sp link) :
    StackCall p sp g fs link cap s ∧ s.mem = storeLE 8 m sp link := by
  have ready := h.after (Core.Heap.of_framed (pushed_framed m sp link))
  rw [← mem] at ready
  exact ⟨⟨pc, rsp, bp, thread, segment, lo, hi, read, by rw [mem]; exact Scan.read_eight ..,
    typ, len, size, ready.allocator.1, ready.allocator.2.1, ready.element.1, ready.element.2.1,
    by rw [typ]; exact ready.size, fits⟩, mem⟩

/-- With MINIMALDATA off, the constructor requests a main stack
of capacity 1003. CALL writes just the link. -/
theorem requestMain (h : StackSetup p live sp m)
    (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (read : UserSpan p.readable sp 8) (write : UserSpan p.writable sp 8)
    (top : r 4 = sp + 8) (base : r 5 = sp + 192) (thread : r 14 = g)
    (low : r 46 = 0) (high : r 47 = 0)
    (flag : UserSpan p.readable vm 4) (ptr : r 7 = vm)
    (minimal : (readLE m vm 4).getLsbD 8 = false) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1404, r, f, m, fs⟩ (fun t =>
      StackCall p sp g fs (btcdAMD64NewEngineBase + 1447) 1003 t ∧
      t.mem = storeLE 8 m sp (btcdAMD64NewEngineBase + 1447)) := by
  x86_block mapped
  simp only [zeroAdd, ptr, show vm + 0 = vm from BitVec.add_zero _]
  refine ⟨flag, ?_⟩
  rw [Next.readFour, minimal, ite_eq_left (by decide)]
  x86_block mapped
  simp only [top, BitVec.add_sub_cancel]
  refine ⟨write, ?_, _, .refl, ?_⟩
  · dsimp only
    decide
  exact pushed h read rfl rfl base thread rfl low high rfl rfl rfl (by decide) rfl

/-- The second call requests an alternate stack of capacity 1000. -/
theorem requestAlt (h : StackSetup p live sp m)
    (mapped : Mapped btcdAMD64NewEngineBase btcdAMD64NewEngine m)
    (ex : UserSpan p.executable btcdAMD64NewEngineBase btcdAMD64NewEngine.size)
    (read : UserSpan p.readable sp 8) (write : UserSpan p.writable sp 8)
    (top : r 4 = sp + 8) (base : r 5 = sp + 192) (thread : r 14 = g)
    (low : r 46 = 0) (high : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64NewEngineBase + 1512, r, f, m, fs⟩ (fun t =>
      StackCall p sp g fs (btcdAMD64NewEngineBase + 1531) 1000 t ∧
      t.mem = storeLE 8 m sp (btcdAMD64NewEngineBase + 1531)) := by
  x86_block mapped
  simp only [top, BitVec.add_sub_cancel]
  refine ⟨write, ?_, _, .refl, ?_⟩
  · dsimp only
    decide
  exact pushed h read rfl rfl base thread rfl low high rfl rfl rfl (by decide) rfl

/-- The runtime responds to a reached stack request by returning to
the link with fresh aligned storage. The old live bytes are preserved.
No assumption is made about the initial contents of the new stack. -/
def StackRuntime (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (start : State) (sp g fs link : Word) (cap : Nat) : Prop :=
  ∀ s, CheckedTrace p start s → StackCall p sp g fs link cap s →
    ∃ t, respond s = some t ∧ Next.Resumes live s t ∧
      Allocated p live sp (t.regs 0) (24 * cap)

/-- The actual request and response separate two finite traces of
the linked constructor. The result names the fresh stack storage. -/
def ViaStack (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp g fs link : Word) (cap : Nat) (ptr : Word) (start stop : State) : Prop :=
  ∃ s t, CheckedTrace p start s ∧ StackCall p sp g fs link cap s ∧
    respond s = some t ∧ Next.Resumes live s t ∧ t.regs 0 = ptr ∧
    Allocated p live sp ptr (24 * cap) ∧ CheckedTrace p t stop

end BtcLean.Impl.ISA.X86.NewEngine
