import BtcLean.Impl.ISA.X86.ExecuteNumberStack

/-!
  # The x86-64 PushInt byte allocation

  The runtime supplies a separate byte region with no assumption on its
  contents. PushInt must write the encoded byte before reading it.

  Checked claims:
  * The first byte is readable, writable and disjoint from the
    protected objects and the PushInt frame.
  * Storing the byte preserves the original stack header.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp fs vm pair script cap main alt bp ra g buf : Word} {s t start : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat}

/-- A nine-byte nonnil region, disjoint from the protected data
and from the PushInt frame and its two argument slots. -/
def ByteStorage (p : Permissions) (protect : Word → Prop) (sp buf : Word) : Prop :=
  Storage protect (fun a => a.toNat < 2 ^ 47 ∧ p.readable a) buf 9 ∧
    UserSpan p.writable buf 9 ∧ DisjointRead buf 9 sp 192

/-- At a reachable request the allocator returns storage outside
the protected bytes and PushInt frame. It preserves the caller's
live bytes, stack pointer and goroutine.
No property of the initial bytes or of the spend result is required. -/
def NumberRuntime (p : Permissions) (protect : Word → Prop) (respond : State → Option State)
    (sp fs g : Word) (start : State) : Prop :=
  ∀ s, CheckedTrace p start s → NumberCall p sp fs g s →
    ∃ t, respond s = some t ∧ Next.Resumes protect s t ∧ ByteStorage p protect sp (t.regs 0)

/-- Two checked traces separated by the single byte allocation. -/
def ViaNumber (p : Permissions) (protect : Word → Prop) (respond : State → Option State)
    (sp fs g buf : Word) (start stop : State) : Prop :=
  ∃ s t, CheckedTrace p start s ∧ NumberCall p sp fs g s ∧
    respond s = some t ∧ Next.Resumes protect s t ∧ t.regs 0 = buf ∧
    ByteStorage p protect sp buf ∧ CheckedTrace p t stop

/-- The checked trace following makeslice can include more client code. -/
theorem ViaNumber.append (h : ViaNumber p protect respond sp fs g buf start s)
    (run : CheckedTrace p s t) : ViaNumber p protect respond sp fs g buf start t := by
  obtain ⟨a, b, pre, call, ans, resume, dest, room, post⟩ := h
  exact ⟨a, b, pre, call, ans, resume, dest, room, post.trans run⟩

/-- The byte buffer is readable and writable at its first byte. -/
theorem ByteStorage.access (h : ByteStorage p protect sp buf) :
    UserSpan p.readable buf 1 ∧ UserSpan p.writable buf 1 := by
  constructor
  · simpa [UserSpan] using h.1.2.1.field 0 1 (by decide)
  simpa [UserSpan] using h.2.1.field 0 1 (by decide)

/-- The first byte misses every protected region. -/
theorem ByteStorage.apart {a : Word} {k : Nat} (h : ByteStorage p protect sp buf)
    (region : Span protect a k) : DisjointRead buf 1 a k := by
  simpa using (h.1.apart region).flip.storeField 0 1 (by decide)

/-- The first byte also misses the whole PushInt frame and argument slots. -/
theorem ByteStorage.frame (h : ByteStorage p protect sp buf) : DisjointRead buf 1 sp 192 := by
  simpa using h.2.2.storeField 0 1 (by decide)

/-- Reading the original empty stack header after the byte store
still gives the same pointer, length and capacity. -/
theorem ByteStorage.empty (h : ByteStorage p protect sp buf)
    (engine : Span protect vm 440) (header : SliceAt m (vm + 288) main 0 1003)
    (value : Word) : SliceAt (storeLE 1 m buf value) (vm + 288) main 0 1003 := by
  have sep := h.apart engine
  simp only [SliceAt, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat,
    (sep.field 288 8 (by decide)).read_store, (sep.field 296 8 (by decide)).read_store,
    (sep.field 304 8 (by decide)).read_store] at header ⊢
  exact header

end BtcLean.Impl.ISA.X86.Execute
