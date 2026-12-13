import BtcLean.Impl.ISA.RV64.EnginePair
import BtcLean.Impl.ISA.RV64.ErrorRuntime
import BtcLean.Impl.ISA.Core.Heap

/-!
  # Successful Go object allocation on RV64

  A call to newobject is an external transition at the mapped, executable
  entry. The constructor supplies a mapped type descriptor. The runtime
  supplies fresh storage and returns to the link register. The caller keeps
  the return link and the live part of its frame across the call, leaving
  its outgoing argument slots available to the runtime.

  Checked claims:
  * Fresh storage misses each live read and the constructor stack.
  * The protected frame suffices to retain every constructor argument.
  * A checked prefix reaching the first request meets the call conditions.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps)
open BtcLean.Impl.ISA.Scan (Framed)

variable {p : Permissions} {live : Word → Prop} {sp ptr base script len cap : Word}
  {n j : Nat} {m heap : Memory} {r : Nat → Word} {s t : State}

/-- A nonnil allocation has aligned readable and writable storage
outside the caller's live data and the constructor stack. -/
def Allocated (p : Permissions) (live : Word → Prop) (sp ptr : Word) (n : Nat) : Prop :=
  Storage live p.readable ptr n ∧ Span p.writable ptr n ∧ ptr.toNat % 8 = 0 ∧
  DisjointRead ptr n sp 296

/-- Writes to the returned storage cannot affect a caller-protected range. -/
theorem Allocated.apart (h : Allocated p live sp ptr n) (region : Span live base j) :
    DisjointRead ptr n base j :=
  (h.1.apart region).flip

/-- Protected reads outside the constructor frame survive writes to
a newly allocated object. -/
theorem Allocated.preserved (h : Allocated p live sp ptr n) {out : Memory}
    (prev : Core.Heap.Preserved live sp 296 m heap) (stores : Framed heap out ptr n) :
    Core.Heap.Preserved live sp 296 m out :=
  fun _ _ keep sep => (stores _ _ (h.apart keep)).trans (prev _ _ keep sep)

/-- The link and the part of the frame above the outgoing argument
slots remain live across the runtime call. -/
def LiveFrame (live : Word → Prop) (sp : Word) : Prop :=
  Span live sp 8 ∧ Span live (sp + 72) 224

/-- All saved arguments are still present after a helper respects
the live frame. The outgoing argument slots may have changed. -/
theorem Spills.afterCall (saved : Spills m sp r script len cap)
    (frame : LiveFrame live sp) (keep : Keeps live m heap) :
    Spills heap sp r script len cap := by
  apply saved.transfer
  intro off j fits used
  apply keep.read
  rcases used with link | other
  · simpa using frame.1.field off.toNat j link
  have lo : 72 ≤ off.toNat := by omega
  have addr : sp + 72 + BitVec.ofNat 64 (off.toNat - 72) = sp + off := by
    rw [BitVec.add_assoc]
    congr 1
    change BitVec.ofNat 64 72 + _ = _
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le lo, BitVec.ofNat_toNat]
    simp
  rw [← addr]
  exact frame.2.field _ j (by omega)

/-- The concrete entry, link, ABI and type descriptor of an allocation
request. The size comes from the type's leading word. -/
def ObjectCall (p : Permissions) (sp g link typ : Word) (desc : Array (BitVec 8))
    (n : Nat) (s : State) : Prop :=
  s.pc = btcdRV64NewObjectBase ∧ s.regs 1 = link ∧ s.regs 2 = sp ∧ s.regs 27 = g ∧
  s.regs 10 = typ ∧ Mapped btcdRV64NewObjectBase btcdRV64NewObject s.mem ∧
  TextAccess p btcdRV64NewObjectBase btcdRV64NewObject.size ∧ Mapped typ desc s.mem ∧
  Span p.readable typ desc.size ∧ readLE s.mem (s.regs 10) 8 = BitVec.ofNat 64 n

/-- A successful response resumes the reached caller and supplies fresh
storage. No initial contents are required. -/
def ObjectRuntime (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (start : State) (sp g link typ : Word) (desc : Array (BitVec 8)) (n : Nat) : Prop :=
  ∀ s, CheckedTrace p start s → ObjectCall p sp g link typ desc n s →
    ∃ t, respond s = some t ∧ Next.Resumes live s t ∧ Allocated p live sp (t.regs 10) n

/-- One typed allocation between two finite permission-checked paths.
The response function supplies the actual return state. -/
def ViaObject (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp g link typ : Word) (desc : Array (BitVec 8)) (n : Nat) (ptr : Word)
    (start stop : State) : Prop :=
  ∃ s t, CheckedTrace p start s ∧ ObjectCall p sp g link typ desc n s ∧
    respond s = some t ∧ Next.Resumes live s t ∧ t.regs 10 = ptr ∧
    Allocated p live sp ptr n ∧ CheckedTrace p t stop

/-- At the first linked request the installed type and code satisfy
the external call preconditions. -/
theorem Request.call (req : Request m r sp script len cap s)
    (callee : Mapped btcdRV64NewObjectBase btcdRV64NewObject m)
    (ex : TextAccess p btcdRV64NewObjectBase btcdRV64NewObject.size)
    (safe : DisjointRead sp 296 btcdRV64NewObjectBase btcdRV64NewObject.size)
    (desc : Mapped btcdRV64EngineTypeBase btcdRV64EngineType m)
    (read : Span p.readable btcdRV64EngineTypeBase btcdRV64EngineType.size)
    (away : DisjointRead sp 296 btcdRV64EngineTypeBase btcdRV64EngineType.size) :
    ObjectCall p sp (r 27) (btcdRV64NewEngineBase + 226) btcdRV64EngineTypeBase
      btcdRV64EngineType 440 s := by
  have size := req.size desc away
  obtain ⟨pc, link, stack, thread, typ, frame, _⟩ := req
  exact ⟨pc, link, stack, thread, typ, frame.mapped safe callee, ex, frame.mapped away desc,
    read, size⟩

end BtcLean.Impl.ISA.RV64.NewEngine
