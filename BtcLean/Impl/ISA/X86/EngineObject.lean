import BtcLean.Impl.ISA.X86.EngineFields
import BtcLean.Impl.ISA.X86.ErrorRuntime
import BtcLean.Impl.ISA.RV64.EngineObject

/-!
  # The x86-64 newobject contract

  The direct call pushes the return PC into the low slot of the constructor
  frame. The runtime returns through that link and respects Go's saved
  registers. It may overwrite outgoing argument space.

  Checked claims:
  * The constructor's first allocation meets the linked call preconditions.
  * The live frame above the outgoing arguments preserves every spill.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

variable {p : Permissions} {live : Word → Prop} {sp fs script len cap : Word}
  {orig m heap : Memory} {r : Nat → Word} {s : State}

/-- The Go allocation contract with the low canonical address restriction
on every readable and writable byte of the returned storage. -/
abbrev Allocated (p : Permissions) :=
  RV64.NewEngine.Allocated { p with
    readable := fun a => a.toNat < 2 ^ 47 ∧ p.readable a
    writable := fun a => a.toNat < 2 ^ 47 ∧ p.writable a
    protectedCode := fun a h w => p.protectedCode a h w.2 }

/-- The argument spills and the caller's saved words remain live across
the call. The link is consumed by the runtime return. -/
def LiveFrame (live : Word → Prop) (sp : Word) : Prop :=
  Span live (sp + 72) 224

/-- Preserving the upper part of the frame preserves all incoming
arguments and the two script headers. -/
theorem Spills.afterCall (saved : Spills orig m sp r script len cap)
    (frame : LiveFrame live sp) (keep : Keeps live m heap) :
    Spills orig heap sp r script len cap := by
  apply saved.transfer
  intro off j lo fits
  apply keep.read
  have addr : sp + 72 + BitVec.ofNat 64 (off.toNat - 72) = sp + off := by
    rw [BitVec.add_assoc]
    congr 1
    change BitVec.ofNat 64 72 + _ = _
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le lo, BitVec.ofNat_toNat]
    simp
  rw [← addr]
  exact frame.field _ j (by omega)

/-- The request gives the mapped entry a readable return word and
a type descriptor whose first word is the allocation size. -/
def ObjectCall (p : Permissions) (sp g fs link typ : Word) (desc : Array (BitVec 8))
    (n : Nat) (s : State) : Prop :=
  s.pc = btcdAMD64NewObjectBase ∧ s.regs 4 = sp ∧ s.regs 5 = sp + 192 ∧
  s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  UserSpan p.readable sp 8 ∧ readLE s.mem sp 8 = link ∧
  s.regs 0 = typ ∧ Mapped btcdAMD64NewObjectBase btcdAMD64NewObject s.mem ∧
  UserSpan p.executable btcdAMD64NewObjectBase btcdAMD64NewObject.size ∧
  Mapped typ desc s.mem ∧ UserSpan p.readable typ desc.size ∧
  readLE s.mem (s.regs 0) 8 = BitVec.ofNat 64 n

/-- A successful runtime call returns to the saved address, preserves
live bytes and provides fresh storage with arbitrary initial contents. -/
def ObjectRuntime (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (start : State) (sp g fs link typ : Word) (desc : Array (BitVec 8)) (n : Nat) : Prop :=
  ∀ s, CheckedTrace p start s → ObjectCall p sp g fs link typ desc n s →
    ∃ t, respond s = some t ∧ Next.Resumes live s t ∧ Allocated p live sp (t.regs 0) n

/-- One typed allocation joins two finite checked instruction traces. -/
def ViaObject (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp g fs link typ : Word) (desc : Array (BitVec 8)) (n : Nat) (ptr : Word)
    (start stop : State) : Prop :=
  ∃ s t, CheckedTrace p start s ∧ ObjectCall p sp g fs link typ desc n s ∧
    respond s = some t ∧ Next.Resumes live s t ∧ t.regs 0 = ptr ∧
    Allocated p live sp ptr n ∧ CheckedTrace p t stop

/-- The constructor reaches the linked newobject entry with the saved
link and the mapped descriptor of a 440-byte engine. -/
theorem Request.call (req : Request m r sp fs script len cap s)
    (callee : Mapped btcdAMD64NewObjectBase btcdAMD64NewObject m)
    (ex : UserSpan p.executable btcdAMD64NewObjectBase btcdAMD64NewObject.size)
    (safe : DisjointRead sp 296 btcdAMD64NewObjectBase btcdAMD64NewObject.size)
    (desc : Mapped btcdAMD64EngineTypeBase btcdAMD64EngineType m)
    (read : UserSpan p.readable btcdAMD64EngineTypeBase btcdAMD64EngineType.size)
    (away : DisjointRead sp 296 btcdAMD64EngineTypeBase btcdAMD64EngineType.size)
    (slot : UserSpan p.readable sp 8) (lo : r 46 = 0) (hi : r 47 = 0) :
    ObjectCall p sp (r 14) fs (btcdAMD64NewEngineBase + 261) btcdAMD64EngineTypeBase
      btcdAMD64EngineType 440 s := by
  have size := req.size desc away
  obtain ⟨pc, stack, base, thread, tls, low, high, typ, frame, link, _⟩ := req
  rw [BitVec.add_zero] at link
  exact ⟨pc, stack, base, thread, tls, low.trans lo, high.trans hi, slot, link,
    typ, frame.mapped safe callee, ex, frame.mapped away desc, read, size⟩

end BtcLean.Impl.ISA.X86.NewEngine
