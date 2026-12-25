import BtcLean.Impl.ISA.LegacyBuffer
import BtcLean.Impl.ISA.RV64.CanonicalPushCode
import BtcLean.Impl.ISA.RV64.EngineLive

/-!
# The runtime calls of btcd's canonicalDataPushScript on RV64

btcd's `canonicalDataPushScript` calls `newobject`, `growslice` and `memmove`. They are
not part of the proof. The contracts here state each request with its linked code, and
what the answer must provide. A contract applies only to requests that the function
reaches. All offsets start at the lowest stack byte of the function.

Checked claims:

* `Program.after`: the linked code stays in place when a call keeps the protected bytes.
* `Room.apart`: a new array holds no byte of a protected range.
* `Via.prepend`, `Via.append` and `Runtime.after`: more machine steps before the first
  request or after the last answer change nothing.
-/

namespace BtcLean.Impl.ISA.RV64.CanonicalPush

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64.NewEngine (withObject)
open BtcLean.Impl.ISA.Tokenizer (Storage word)

variable {p : Permissions} {Q : Word → Prop} {b base a : Word} {m heap : Memory} {n k : Nat}
  {code : Array (BitVec 8)} {access : Prop}

/-- A linked symbol in protected bytes outside the stack bytes of the function. -/
def Held (Q : Word → Prop) (b : Word) (m : Memory) (base : Word) (code : Array (BitVec 8))
    (access : Prop) : Prop :=
  Mapped base code m ∧ access ∧ Span Q base code.size ∧ DisjointRead b 104 base code.size

/-- The symbol stays in place. -/
theorem Held.after (h : Held Q b m base code access) (kept : Preserved Q b 104 m heap) :
    Held Q b heap base code access :=
  ⟨kept.mapped h.2.2.1 h.2.2.2 h.1, h.2⟩

/-- An executable symbol. -/
abbrev Text (p : Permissions) (Q : Word → Prop) (b : Word) (m : Memory) (base : Word)
    (code : Array (BitVec 8)) : Prop :=
  Held Q b m base code (TextAccess p base code.size)

/-- The function, the three runtime functions with their trampolines, and the two type
descriptors. -/
structure Program (p : Permissions) (Q : Word → Prop) (b : Word) (m : Memory) : Prop where
  /-- The function. -/
  body : Text p Q b m btcdRV64CanonicalDataPushBase btcdRV64CanonicalDataPush
  /-- The trampoline to the allocator. -/
  toObject : Text p Q b m btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline
  /-- The allocator. -/
  object : Text p Q b m btcdRV64NewObjectBase btcdRV64NewObject
  /-- The type of an array of one byte. -/
  single : Held Q b m btcdRV64TrueTypeBase btcdRV64TrueType
    (Span p.readable btcdRV64TrueTypeBase btcdRV64TrueType.size)
  /-- The trampoline to the function that makes a longer array. -/
  toGrow : Text p Q b m btcdRV64GrowSliceTrampolineBase btcdRV64GrowSliceTrampoline
  /-- The function that makes a longer array. -/
  grow : Text p Q b m btcdRV64GrowSliceBase btcdRV64GrowSlice
  /-- The type of a byte. -/
  byte : Held Q b m btcdRV64ByteTypeBase btcdRV64ByteType
    (Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size)
  /-- The trampoline to the function that copies bytes. -/
  toMove : Text p Q b m btcdRV64MemmoveTrampolineBase btcdRV64MemmoveTrampoline
  /-- The function that copies bytes. -/
  move : Text p Q b m btcdRV64MemmoveBase btcdRV64Memmove

/-- All symbols stay in place. -/
theorem Program.after (h : Program p Q b m) (kept : Preserved Q b 104 m heap) :
    Program p Q b heap :=
  ⟨h.body.after kept, h.toObject.after kept, h.object.after kept, h.single.after kept,
    h.toGrow.after kept, h.grow.after kept, h.byte.after kept, h.toMove.after kept,
    h.move.after kept⟩

/-- A linked call from the frame of the function. -/
def Call (p : Permissions) (b g entry link : Word) (code : Array (BitVec 8)) (s : State) : Prop :=
  s.pc = entry ∧ s.regs 1 = link ∧ s.regs 2 = b ∧ s.regs 27 = g ∧ Mapped entry code s.mem ∧
  TextAccess p entry code.size

/-- The request for an array of one byte. -/
def ByteCall (p : Permissions) (b g : Word) (s : State) : Prop :=
  Call p b g btcdRV64NewObjectBase (btcdRV64CanonicalDataPushBase + 112) btcdRV64NewObject s ∧
  s.regs 10 = btcdRV64TrueTypeBase ∧ Mapped btcdRV64TrueTypeBase btcdRV64TrueType s.mem ∧
  Span p.readable btcdRV64TrueTypeBase btcdRV64TrueType.size

/-- The request for an array with room for `n` more bytes. The runtime may save its
arguments in the 40 bytes above the link. -/
def GrowCall (p : Permissions) (b g : Word) (n : Nat) (s : State) : Prop :=
  Call p b g btcdRV64GrowSliceBase (btcdRV64CanonicalDataPushBase + 136) btcdRV64GrowSlice s ∧
  s.regs 11 = word (n + 1) ∧ s.regs 12 = 1 ∧ s.regs 13 = word n ∧
  s.regs 14 = btcdRV64ByteTypeBase ∧ Mapped btcdRV64ByteTypeBase btcdRV64ByteType s.mem ∧
  Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size ∧ Span p.readable (s.regs 10) 1 ∧
  Span p.writable (b + 8) 40

/-- The request to copy `n` bytes. -/
def CopyCall (p : Permissions) (b g src : Word) (n : Nat) (s : State) : Prop :=
  Call p b g btcdRV64MemmoveBase (btcdRV64CanonicalDataPushBase + 152) btcdRV64Memmove s ∧
  s.regs 11 = src ∧ s.regs 12 = word n ∧ Span p.readable src n ∧ Span p.writable (s.regs 10) n

/-- A new array of `n` bytes, outside the protected bytes and the stack bytes. -/
def Room (p : Permissions) (Q : Word → Prop) (b ptr : Word) (n : Nat) : Prop :=
  Storage Q p.readable ptr n ∧ Span p.writable ptr n ∧ DisjointRead b 104 ptr n

/-- A new array holds no byte of a protected range. -/
theorem Room.apart (h : Room p Q b base n) (safe : Span Q a k) : DisjointRead base n a k :=
  (h.1.apart safe).flip

/-- The protected bytes, and the saved words in the frame of the function. -/
def framed (Q : Word → Prop) (b : Word) : Word → Prop := withObject (withObject Q b 8) (b + 72) 32

/-- After the state `s`, the runtime answers a request to copy bytes. -/
def Copies (p : Permissions) (respond : State → Option State) (b g src : Word) (n : Nat)
    (s : State) : Prop :=
  ∀ u, CheckedTrace p s u → CopyCall p b g src n u →
    ∃ t, respond u = some t ∧ Next.Resumes (fun _ => False) u t ∧
      t.mem = LegacyBuffer.move u.mem (u.regs 10) src (word n)

/-- What the answer to the request for more room provides. The first byte is a copy
of the old byte. -/
def Grown (p : Permissions) (Q : Word → Prop) (b : Word) (n : Nat) (u t : State) : Prop :=
  Next.Resumes (framed Q b) u t ∧ t.regs 11 = word (n + 1) ∧
  Room p (framed Q b) b (t.regs 10) (n + 1) ∧ t.mem (t.regs 10) = u.mem (u.regs 10)

/-- After the state `s`, the runtime answers a request for more room, and then the
request to copy bytes. -/
def Grows (p : Permissions) (Q : Word → Prop) (respond : State → Option State)
    (b g src : Word) (n : Nat) (s : State) : Prop :=
  ∀ u, CheckedTrace p s u → GrowCall p b g n u →
    ∃ t, respond u = some t ∧ Grown p Q b n u t ∧ Copies p respond b g src n t

/-- After the state `s`, the runtime answers all three requests. -/
def Runtime (p : Permissions) (Q : Word → Prop) (respond : State → Option State)
    (b g src : Word) (n : Nat) (s : State) : Prop :=
  ∀ u, CheckedTrace p s u → ByteCall p b g u →
    ∃ t, respond u = some t ∧ Next.Resumes (framed Q b) u t ∧
      Room p (framed Q b) b (t.regs 10) 1 ∧ Grows p Q respond b g src n t

/-- A run with exactly these three answers of the runtime. -/
def Via (p : Permissions) (respond : State → Option State) (b g src : Word) (n : Nat)
    (s t : State) : Prop :=
  ∃ u₁ v₁ u₂ v₂ u₃ v₃, CheckedTrace p s u₁ ∧ ByteCall p b g u₁ ∧ respond u₁ = some v₁ ∧
    CheckedTrace p v₁ u₂ ∧ GrowCall p b g n u₂ ∧ respond u₂ = some v₂ ∧
    CheckedTrace p v₂ u₃ ∧ CopyCall p b g src n u₃ ∧ respond u₃ = some v₃ ∧ CheckedTrace p v₃ t

variable {respond : State → Option State} {g src : Word} {s t u : State}

/-- The program runs before the first request. -/
theorem Via.prepend (run : CheckedTrace p s t) (via : Via p respond b g src n t u) :
    Via p respond b g src n s u := by
  obtain ⟨u₁, v₁, u₂, v₂, u₃, v₃, first, rest⟩ := via
  exact ⟨u₁, v₁, u₂, v₂, u₃, v₃, run.trans first, rest⟩

/-- The program runs after the last answer. -/
theorem Via.append (via : Via p respond b g src n s t) (run : CheckedTrace p t u) :
    Via p respond b g src n s u := by
  obtain ⟨u₁, v₁, u₂, v₂, u₃, v₃, a, b', c, d, e, f, g', h, i, last⟩ := via
  exact ⟨u₁, v₁, u₂, v₂, u₃, v₃, a, b', c, d, e, f, g', h, i, last.trans run⟩

/-- The contracts hold from every later state before the first request. -/
theorem Runtime.after (h : Runtime p Q respond b g src n s) (run : CheckedTrace p s t) :
    Runtime p Q respond b g src n t :=
  fun u more call => h u (run.trans more) call

end BtcLean.Impl.ISA.RV64.CanonicalPush
