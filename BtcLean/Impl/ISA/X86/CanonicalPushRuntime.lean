import BtcLean.Impl.ISA.LegacyBuffer
import BtcLean.Impl.ISA.X86.CanonicalPushCode
import BtcLean.Impl.ISA.X86.EngineObject

/-!
  # The runtime calls of btcd's canonicalDataPushScript on x86-64

  The function calls newobject, growslice and memmove. They are not part of the
  proof. The contracts here state each request with its linked code, and what the
  answer must provide. A contract applies only to requests that the function
  reaches. All offsets start at the lowest stack byte of the calls.

  Checked claims:
  * The linked code stays in place when a call keeps the protected bytes.
  * A new array holds no byte of a protected range.
-/

namespace BtcLean.Impl.ISA.X86.CanonicalPush

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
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

/-- The function, the three runtime functions and the two type descriptors. -/
structure Program (p : Permissions) (Q : Word → Prop) (b : Word) (m : Memory) : Prop where
  /-- The function. -/
  body : Held Q b m btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush
    (UserSpan p.executable btcdAMD64CanonicalDataPushBase btcdAMD64CanonicalDataPush.size)
  /-- The allocator. -/
  object : Held Q b m btcdAMD64NewObjectBase btcdAMD64NewObject
    (UserSpan p.executable btcdAMD64NewObjectBase btcdAMD64NewObject.size)
  /-- The type of an array of one byte. -/
  single : Held Q b m btcdAMD64TrueTypeBase btcdAMD64TrueType
    (UserSpan p.readable btcdAMD64TrueTypeBase btcdAMD64TrueType.size)
  /-- The function that makes a longer array. -/
  grow : Held Q b m btcdAMD64GrowSliceBase btcdAMD64GrowSlice
    (UserSpan p.executable btcdAMD64GrowSliceBase btcdAMD64GrowSlice.size)
  /-- The type of a byte. -/
  byte : Held Q b m btcdAMD64ByteTypeBase btcdAMD64ByteType
    (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size)
  /-- The function that copies bytes. -/
  move : Held Q b m btcdAMD64MemmoveBase btcdAMD64Memmove
    (UserSpan p.executable btcdAMD64MemmoveBase btcdAMD64Memmove.size)

/-- All symbols stay in place. -/
theorem Program.after (h : Program p Q b m) (kept : Preserved Q b 104 m heap) :
    Program p Q b heap :=
  ⟨h.body.after kept, h.object.after kept, h.single.after kept, h.grow.after kept,
    h.byte.after kept, h.move.after kept⟩

/-- A linked call from the frame of the function. -/
def Call (p : Permissions) (b g fs entry link : Word) (code : Array (BitVec 8)) (s : State) :
    Prop :=
  s.pc = entry ∧ s.regs 4 = b ∧ s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0 ∧
  UserSpan p.readable b 8 ∧ readLE s.mem b 8 = link ∧ Mapped entry code s.mem ∧
  UserSpan p.executable entry code.size

/-- The request for an array of one byte. -/
def ByteCall (p : Permissions) (b g fs : Word) (s : State) : Prop :=
  Call p b g fs btcdAMD64NewObjectBase (btcdAMD64CanonicalDataPushBase + 115) btcdAMD64NewObject s ∧
  s.regs 0 = btcdAMD64TrueTypeBase ∧ Mapped btcdAMD64TrueTypeBase btcdAMD64TrueType s.mem ∧
  UserSpan p.readable btcdAMD64TrueTypeBase btcdAMD64TrueType.size

/-- The request for an array with room for `n` more bytes. The runtime may save its
arguments in the 40 bytes above the link. -/
def GrowCall (p : Permissions) (b g fs : Word) (n : Nat) (s : State) : Prop :=
  Call p b g fs btcdAMD64GrowSliceBase (btcdAMD64CanonicalDataPushBase + 149) btcdAMD64GrowSlice s ∧
  s.regs 3 = word (n + 1) ∧ s.regs 1 = 1 ∧ s.regs 7 = word n ∧ s.regs 6 = btcdAMD64ByteTypeBase ∧
  Mapped btcdAMD64ByteTypeBase btcdAMD64ByteType s.mem ∧
  UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size ∧
  UserSpan p.readable (s.regs 0) 1 ∧ UserSpan p.writable (b + 8) 40

/-- The request to copy `n` bytes. -/
def CopyCall (p : Permissions) (b g fs src : Word) (n : Nat) (s : State) : Prop :=
  Call p b g fs btcdAMD64MemmoveBase (btcdAMD64CanonicalDataPushBase + 182) btcdAMD64Memmove s ∧
  s.regs 3 = src ∧ s.regs 1 = word n ∧ UserSpan p.readable src n ∧
  UserSpan p.writable (s.regs 0) n

/-- A new array of `n` bytes, outside the protected bytes and the stack bytes. -/
def Room (p : Permissions) (Q : Word → Prop) (b ptr : Word) (n : Nat) : Prop :=
  Storage Q (fun a => a.toNat < 2 ^ 47 ∧ p.readable a) ptr n ∧ UserSpan p.writable ptr n ∧
  DisjointRead b 104 ptr n

/-- A new array holds no byte of a protected range. -/
theorem Room.apart (h : Room p Q b base n) (safe : Span Q a k) : DisjointRead base n a k :=
  (h.1.apart safe).flip

/-- The protected bytes, and the saved words in the frame of the function. -/
def framed (Q : Word → Prop) (b : Word) : Word → Prop := withObject Q (b + 72) 32

/-- After the state `s`, the runtime answers a request to copy bytes. -/
def Copies (p : Permissions) (respond : State → Option State) (b g fs src : Word) (n : Nat)
    (s : State) : Prop :=
  ∀ u, CheckedTrace p s u → CopyCall p b g fs src n u →
    ∃ t, respond u = some t ∧ Next.Resumes (fun _ => False) u t ∧
      t.mem = LegacyBuffer.move u.mem (u.regs 0) src (word n)

/-- What the answer to the request for more room provides. The first byte is a copy
of the old byte. -/
def Grown (p : Permissions) (Q : Word → Prop) (b : Word) (n : Nat) (u t : State) : Prop :=
  Next.Resumes (framed Q b) u t ∧ t.regs 3 = word (n + 1) ∧
  Room p (framed Q b) b (t.regs 0) (n + 1) ∧ t.mem (t.regs 0) = u.mem (u.regs 0)

/-- After the state `s`, the runtime answers a request for more room, and then the
request to copy bytes. -/
def Grows (p : Permissions) (Q : Word → Prop) (respond : State → Option State)
    (b g fs src : Word) (n : Nat) (s : State) : Prop :=
  ∀ u, CheckedTrace p s u → GrowCall p b g fs n u →
    ∃ t, respond u = some t ∧ Grown p Q b n u t ∧ Copies p respond b g fs src n t

/-- After the state `s`, the runtime answers all three requests. -/
def Runtime (p : Permissions) (Q : Word → Prop) (respond : State → Option State)
    (b g fs src : Word) (n : Nat) (s : State) : Prop :=
  ∀ u, CheckedTrace p s u → ByteCall p b g fs u →
    ∃ t, respond u = some t ∧ Next.Resumes (framed Q b) u t ∧
      Room p (framed Q b) b (t.regs 0) 1 ∧ Grows p Q respond b g fs src n t

/-- A run with exactly these three answers of the runtime. -/
def Via (p : Permissions) (respond : State → Option State) (b g fs src : Word) (n : Nat)
    (s t : State) : Prop :=
  ∃ u₁ v₁ u₂ v₂ u₃ v₃, CheckedTrace p s u₁ ∧ ByteCall p b g fs u₁ ∧ respond u₁ = some v₁ ∧
    CheckedTrace p v₁ u₂ ∧ GrowCall p b g fs n u₂ ∧ respond u₂ = some v₂ ∧
    CheckedTrace p v₂ u₃ ∧ CopyCall p b g fs src n u₃ ∧ respond u₃ = some v₃ ∧
    CheckedTrace p v₃ t

variable {respond : State → Option State} {g fs src : Word} {s t u : State}

/-- The program runs before the first request. -/
theorem Via.prepend (run : CheckedTrace p s t) (via : Via p respond b g fs src n t u) :
    Via p respond b g fs src n s u := by
  obtain ⟨u₁, v₁, u₂, v₂, u₃, v₃, first, rest⟩ := via
  exact ⟨u₁, v₁, u₂, v₂, u₃, v₃, run.trans first, rest⟩

/-- The program runs after the last answer. -/
theorem Via.append (via : Via p respond b g fs src n s t) (run : CheckedTrace p t u) :
    Via p respond b g fs src n s u := by
  obtain ⟨u₁, v₁, u₂, v₂, u₃, v₃, a, b', c, d, e, f, g', h, i, last⟩ := via
  exact ⟨u₁, v₁, u₂, v₂, u₃, v₃, a, b', c, d, e, f, g', h, i, last.trans run⟩

/-- The contracts hold from every later state before the first request. -/
theorem Runtime.after (h : Runtime p Q respond b g fs src n s) (run : CheckedTrace p s t) :
    Runtime p Q respond b g fs src n t :=
  fun u more call => h u (run.trans more) call

end BtcLean.Impl.ISA.X86.CanonicalPush
