import BtcLean.Impl.ISA.GoGift
import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.LibraryPatch
import BtcLean.Impl.ISA.X86.HashReplied

/-!
  # A model of the Go runtime next to the hash functions on x86-64

  The spend theorems take one library that answers every call of btcd. This module splits it.
  The hash functions get the replies that their linked code gives, and the model of the Go
  runtime answers all other calls. A call of the runtime is legal only if every reply spares the
  memory that the program cannot write.

  Checked claims:
  * If the runtime meets a contract, and the contract allows only writes to writable memory and to
    the records of the heap, then the combined library meets the contract, too.
  * An effect with writable ranges is a write of this kind.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Only writable bytes and records of the runtime change. -/
def Tame (p : Permissions) (H : GoHeap) (m out : Memory) : Prop :=
  ∀ x, ¬p.writable x → ¬H.records x → out x = m x

/-- The calls of `lib` whose replies spare the other bytes. -/
def tamed (p : Permissions) (H : GoHeap) (lib : Library) : Library where
  ready s := lib.ready s ∧ ∀ t, lib.reply s t → Tame p H s.mem t.mem
  reply := lib.reply

/-- The contracts of the hash functions together with the other calls of `lib`. -/
def joined (p : Permissions) (H : GoHeap) (lib : Library) : Library :=
  Library.patch HashEntry (hashing p H) (tamed p H lib)

/-- The bytes that the program cannot write are in use, and they lie outside the stack. The heap
and the stack are writable. -/
def Walled (p : Permissions) (H : GoHeap) : Prop :=
  ∀ m x, ¬p.writable x → ¬H.records x → H.live m x ∧ (x.toNat < H.floor ∨ 2 ^ 47 ≤ x.toNat)

variable {p : Permissions} {H : GoHeap} {lib : Library} {C : GoAssert} {a : StackArea}
  {s : State} {result : State → Prop} {m heap : Memory} {I : Word → Prop} {start : Memory}
  {rs : List (Word × Nat)} {g o : Word} {n k off cost : Nat} {x : Word}

/-- A call of the runtime keeps its contract. -/
theorem Answers.joined (h : Answers lib s result) (out : s.pc ∉ hashEntries)
    (tame : ∀ t, result t → Tame p H s.mem t.mem) : Answers (joined p H lib) s result :=
  ⟨.inr ⟨out, h.1, fun t reply => tame t (h.2.2 t reply)⟩,
    h.2.1.imp fun _ reply => ⟨fun one => absurd one out, fun _ => reply⟩,
    fun t both => h.2.2 t (both.2 out)⟩

/-- Every legal call of a hash function has a legal reply. -/
def Hashed (p : Permissions) (H : GoHeap) : Prop :=
  ∀ s, HashAsked p H s → ∃ t, HashReplied p H s t

/-- A legal call of a hash function gets the replies of its code. -/
theorem HashAsked.joined (h : HashAsked p H s) (all : Hashed p H)
    (next : ∀ t, HashReplied p H s t → result t) : Answers (joined p H lib) s result :=
  ⟨.inl ⟨h.entry, h⟩, (all s h).imp fun _ reply => ⟨fun _ => reply, fun no => absurd h.entry no⟩,
    fun t both => next t (both.1 h.entry)⟩

/-- Memory that does not change is spared. -/
theorem Tame.refl : Tame p H m m := fun _ _ _ => rfl

/-- A byte that cannot be written lies outside every writable range. -/
theorem outside_writable (own : ∀ r ∈ rs, Span p.writable r.1 r.2) (no : ¬p.writable x) :
    Outside rs x := fun r mem => by
  by_contra! inside
  have bad := (own r mem).2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact no bad

/-- Writes to writable ranges spare the other bytes. -/
theorem Changes.tame (h : Changes rs m heap) (own : ∀ r ∈ rs, Span p.writable r.1 r.2) :
    Tame p H m heap := fun x no _ => h x (outside_writable own no)

/-- A byte that cannot be written is safe. -/
theorem Walled.safe (wall : Walled p H) (user : Canonical p) (f : GoFrame p H a g I start m)
    (pos : 0 < a.top) (no : ¬p.writable x) (mine : ¬H.records x) : H.Safe a.sp m x := by
  obtain ⟨live, low⟩ := wall m x no mine
  have base := user _ (.inr (.inl ((f.held.base f.held.write).2 0 pos)))
  rw [show a.sp + BitVec.ofNat 64 0 = a.sp from BitVec.add_zero _] at base
  exact ⟨live, mine, low.imp_right fun high => by omega⟩

variable {depth top : Nat} {base : Word} {code : Array (BitVec 8)}

/-- The call is not one of a hash function. -/
theorem GoEnter.out (e : GoEnter p H depth top base code I start s)
    (no : base ∉ hashEntries) : s.pc ∉ hashEntries := by rwa [e.run.pc]

/-- The argument slots of a call can be written. -/
theorem GoEnter.slot (e : GoEnter p H depth top base code I start s) (fits : off + k ≤ top) :
    Span p.writable (s.regs 4 + word off) k := e.frame.held.high e.frame.held.write fits

/-- The usual range of argument slots. -/
theorem GoEnter.slots (e : GoEnter p H depth top base code I start s) (fits : 8 + k ≤ top) :
    ∀ r ∈ [(s.regs 4 + 8, k)], Span p.writable r.1 r.2 := fun r one => by
  obtain rfl := List.mem_singleton.mp one
  exact e.slot (off := 8) fits

end BtcLean.Impl.ISA.X86

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open X86 (Canonical GoEnter Tame Walled outside_writable)

variable {p : Permissions} {H : GoHeap} {C : GoAssert} {s : X86.State} {heap start : Memory}
  {I : Word → Prop} {rs : List (Word × Nat)} {o base : Word} {n cost depth top : Nat}
  {code : Array (BitVec 8)}

/-- An effect with writable ranges spares the other bytes. -/
theorem GoEffect.tame (h : GoEffect p C H (s.regs 4) rs cost s.mem heap) (wall : Walled p H)
    (user : Canonical p) (e : GoEnter p H depth top base code I start s)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) (pos : 0 < top := by omega) :
    Tame p H s.mem heap := fun x no mine =>
  h.kept x (wall.safe user e.frame pos no mine) (outside_writable own no)

/-- So does the gift of an object. -/
theorem GoGift.tame (h : GoGift p C H (s.regs 4) o n rs cost s.mem heap) (wall : Walled p H)
    (user : Canonical p) (e : GoEnter p H depth top base code I start s)
    (given : Span p.writable o n) (own : ∀ r ∈ rs, Span p.writable r.1 r.2)
    (pos : 0 < top := by omega) : Tame p H s.mem heap := fun x no mine =>
  h.kept x (wall.safe user e.frame pos no mine)
    (outside_writable (rs := [(o, n)]) (fun r one => by
      obtain rfl := List.mem_singleton.mp one
      exact given) no _ (.head _)) (outside_writable own no)

end BtcLean.Impl.ISA
