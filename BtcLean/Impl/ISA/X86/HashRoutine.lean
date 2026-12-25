import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.X86.GoFresh
import BtcLean.Impl.ISA.X86.GoInputs
import BtcLean.Impl.ISA.X86.GoType

/-!
  # The routines that a hash opcode calls on x86-64

  A hash opcode of btcd calls the allocator for an array and a hash function
  that returns its digest on the stack. This module says what each call does.
  The statement covers library contracts and proved routines alike.

  Checked claims:
  * After either call the opcode function goes on in its own frame.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The first `wide` bytes at `a` are the digest. -/
def HoldsDigest (a : Word) (wide : Nat) (digest : List UInt8) (m : Memory) : Prop :=
  ∀ i < wide, m (a + word i) = (digest.getD i 0).toBitVec

/-- The routine `code` returns the digest of its argument, `wide` bytes, in the
first argument slots of its caller. It uses `depth` bytes of stack and takes at
most `fee` from the heap. -/
def HashRoutine (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop) (start : Memory)
    (code : Word × Array (BitVec 8)) (wide depth fee : Nat) (hash : List UInt8 → List UInt8) :
    Prop :=
  ∀ (s : State) (bytes : List UInt8),
    GoEnter p H depth 64 code.1 code.2 I start s → s.regs 3 = word bytes.length →
    bytes.length ≤ (s.regs 1).toNat → (s.regs 1).toNat < 2 ^ 63 →
    Source p H ⟨s.regs 4, depth, 64⟩ s.mem (s.regs 0) bytes.length →
    Stored (s.regs 0) bytes s.mem → bytes.length ≤ 520 → fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ HoldsDigest (s.regs 4 + 8) wide (hash bytes) t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 56)] fee s.mem t.mem) s

/-- The allocator returns a new array of `wide` bytes for the type at `type`. -/
def ArrayRoutine (p : Permissions) (lib : Library) (H : GoHeap) (type : Word × Array (BitVec 8))
    (wide depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 16 btcdAMD64NewObjectBase btcdAMD64NewObject I start s →
    s.regs 0 = type.1 → Constant p I s.mem type → H.charge wide ≤ H.room s.mem →
    Answers lib s (GoType.Made p H wide s)

/-- The allocator contract of the Go types covers their arrays. -/
theorem GoType.Makes.array {p : Permissions} {lib : Library} {H : GoHeap} {depth : Nat}
    (makes : GoType.Makes p lib H depth) (k : GoType) :
    ArrayRoutine p lib H (k.base, k.image) k.size depth := fun I start s enter type desc room =>
  makes k I start s enter type desc.2.2 desc.1 room

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret src room : Word}
  {depth d cost fee wide : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields}
  {type code : Word × Array (BitVec 8)} {u : State} {bytes : List UInt8} {post : State → Prop}
  {hash : List UInt8 → List UInt8}

/-- A routine asks for a new array. -/
theorem Kept.array (make : ArrayRoutine p lib H type wide d)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64NewObjectBase ret sp g m u)
    (text : Linked p I start (btcdAMD64NewObjectBase, btcdAMD64NewObject)) (deep : 8 + d ≤ depth)
    (canonical : ret.toNat < 2 ^ 47) (desc : Constant p I start type) (at0 : u.regs 0 = type.1)
    (room : cost + H.charge wide ≤ H.room first) (avoid : Avoid l [(0, 8)] L.top)
    (fits : 8 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      Kept p H L sp g depth I start first l (cost + H.charge wide) t.mem →
      GoOwned p H ⟨sp, depth, L.top⟩ I (t.regs 0) wide t.mem →
      Fresh p H (t.regs 0) wide first t.mem → Served p lib post t) :
    Served p lib post u := by
  have some' : 8 ≤ depth := by omega
  have hidden := at_.hidden h.frame some'
  refine (make I start u (at_.enter h.frame text deep (by unfold Layout.top; omega) canonical) at0
    ⟨desc.1, desc.2.1, desc.now (at_.frame h.frame some')⟩ (by
      have := h.effect.grown.room
      have := hidden.grown.room
      omega)).run fun t ⟨back, lined, read, write, free, live, zero, effect⟩ => ?_
  have new : New p H (t.regs 0) wide u.mem t.mem := ⟨read, write, free, live⟩
  exact next t (at_.back back) (h.called at_ some' effect avoid fits)
    (new.owned (at_.frame h.frame some'))
    { new.before (h.effect.grown.trans hidden.grown) with
      lined := lined
      zero := zero }

/-- A routine hashes a slice. -/
theorem Kept.digest (run : HashRoutine p lib H I start code wide d fee hash)
    (h : Kept p H L sp g depth I start first l cost m) (at_ : Enters code.1 ret sp g m u)
    (text : Linked p I start code) (deep : 8 + d ≤ depth) (canonical : ret.toNat < 2 ^ 47)
    (at0 : u.regs 0 = src) (at3 : u.regs 3 = word bytes.length) (at1 : u.regs 1 = room)
    (size : bytes.length ≤ room.toNat ∧ room.toNat < 2 ^ 63) (short : bytes.length ≤ 520)
    (source : Source p H ⟨sp, depth, L.top⟩ m src bytes.length) (stored : Stored src bytes m)
    (heap : cost + fee ≤ H.room first) (avoid : Avoid l [(0, 56)] L.top) (fits : 56 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t → Kept p H L sp g depth I start first l (cost + fee) t.mem →
      HoldsDigest sp wide (hash bytes) t.mem → Served p lib post t) :
    Served p lib post u := by
  have some' : 8 ≤ depth := by omega
  have slots : 64 ≤ 8 + L.top := by unfold Layout.top; omega
  have hidden := at_.hidden h.frame some'
  refine (run u bytes (at_.enter h.frame text deep slots canonical) at3
    (by rw [at1]; exact size.1) (by rw [at1]; exact size.2)
    (by rw [at0]; exact h.passes at_ deep slots source)
    (by rw [at0]; exact h.bytes at_ some' source stored) short (by
      have := h.effect.grown.room
      have := hidden.grown.room
      omega)).bind fun t ⟨back, digest, effect⟩ => ?_
  exact next t (at_.back back) (h.called at_ some' effect avoid fits) (at_.up ▸ digest)

end BtcLean.Impl.ISA.X86
