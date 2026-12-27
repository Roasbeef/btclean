import BtcLean.Impl.ISA.X86.FetchAllCalls
import BtcLean.Impl.ISA.X86.GrowCalls
import BtcLean.Impl.ISA.X86.GrowRows
import BtcLean.Impl.ISA.X86.HashJoined
import BtcLean.Impl.ISA.X86.LoopProgramCalls
import BtcLean.Impl.ISA.X86.LoopRuntime
import BtcLean.Impl.ISA.X86.SchnorrCalls
import BtcLean.Impl.ISA.X86.SigCacheTools
import BtcLean.Impl.ISA.X86.SigHashesTools
import BtcLean.Impl.ISA.X86.TagLookup
import BtcLean.Impl.ISA.X86.TreeCalls
import BtcLean.Impl.ISA.X86.WireCalls

/-!
  # The contracts of a spend for the split library on x86-64

  Checked claims:
  * If a model of the Go runtime meets a contract of a spend that is not about a hash function,
    then the split library meets it, too.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {lib : Library} {d depth fee wide : Nat}
  {type : Word × Array (BitVec 8)}

/-- memmove keeps its contract. -/
theorem Copies.joined (h : Copies p lib H) : Copies p (joined p H lib) H :=
  fun I start s e read write off =>
    (h I start s e read write off).joined (e.out (by decide)) fun t ⟨_, eq⟩ => by
      rw [eq]
      refine Changes.tame (rs := [(s.regs 0, (s.regs 1).toNat)])
        (.framed (LegacyBuffer.move_frame _ _ _ _) (.head _)) fun r one => ?_
      obtain rfl := List.mem_singleton.mp one
      exact write

/-- memclrNoHeapPointers keeps its contract. -/
theorem Clears.joined (h : Clears p lib H) : Clears p (joined p H lib) H :=
  fun I start s e write off => (h I start s e write off).joined (e.out (by decide))
    fun t r => Changes.tame r.2 fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact write

/-- memequal keeps its contract. -/
theorem Compares.joined (h : Compares p lib H) : Compares p (joined p H lib) H :=
  fun I start s a b e h1 h2 h3 h4 h5 h6 h7 =>
    (h I start s a b e h1 h2 h3 h4 h5 h6 h7).joined (e.out (by decide)) fun t r => by
      rw [r.2.1]
      exact .refl

section

variable (wall : Walled p H) (user : Canonical p)

include wall user

/-- makeslice keeps its contract. -/
theorem Slices.joined (h : Slices p lib H depth) : Slices p (joined p H lib) H depth :=
  fun k len cap I start s e h1 h2 h3 h4 h5 h6 h7 h8 =>
    (h k len cap I start s e h1 h2 h3 h4 h5 h6 h7 h8).joined (e.out (by decide))
      fun t r => r.2.2.tame wall user e (e.slots (by decide))

/-- newobject keeps its contract for the types of the program. -/
theorem GoType.Makes.joined (h : GoType.Makes p lib H depth) :
    GoType.Makes p (joined p H lib) H depth :=
  fun k I start s e h1 h2 h3 h4 => (h k I start s e h1 h2 h3 h4).joined (e.out (by decide))
    fun t r => r.2.2.2.2.2.2.2.tame wall user e (e.slots (by decide))

/-- newobject keeps its contract for the target of errors.As. -/
theorem Targets.joined (h : Targets p lib H depth) : Targets p (joined p H lib) H depth :=
  fun I start s e h1 h2 h3 h4 => (h I start s e h1 h2 h3 h4).joined (e.out (by decide))
    fun t r => r.2.2.2.2.2.2.2.tame wall user e (e.slots (by decide))

/-- newobject keeps its contract for an array. -/
theorem ArrayRoutine.joined (h : ArrayRoutine p lib H type wide depth) :
    ArrayRoutine p (joined p H lib) H type wide depth :=
  fun I start s e h1 h2 h3 => (h I start s e h1 h2 h3).joined (e.out (by decide))
    fun t r => r.2.2.2.2.2.2.2.tame wall user e (e.slots (by decide))

/-- convT keeps its contract. -/
theorem Boxes.joined (h : Boxes p lib H depth) : Boxes p (joined p H lib) H depth :=
  fun I start code ptr len s e h1 h2 h3 h4 h5 h6 =>
    (h I start code ptr len s e h1 h2 h3 h4 h5 h6).joined (e.out (by decide))
      fun t r => r.2.2.tame wall user e (e.slots (by decide))

/-- The pool of small buffers keeps its contract. -/
theorem Wire.Pool.joined (h : Wire.Pool p lib H depth) : Wire.Pool p (joined p H lib) H depth where
  recv I start s e h1 h2 own := (h.recv I start s e h1 h2 own).joined (e.out (by decide))
    fun t r => r.2.2.tame wall user e (List.forall_mem_cons.mpr ⟨own.write, e.slots (by decide)⟩)
  send I start b s e h1 h2 h3 h4 h5 h6 own :=
    (h.send I start b s e h1 h2 h3 h4 h5 h6 own).joined (e.out (by decide))
      fun t r => r.2.tame wall user e own.write (e.slots (by decide))

/-- The join of two strings keeps its contract. -/
theorem PayToHash.Concats.joined (h : PayToHash.Concats p lib H depth) :
    PayToHash.Concats p (joined p H lib) H depth :=
  fun I start s e h1 h2 h3 h4 => (h I start s e h1 h2 h3 h4).joined (e.out (by decide))
    fun t r => r.2.tame wall user e (e.slots (by decide))

/-- The join of four strings keeps its contract. -/
theorem Loop.JoinsFour.joined (h : Loop.JoinsFour p lib H depth) :
    Loop.JoinsFour p (joined p H lib) H depth :=
  fun I start s e h1 h2 h3 h4 h5 h6 => (h I start s e h1 h2 h3 h4 h5 h6).joined
    (e.out (by decide)) fun t r => r.2.tame wall user e (e.slots (by decide))

/-- growslice keeps its contract for words. -/
theorem GrowsWords.joined (h : GrowsWords p lib H depth) :
    GrowsWords p (joined p H lib) H depth :=
  fun n I start s e h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    (h n I start s e h1 h2 h3 h4 h5 h6 h7 h8 h9).joined (e.out (by decide))
      fun t ⟨_, _, _, _, _, r⟩ => r.tame wall user e (e.slots (by decide))

/-- newobject keeps its contract for the object of the signature hashes. -/
theorem SigHashes.Allocates.joined {size : Nat} (h : SigHashes.Allocates p lib H depth type size) :
    SigHashes.Allocates p (joined p H lib) H depth type size :=
  fun I start s e h1 h2 h3 h4 => (h I start s e h1 h2 h3 h4).joined (e.out (by decide))
    fun t r => r.2.2.2.2.2.2.2.tame wall user e (e.slots (by decide))

/-- growslice keeps its contract for a new array of bytes. -/
theorem GrowsBytes.joined (h : GrowsBytes p lib H depth) : GrowsBytes p (joined p H lib) H depth :=
  fun n I start s e h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    (h n I start s e h1 h2 h3 h4 h5 h6 h7 h8 h9).joined (e.out (by decide))
      fun t ⟨_, _, _, _, _, _, _, r⟩ => r.tame wall user e (e.slots (by decide))

/-- gorecover keeps its contract. -/
theorem Recovers.joined (h : Recovers p lib H depth) : Recovers p (joined p H lib) H depth :=
  fun I start s e => (h I start s e).joined (e.out (by decide))
    fun t r => r.2.2.tame wall user e nofun

/-- growslice keeps its contract for the table of a stack. -/
theorem GrowsRows.joined (h : GrowsRows p lib H depth) : GrowsRows p (joined p H lib) H depth :=
  fun n I start s e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    (h n I start s e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).joined (e.out (by decide))
      fun t ⟨_, _, _, _, _, r⟩ => r.tame wall user e (e.slots (by decide))

/-- growslice keeps its contract for the list of scripts. -/
theorem PayToHash.Grows.joined (h : PayToHash.Grows p lib H depth) :
    PayToHash.Grows p (joined p H lib) H depth :=
  fun I start s e h1 h2 h3 h4 h5 h6 h7 h8 => (h I start s e h1 h2 h3 h4 h5 h6 h7 h8).joined
    (e.out (by decide)) fun t r => r.2.2.2.2.2.2.tame wall user e (e.slots (by decide))

/-- The allocator keeps its contracts for a witness program. -/
theorem Loop.ProgramCalls.joined (h : Loop.ProgramCalls p lib H depth) :
    Loop.ProgramCalls p (joined p H lib) H depth where
  makes := h.makes.joined wall user
  bytes I start s e h1 h2 h3 h4 h5 h6 h7 :=
    (h.bytes I start s e h1 h2 h3 h4 h5 h6 h7).joined (e.out (by decide))
      fun t r => r.2.2.2.2.2.tame wall user e (e.slots (by decide))
  buffers I start s off e h1 h2 h3 h4 h5 h6 h7 h8 h9 :=
    (h.buffers I start s off e h1 h2 h3 h4 h5 h6 h7 h8 h9).joined (e.out (by decide))
      fun t r => r.2.2.2.2.2.tame wall user e
        (List.forall_mem_cons.mpr ⟨e.slot (off := 8) (by omega), fun q one => by
          obtain rfl := List.mem_singleton.mp one
          exact e.slot (by omega)⟩)
  copies I start s off e h1 h2 h3 h4 h5 h6 :=
    (h.copies I start s off e h1 h2 h3 h4 h5 h6).joined (e.out (by decide))
      fun t r => r.2.2.2.2.2.tame wall user e (e.slots (by omega))
  moves := h.moves.joined
  scripts := h.scripts.joined wall user

/-- The writers of a script and of an output keep their contracts. -/
theorem WireCalls.joined (h : WireCalls p lib H depth fee) :
    WireCalls p (joined p H lib) H depth fee where
  script I start msg input s e h1 sink h3 h4 h5 h6 h7 h8 h9 h10 :=
    (h.script I start msg input s e h1 sink h3 h4 h5 h6 h7 h8 h9 h10).joined (e.out (by decide))
      fun t r => r.2.2.2.tame wall user e
        (List.forall_mem_cons.mpr ⟨sink.write, e.slots (by decide)⟩)
  output I start msg s e h1 sink h3 h4 h5 h6 h7 h8 h9 h10 h11 :=
    (h.output I start msg s e h1 sink h3 h4 h5 h6 h7 h8 h9 h10 h11).joined (e.out (by decide))
      fun t r => r.2.2.2.tame wall user e
        (List.forall_mem_cons.mpr ⟨sink.write, e.slots (by decide)⟩)

/-- The lookup of a tag keeps its contract. -/
theorem Looks.joined (h : Looks p lib H depth) : Looks p (joined p H lib) H depth :=
  fun I start key s e h1 h2 h3 h4 h5 h6 h7 h8 =>
    (h I start key s e h1 h2 h3 h4 h5 h6 h7 h8).joined (e.out (by decide))
      fun t r => r.2.2.2.tame wall user e (e.slots (by decide))

/-- The BIP340 package keeps its contracts. -/
theorem SchnorrCalls.joined {most : Nat} (h : SchnorrCalls p lib H depth most fee) :
    SchnorrCalls p (joined p H lib) H depth most fee where
  key I start key s e h1 h2 h3 h4 := (h.key I start key s e h1 h2 h3 h4).joined
    (e.out (by decide)) fun t r => r.2.2.tame wall user e (e.slots (by decide))
  sig I start sig s e h1 h2 h3 := (h.sig I start sig s e h1 h2 h3).joined
    (e.out (by decide)) fun t r => r.2.2.tame wall user e (e.slots (by decide))
  verify I start key sig hash s e h1 h2 h3 h4 h5 h6 h7 h8 :=
    (h.verify I start key sig hash s e h1 h2 h3 h4 h5 h6 h7 h8).joined
      (e.out (by decide)) fun t r => r.2.2.tame wall user e (e.slots (by decide))

/-- The calls of the commitment check keep their contracts. -/
theorem TreeCalls.joined {most : Nat} (h : TreeCalls p lib H depth most fee) :
    TreeCalls p (joined p H lib) H depth most fee where
  make I start n s e h1 h2 h3 h4 h5 h6 := (h.make I start n s e h1 h2 h3 h4 h5 h6).joined
    (e.out (by decide)) fun t r => r.2.2.2.2.2.tame wall user e (e.slots (by decide))
  compare I start a b s e h1 h2 h3 h4 := (h.compare I start a b s e h1 h2 h3 h4).joined
    (e.out (by decide)) fun t r => r.2.2.tame wall user e nofun
  tweak I start key hash s e h1 h2 h3 h4 h5 := (h.tweak I start key hash s e h1 h2 h3 h4 h5).joined
    (e.out (by decide)) fun t r => r.2.2.tame wall user e (e.slots (by decide))

/-- The fetcher of an output keeps its contract. -/
theorem FetchAll.Fetches.joined {I : Word → Prop} {start : Memory} {most : Nat} {method obj : Word}
    {answer : OutPoint → Option TxOut}
    (h : FetchAll.Fetches p lib H I start depth fee most method obj answer)
    (no : method ∉ hashEntries) :
    FetchAll.Fetches p (joined p H lib) H I start depth fee most method obj answer :=
  fun s out e h1 h2 h3 => (h s out e h1 h2 h3).joined (e.out no)
    fun t r => r.2.2.tame wall user e (e.slots (by decide))

end

end BtcLean.Impl.ISA.X86

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {H : GoHeap} {lib : Library} {d fee : Nat} {sc M : Word}

/-- An atomic addition away from the hash functions keeps its contract. -/
theorem Atomic.joined {here : Word} (h : Atomic p lib here) (away : here ∉ hashEntries) :
    Atomic p (joined p H lib) here := fun s pc call =>
  (h s pc call).joined (pc ▸ away) fun _ r => Changes.tame r.mem fun q one => by
    obtain rfl := List.mem_singleton.mp one
    exact ⟨call.write.1, fun i lt => (call.write.2 i lt).2⟩

/-- A call of the runtime away from the hash functions keeps its contract, if its results lie in
the frame or the ranges that it changes are writable. -/
theorem Asks.joined {slots : Nat} {f : Word × Array (BitVec 8)} {args : State → Prop}
    {result : State → State → Prop} (h : Asks p lib H d fee slots f args result)
    (away : f.1 ∉ hashEntries)
    (tame : ∀ I start s t, GoEnter p H d slots f.1 f.2 I start s → result s t →
      Tame p H s.mem t.mem) : Asks p (joined p H lib) H d fee slots f args result :=
  fun I start s e a room =>
    (h I start s e a room).joined (e.out away) fun t r => tame I start s t e r.2

/-- The calls of the lock and the map keep their contracts. -/
theorem SigCache.CacheTools.joined (h : SigCache.CacheTools p lib H d fee sc M)
    (wall : Walled p H) (user : Canonical p) :
    SigCache.CacheTools p (X86.joined p H lib) H d fee sc M := by
  have one {slots k : Nat} {base : Word} {code : Array (BitVec 8)} {I start s t}
      (e : GoEnter p H d slots base code I start s)
      (r : Spares p H fee (fun sp => [(sp + 8, k)]) s t) (fits : 8 + k ≤ slots)
      (pos : 0 < slots) : Tame p H s.mem t.mem := r.tame wall user e (e.slots fits) pos
  exact {
    enter := h.enter.joined (by decide)
    leave := h.leave.joined (by decide)
    wait := h.wait.joined (by decide) fun _ _ _ _ e r => one e r (by decide) (by decide)
    wake := h.wake.joined (by decide) fun _ _ _ _ e r => one e r (by decide) (by decide)
    lock := h.lock.joined (by decide) fun _ _ _ _ e r => one e r (by decide) (by decide)
    unlock := h.unlock.joined (by decide) fun _ _ _ _ e r => one e r (by decide) (by decide)
    find := fun hash size => (h.find hash size).joined (by decide) fun _ _ _ _ e r =>
      one e r.1 (by decide) (by decide)
    next := h.next.joined (by decide) fun _ _ s _ e r =>
      r.1.tame wall user e
        (List.forall_mem_cons.mpr ⟨e.slot (off := 120) (k := 96) (by decide),
          e.slots (k := 24) (by decide)⟩) (by decide)
    delete := h.delete.joined (by decide) fun _ _ _ _ e r => one e r (by decide) (by decide)
    assign := fun hash sig key size valid => (h.assign hash sig key size valid).joined
      (by decide) fun _ _ _ _ e r => one e r.1 (by decide) (by decide)
    barrier := h.barrier.joined (by decide) fun _ _ _ _ e r => one e r (by decide) (by decide) }

end BtcLean.Impl.ISA.X86
