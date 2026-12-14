import BtcLean.Impl.ISA.X86.EngineResponder
import BtcLean.Impl.ISA.RV64.EngineResponderPositive

/-!
  # Canonical user memory for the AMD64 btcd witness

  The data, stack and heap addresses are shared with the RV64 replay.
  The executable region moves to the AMD64 linked text, and every
  user access needs a low canonical address.

  Checked claims:
  * All four constructor allocations have canonical readable and
    writable storage, separate from the prior allocations.
  * Live data, engine and script array miss the nested parser frames.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (roots)
open BtcLean.Impl.ISA.RV64.EngineWitness
  (old live Before initial outside separate window)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 16384

/-- The linked AMD64 text lies in the four MiB above 0x400000.
Writable memory is reserved for the stack and heap. -/
def permissions : Permissions where
  executable x := 0x400000 ≤ x.toNat ∧ x.toNat < 0x800000
  readable := RV64.EngineWitness.permissions.readable
  writable := RV64.EngineWitness.permissions.writable
  protectedCode := by
    intro x text store
    simp only [RV64.EngineWitness.permissions] at store
    omega

variable {a : Word} {n : Nat} {keep : Word → Prop}

/-- Every readable fixture byte is a canonical user address. -/
theorem readUser (h : Span RV64.EngineWitness.permissions.readable a n) :
    UserSpan permissions.readable a n :=
  h.mono fun _ seen => ⟨lt_of_lt_of_le seen (by decide : 0x4070000 ≤ 2 ^ 47), seen⟩

/-- Every writable fixture byte is a canonical user address. -/
theorem writeUser (h : Span RV64.EngineWitness.permissions.writable a n) :
    UserSpan permissions.writable a n := by
  apply h.mono
  intro x seen
  refine ⟨?_, seen⟩
  simp only [RV64.EngineWitness.permissions] at seen
  omega

/-- Reads below the end of the fixture have user permissions. -/
theorem readable (fit : a.toNat + n ≤ 0x4070000) : UserSpan permissions.readable a n :=
  readUser (RV64.EngineWitness.readable fit)

/-- The reserved stack accepts canonical user writes. -/
theorem writable (lo : 0x7000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x9000) :
    UserSpan permissions.writable a n :=
  writeUser (RV64.EngineWitness.writable lo hi)

/-- A fresh window remains a valid allocation under AMD64 permissions. -/
theorem allocate {i : Nat} (h : Before keep i) (hi : i ≤ 6) (fit : n ≤ 0x10000) :
    Allocated permissions keep old (window i) n := by
  obtain ⟨⟨nz, read, fresh⟩, write, align, sep⟩ := h.allocate hi fit
  exact ⟨⟨nz, readUser read, fresh⟩, writeUser write, align, sep⟩

variable {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

/-- Each object response resumes at the stacked link and preserves
all preceding live bytes. -/
theorem objects : Objects permissions live respond old fs r f m := by
  constructor
  · intro s _ call
    exact ⟨_, engineReply call, resumes _ _ _, allocate initial (by decide) (by decide)⟩
  · intro vm t via s _ call
    rw [enginePtr via]
    exact ⟨_, pairReply call, resumes _ _ _,
      allocate (initial.add (by decide) (by decide)) (by decide) (by decide)⟩

/-- The stack requests receive disjoint storage outside both objects. -/
theorem stackAllocations : StackAllocations permissions live respond old fs r f m := by
  intro vm pair u path
  obtain ⟨rfl, rfl⟩ := pairPtrs path
  have room : Before (roots live (window 0) (window 1)) 2 :=
    (initial.add (by decide) (by decide)).add (by decide) (by decide)
  constructor
  · intro s _ call
    exact ⟨_, mainReply call, resumes _ _ _, allocate room (by decide) (by decide)⟩
  · intro main v via s _ call
    rw [mainPtr via]
    exact ⟨_, altReply call, resumes _ _ _,
      allocate (room.add (by decide) (by decide)) (by decide) (by decide)⟩

/-- The engine and header pair returned by the responder avoid both
the constructor and the parser stack, including the pushed link. -/
theorem apart : ∀ vm pair t, ViaPair permissions live respond old fs vm pair r f m t →
    Clear old vm 440 ∧ Clear old pair 48 := by
  intro vm pair t h
  obtain ⟨rfl, rfl⟩ := pairPtrs h
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals exact separate (by decide) (by decide) (by decide)

/-- Every live span outside the constructor frame misses the nested
parser frame and the link slot for the tokenizer call. -/
theorem stackClear : StackClear live old := by
  intro a n held sep
  exact ⟨sep, outside (by decide) (by decide) held sep,
    outside (by decide) (by decide) held sep⟩

end BtcLean.Impl.ISA.X86.EngineWitness
