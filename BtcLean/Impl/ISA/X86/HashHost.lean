import BtcLean.Impl.ISA.LibraryPatch
import BtcLean.Impl.ISA.RV64.WideLooser
import BtcLean.Impl.ISA.X86.HashAsked
import BtcLean.Impl.ISA.X86.HashGrows
import BtcLean.Impl.ISA.X86.Wide.Access

/-!
  # What btcd's hash functions need from the Go runtime on x86-64

  The hash functions ask the runtime for one slice. Apart from that they need the runtime to
  leave their code, their constants, the thread base and the direction flag alone.

  Checked claims:
  * A runtime that answers no call of the hash functions itself still meets these conditions.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Wide (writes)

/-- The library is a runtime for the goroutine `g`. The program may write the bytes that `p`
admits. The runtime also writes its records, and `q` admits both. -/
structure HashHost (p q : Permissions) (H : GoHeap) (g : Word) (lib : Library) : Prop where
  /-- All addresses are canonical. -/
  user : Canonical p
  /-- The program has fewer rights. -/
  loose : p.Looser q
  /-- The records are what the runtime writes and the program does not. -/
  grants : ∀ x, writes q x ↔ p.writable x ∨ H.records x
  /-- The view of the heap knows that hash functions mark the goroutine. -/
  marks : H.marks
  /-- Only one goroutine runs hash functions. -/
  routine : ∀ g', H.routine g' → g' = g
  /-- The records lie below the stack. -/
  low : ∀ x, H.records x → x.toNat < H.floor
  /-- The runtime gives a slice for a hash. -/
  grows : GrowsHash p lib H
  /-- A reply changes only writable bytes and records. -/
  kept : ∀ s t, lib.ready s → lib.reply s t →
    ∀ x, ¬p.writable x → ¬H.records x → t.mem x = s.mem x
  /-- A reply has the thread base and the direction flag of the call. -/
  still : ∀ s t, lib.ready s → lib.reply s t → t.fsBase = s.fsBase ∧ t.regs 48 = s.regs 48

/-- The calls of the hash functions can be left out. -/
theorem HashHost.only {p q : Permissions} {H : GoHeap} {g : Word} {lib : Library}
    (h : HashHost p q H g lib) : HashHost p q H g (lib.only fun s => ¬HashEntry s) :=
  { h with
    grows := fun s pc zero size cap type room =>
      have ⟨ready, reply, all⟩ := h.grows s pc zero size cap type room
      ⟨⟨ready, by change s.pc ∉ hashEntries; rw [pc]; decide⟩, reply, all⟩
    kept := fun s t ready => h.kept s t ready.1
    still := fun s t ready => h.still s t ready.1 }

end BtcLean.Impl.ISA.X86
