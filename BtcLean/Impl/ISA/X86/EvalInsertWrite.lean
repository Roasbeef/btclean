import BtcLean.Impl.ISA.X86.EvalInsertRoom

/-!
  # The linked prevector size and marker stores

  At offset 73 the zero-length shift has returned. The size write
  precedes the load from the builder's byte reference, so the proof
  keeps the reference outside the four-byte size field.

  Checked claims:
  * The measured inline count increases by one.
  * The referenced byte is stored at the old inline end.
-/

namespace BtcLean.Impl.ISA.X86.Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data atByte script guard : Word} {s t : State} {n : Nat}

/-- The inline append changes the four-byte count and the byte at
the previous end, in that order. -/
def placed (m : Memory) (script atByte : Word) (n : Nat) : Memory :=
  storeLE 1 (storeLE 4 m (script + 28) (word n + 1))
    (script + word n) (readLE m atByte 1)

/-- The checked count update and byte store reach the guard check
without touching the stack pointer or the saved register set. -/
theorem place (code : Mapped base coreAMD64PrevectorInsert m)
    (ex : UserSpan p.executable base coreAMD64PrevectorInsert.size)
    (dst : r 5 = script) (pos : r 13 = script + word n) (ref : r 14 = atByte)
    (small : n < 28) (size : readLE m (script + 28) 4 = word n)
    (read : UserSpan p.readable (script + 28) 4)
    (write : UserSpan p.writable script 32)
    (access : UserSpan p.readable atByte 1)
    (apart : DisjointRead (script + 28) 4 atByte 1) :
    CheckedArrives p ⟨base + 73, r, f, m, fs⟩ (fun t =>
      t.pc = base + 85 ∧ t.fsBase = fs ∧ t.mem = placed m script atByte n ∧
      t.regs 4 = r 4 ∧ t.regs 15 = r 15) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [dst, zeroAdd]
  rw [size]
  refine ⟨⟨read, Spend.xSlot write (by decide)⟩, ?_⟩
  have current := code.afterStore 4 (word n + 1) (safe.storeField 28 4 (by decide))
  x86_block current
  simp only [ref, pos, zeroAdd, addZero]
  erw [apart.read_store]
  exact ⟨access, write.field n 1 (by omega), (ex.2 85 (by decide +kernel)).1,
    _, .refl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.InlineInsert
