import BtcLean.Impl.ISA.RV64.GoRuntimeLinked
import BtcLean.Impl.ISA.RV64.ModelMemory

/-!
  # The linked writers and hash functions in the example memory on RV64

  The example memory holds the linked code of the wire writers, of bytes.Buffer, of
  TaggedHash and of HashB, and a table of tag hashes. So the code itself gives the
  facts that the signature hashes need.

  Checked claims:
  * The memory holds the code, the constants, the cells and the table that these
    functions read.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {c : Scene} {a : Word} {n : Nat}

/-- Find an entry of the list of symbols. -/
local macro "find_symbol" l:ident : tactic => `(tactic| (
  delta $l
  with_reducible repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

/-- Check a list entry by entry. -/
local macro "find_symbols" l:ident : tactic => `(tactic| (
  repeat refine List.forall_mem_cons.mpr ⟨by find_symbol $l, ?_⟩
  exact fun _ h => absurd h List.not_mem_nil))

private theorem linked_sub : ∀ t ∈ Runtime.linkedTexts, t ∈ code := by
  simp only [Runtime.linkedTexts, BufferGrow.texts, Wire.writerTexts, Wire.texts,
    Wire.borrowTexts, Wire.deferTexts, Wire.tagTexts, TagHash.codes, List.cons_append,
    List.nil_append]
  find_symbols code

private theorem read_sub : ∀ t ∈ Runtime.linkedConstants, t ∈ data := by
  simp only [Runtime.linkedConstants, GoType.base, GoType.image]
  find_symbols data

private theorem table_sub : ∀ t ∈ Runtime.tagTables, t ∈ data := by
  unfold Runtime.tagTables
  find_symbols data

/-- A range below the arena can be read, and it is an input. -/
private theorem Low.both (low : Low a n) :
    Span (fun x => permissions.readable x ∧ given x) a n :=
  low.held.mono fun _ h => ⟨given_readable h, h⟩

/-- The example memory holds the linked code of the writers and of the hash functions. -/
theorem linkage (l : c.Fits) : Runtime.Linkage permissions given c.start where
  texts t mem := linked l (linked_sub t mem)
  constants t mem := constant l (read_sub t mem)
  quiet := by
    refine ⟨Low.both (by unfold Low; decide), ?_⟩
    have byte (k : Nat) (lt : k < 8) : c.start (btcdRV64Barrier + BitVec.ofNat 64 k) = 0 :=
      (loaded l (seg := .field btcdRV64Barrier 0) (field_mem (by simp [fields])) k lt).trans
        (by simp [EngineWitness.Segment.field])
    have first : c.start btcdRV64Barrier = 0 := byte 0 (by decide)
    simp [readLE, first, byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]
  pool := Low.both (by unfold Low; decide)
  cell := Low.both (by unfold Low; decide)
  tags := by
    rw [word_loaded l (v := Runtime.tagTable) (field_mem (by simp [fields]))]
    exact Runtime.tag_map (fun t mem => constant l (table_sub t mem))
      (constant l (by find_symbol data))
  zero := Low.both (by unfold Low; decide)

end BtcLean.Impl.ISA.RV64.Model
