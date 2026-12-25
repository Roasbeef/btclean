import BtcLean.Impl.ISA.RV64.OpCheckSigImages
import BtcLean.Impl.ISA.RV64.ScriptHashEntry
import BtcLean.Impl.ISA.RV64.ScriptHashVerifyCode
import BtcLean.Impl.ISA.RV64.SpendHeap
import BtcLean.Impl.ISA.RV64.SpendMemory
import BtcLean.Impl.ISA.Spend.BodySized
import BtcLean.Impl.ISA.Spend.SerializerSize

/-!
  # The static assumptions of a P2SH spend hold together on RV64

  The memory of `SpendMemory` and fixed addresses for the stack, the goroutine
  and the transaction meet all assumptions about code, tables, frames and
  scripts.

  Checked claims:
  * Every range of the memory is an input, and no input lies in the stack area,
    in the arena or in the records of the runtime.
  * The assumptions of NewEngine, of the opcode loop and of the handlers hold.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word record LiveTables)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime

/-- The stack pointer inside NewEngine. -/
def old : Word := 0x20100000

/-- The goroutine. Its stack guard is zero. -/
def thread : Word := 0x30000000

/-- The transaction. -/
def tx : Word := 0x40000000

/-- The fixed inputs: the image of the binary without the two cells of the
runtime, and the goroutine, the transaction and the scripts. -/
def Input (x : Word) : Prop :=
  x.toNat < 0x10000000 ∧ ¬arena.Record x ∨ 0x30000000 ≤ x.toNat ∧ x.toNat < 0x50000000

/-- What the runtime protects during NewEngine. -/
abbrev Live : Word → Prop := Execute.Around Input old

variable {unlocking locking : List UInt8} {wit : Wit} {t : Word × Array (BitVec 8)}
  {a q x : Word} {n k : Nat}

/-- The memory. The runtime has made no allocation yet. -/
def mem (unlocking locking : List UInt8) (wit : Wit) : Memory :=
  Pinned.lookup (pieces unlocking locking wit) (arena.settle (fun _ => 0) 0)

/-- The addresses of the records. -/
theorem record_cells (mine : arena.Record x) :
    0xa61bf0 ≤ x.toNat ∧ x.toNat < 0xa61bf8 ∨ 0xa61fd0 ≤ x.toNat ∧ x.toNat < 0xa61fd8 ∨
      0x10000000 ≤ x.toNat ∧ x.toNat < 0x10000100 := by
  have one : arena.first.toNat = 0xa61bf0 := by decide
  have two : arena.last.toNat = 0xa61fd0 := by decide
  have three : arena.slot.toNat = 0x10000000 := by decide
  have four : arena.cache.toNat = 0x10000010 := by decide
  have five : arena.table.toNat = 0x10000030 := by decide
  unfold GoBump.Record at mine
  omega

/-- A range below the runtime that misses both cells. -/
def Low (a n : Nat) : Prop :=
  (a + n ≤ 0xa61bf0 ∨ 0xa61bf8 ≤ a) ∧ (a + n ≤ 0xa61fd0 ∨ 0xa61fd8 ≤ a) ∧ a + n ≤ 0x10000000

instance : Decidable (Low k n) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem Low.input (h : Low a.toNat n) : Span Input a n := by
  unfold Low at h
  refine ⟨by omega, fun i hi => .inl ?_⟩
  have at_ := Pinned.place (by omega : a.toNat + n ≤ 2 ^ 64) hi
  refine ⟨by omega, fun mine => ?_⟩
  have := record_cells mine
  omega

/-- A range above the stack. -/
theorem high_input (lo : 0x30000000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x50000000) :
    Span Input a n := by
  refine ⟨by omega, fun i lt => .inr ?_⟩
  have at_ := Pinned.place (by omega : a.toNat + n ≤ 2 ^ 64) lt
  omega

private theorem linked_low : ∀ b ∈ Pinned.sizes linked, Low b.1 b.2 := by
  decide +kernel

private theorem spend_high (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)
    (mem : t ∈ spend unlocking locking wit) :
    0x30000000 ≤ t.1.toNat ∧ t.1.toNat + t.2.size ≤ 0x50000000 := by
  simp only [spend, List.mem_cons, List.not_mem_nil, or_false] at mem
  have := wit.sigShort
  have := wit.keyShort
  have := wit.scriptShort
  have := wit.full
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Pinned.words_size, octets_size, List.length_cons, List.length_nil,
      BitVec.reduceToNat] <;> omega

/-- Every range holds inputs. -/
theorem piece_input (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)
    (mem : t ∈ pieces unlocking locking wit) : Span Input t.1 t.2.size := by
  rcases List.mem_append.mp mem with low | high
  · exact (linked_low _ (List.mem_map_of_mem low)).input
  rcases List.mem_cons.mp high with rfl | high
  · rw [opcodes_size]
    exact Low.input (by decide)
  have := spend_high one two high
  exact high_input this.1 this.2

/-- The memory holds every range. -/
theorem piece_mapped (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)
    (at_ : t ∈ pieces unlocking locking wit) : Mapped t.1 t.2 (mem unlocking locking wit) :=
  Pinned.mapped (separate one) at_ (piece_input one two at_).1

/-- The memory agrees with the image of the double hash. -/
theorem mem_pinned : mem unlocking locking wit = Digest.pinned (Pinned.lookup
    (code ++ data ++ (btcdRV64OpcodesBase, opcodeBytes) :: spend unlocking locking wit)
    (arena.settle (fun _ => 0) 0)) := by
  rw [mem, pieces, linked, List.append_assoc, List.append_assoc, Digest.pinned,
    Pinned.lookup_append]

/-- No input lies in the stack area. -/
theorem Input.off (h : Input x) (lo : 0x20000000 ≤ q.toNat) (hi : q.toNat + k ≤ 0x30000000) :
    k ≤ (x - q).toNat := by
  have := x.isLt
  rw [BitVec.toNat_sub]
  rcases h with ⟨low, -⟩ | high <;> omega

/-- So a range of inputs misses each frame. -/
theorem off_frame (h : Span Input a n) (lo : 0x20000000 ≤ q.toNat)
    (hi : q.toNat + k ≤ 0x30000000) : DisjointRead q k a n :=
  fun i lt => (h.2 i lt).off lo hi

/-- No input lies in the arena. -/
theorem off_arena (h : Input x) (inside : Within q k) : k ≤ (x - q).toNat := by
  have := x.isLt
  unfold Within at inside
  rw [BitVec.toNat_sub]
  rcases h with ⟨low, -⟩ | high <;> omega

/-- The inputs are in use and are no records. -/
theorem Input.user (h : Input x) : ¬arena.Record x := fun mine => by
  rcases h with ⟨-, no⟩ | high
  · exact no mine
  have := record_cells mine
  omega

end BtcLean.Impl.ISA.RV64.Example
