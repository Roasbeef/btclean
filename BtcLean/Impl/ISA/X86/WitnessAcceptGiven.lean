import BtcLean.Impl.ISA.LoopSaved
import BtcLean.Impl.ISA.X86.PayToHashFar
import BtcLean.Impl.ISA.X86.WitnessAcceptTake

/-!
  # The inputs of verifyWitnessProgram for a later version on x86-64

  Checked claims:
  * `Later.kept`: the inputs hold in every later memory of the function.
  * `Later.single`: the main stack passes the test for a true item.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.ISA.Loop (Rows)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine)

/-- The inputs of the function for a program of `size` bytes and of the version `n`, which
starts no script. The item `x` is the only one on the main stack. -/
structure Later (p : Permissions) (I : Word → Prop) (m : Memory) (main data flags mark : Word)
    (size n : Nat) (x : Item) : Prop where
  /-- The version is not zero. The program has a Go length. -/
  small : (n ≠ 0 ∧ n < 2 ^ 63) ∧ size < 2 ^ 63
  /-- The mark for P2SH. -/
  marked : mark = 0 ∨ mark = 1
  /-- No flag forbids unknown programs. -/
  allowed : flags &&& 8192 = 0
  /-- This is not a Taproot spend. -/
  quiet : n = 1 → size = 32 → mark = 0 → flags &&& 65536 = 0
  /-- There is a program. -/
  program : data ≠ 0 ∧ Span (Seen p I) data size
  /-- The row of the main stack. -/
  rows : Rows m main [x]
  /-- The item. -/
  item : x.At p I m
  /-- It is one byte, neither zero nor the negative zero. -/
  one : ∃ b, x.bytes = [b] ∧ b ≠ 0 ∧ b ≠ 0x80

variable {p : Permissions} {H : GoHeap} {sp g vm main data flags mark : Word}
  {depth cost size n : Nat} {I : Word → Prop} {start m heap : Memory} {x : Item}
  {l E : Fields} {a : StackArea}

/-- The function changes no input. -/
theorem Later.kept (L : Later p I m main data flags mark size n x)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I m vm main E)
    (h : Kept p H layout sp g depth I start m l cost heap) (same : ∀ x, I x → m x = start x) :
    Later p I heap main data flags mark size n x :=
  { L with
    rows := Rows.copied L.rows fun k lt y mem => by
      have lt : k < 1 := lt
      have own : Source p H ⟨sp, depth, layout.top⟩ m (main + word (24 * k)) 24 :=
        PayToHash.part_source (.owned e.table) (24 * k) 24 (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact h.load own 0 8 (by decide)
      · exact h.load own 8 8 (by decide)
      · exact h.load own 16 8 (by decide)
    item := ⟨L.item.1, fun i lt => by
      have mine := (L.item.1.2 i lt).2
      exact ((h.frame.same _ mine).trans (same _ mine).symm).trans (L.item.2.1 i lt),
      L.item.2.2⟩ }

/-- The item as the test of the main stack needs it. -/
theorem Later.single (L : Later p I m main data flags mark size n x) (user : Canonical p)
    (e : Engine p H a I m vm main E) : ∃ byte, Single p m main x.ptr byte := by
  obtain ⟨b, bytes, some_, positive⟩ := L.one
  have row := L.rows.1
  rw [show StackPush.slot main ([] : List Item).length = main by
    simp [StackPush.slot, word]] at row
  have span := bytes ▸ L.item.1
  have byte := L.item.2.1 0 (by simp [bytes])
  rw [show x.ptr + word 0 = x.ptr from BitVec.add_zero _] at byte
  refine ⟨b.toBitVec, ?_, ⟨by simpa using row.1, ?_⟩, user.read (span.mono fun _ s => s.1),
    ?_, ?_, ?_⟩
  · have := user.read (e.table.read.field 0 16 (by decide))
    rwa [show main + BitVec.ofNat 64 0 = main from BitVec.add_zero _] at this
  · simpa [bytes, word] using row.2.1
  · rw [readByte, byte]
    simp [bytes]
  · exact fun zero => some_ (UInt8.toBitVec_inj.mp zero)
  · exact fun same => positive (UInt8.toBitVec_inj.mp same)

end BtcLean.Impl.ISA.X86.WitnessStart
