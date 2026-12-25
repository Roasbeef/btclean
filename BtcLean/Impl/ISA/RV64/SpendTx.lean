import BtcLean.Impl.ISA.RV64.SpendCode

/-!
  # The transaction of the concrete memory on RV64

  The transaction has one input, which carries the unlocking script, and one
  output, which pays to the locking script.

  Checked claims:
  * The transaction reader returns this transaction.
  * Its header, tables, records and scripts are aligned inputs.
  * The assumptions of NewEngine about its arguments hold.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized count entry)
open BtcLean.Impl.ISA.Tokenizer (word record)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime

variable {unlocking locking : List UInt8} {a x : Word} {n : Nat}

/-- An input is a readable live byte outside the frame of the wrapper. -/
theorem Input.far (h : Input x) : OpCheckSig.Far access Input old x :=
  ⟨trivial, h, h.off (by decide) (by decide)⟩

/-- So is each byte of a range of inputs. -/
theorem far_span (h : Span Input a n) : Span (OpCheckSig.Far access Input old) a n :=
  h.mono fun _ => Input.far

private theorem octet {l : List UInt8} {m : Memory} (held : Mapped a (octets l) m) {i : Nat}
    (hi : i < l.length) : m (a + word i) = l[i].toBitVec := by
  rw [word, held i (by rwa [octets_size]), getElem!_pos _ _ (by rwa [octets_size])]
  simp [octets]

section

variable (one : unlocking.length ≤ 10000) (two : locking.length ≤ 10000)

include one two

/-- The words of the header. -/
theorem header {i : Nat} (hi : i < 8) : readLE (mem unlocking locking)
    (tx + BitVec.ofNat 64 (8 * i)) 8 =
      ([1, 0x40000100, 1, 1, 0x40000140, 1, 1, 0] : List Word)[i] :=
  Pinned.read_words (spend_mapped one two (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1 hi

private theorem inputs_slot : readLE (mem unlocking locking) 0x40000100 8 = 0x40000200 := by
  have held := (spend_mapped one two (unlocking := unlocking) (locking := locking)
    (t := (0x40000100, Pinned.words [0x40000200])) (by simp [spend])).1
  simpa using Pinned.read_words held (i := 0) Nat.one_pos

private theorem outputs_slot : readLE (mem unlocking locking) 0x40000140 8 = 0x40000300 := by
  have held := (spend_mapped one two (unlocking := unlocking) (locking := locking)
    (t := (0x40000140, Pinned.words [0x40000300])) (by simp [spend])).1
  simpa using Pinned.read_words held (i := 0) Nat.one_pos

/-- The words of the input record. -/
theorem input_word {i : Nat} (hi : i < 12) : readLE (mem unlocking locking)
    (0x40000200 + BitVec.ofNat 64 (8 * i)) 8 =
      ([0, 0, 0, 0, 0, 0x40010000, BitVec.ofNat 64 unlocking.length,
        BitVec.ofNat 64 unlocking.length, 0, 0, 0, 0xffffffff] : List Word)[i] :=
  Pinned.read_words (spend_mapped one two (by
    iterate 4 apply List.mem_cons_of_mem
    exact List.mem_cons_self)).1 hi

/-- The words of the output record. -/
theorem output_word {i : Nat} (hi : i < 4) : readLE (mem unlocking locking)
    (0x40000300 + BitVec.ofNat 64 (8 * i)) 8 =
      ([5000, 0x40020000, BitVec.ofNat 64 locking.length,
        BitVec.ofNat 64 locking.length] : List Word)[i] :=
  Pinned.read_words (spend_mapped one two (by
    iterate 5 apply List.mem_cons_of_mem
    exact List.mem_cons_self)).1 hi

/-- The bytes of the unlocking script. -/
theorem unlocking_byte {i : Nat} (hi : i < unlocking.length) :
    mem unlocking locking (0x40010000 + word i) = unlocking[i].toBitVec :=
  octet (spend_mapped one two (t := (0x40010000, octets unlocking)) (by simp [spend])).1 hi

/-- The bytes of the locking script. -/
theorem locking_byte {i : Nat} (hi : i < locking.length) :
    mem unlocking locking (0x40020000 + word i) = locking[i].toBitVec :=
  octet (spend_mapped one two (t := (0x40020000, octets locking)) (by simp [spend])).1 hi

private theorem ins : readLE (mem unlocking locking) (tx + 8) 8 = 0x40000100 :=
  header one two (i := 1) (by decide)

private theorem outs : readLE (mem unlocking locking) (tx + 32) 8 = 0x40000140 :=
  header one two (i := 4) (by decide)

/-- There is one input. -/
theorem count_ins : count (mem unlocking locking) (tx + 8) = 1 := by
  rw [count, show tx + 8 + 8 = tx + BitVec.ofNat 64 (8 * 2) by decide,
    header one two (by decide)]
  rfl

/-- There is one output. -/
theorem count_outs : count (mem unlocking locking) (tx + 32) = 1 := by
  rw [count, show tx + 32 + 8 = tx + BitVec.ofNat 64 (8 * 5) by decide,
    header one two (by decide)]
  rfl

/-- The input record. -/
theorem entry_in : entry (mem unlocking locking) (tx + 8) 0 = 0x40000200 := by
  rw [entry, ins one two]
  exact inputs_slot one two

/-- The output record. -/
theorem entry_out : entry (mem unlocking locking) (tx + 32) 0 = 0x40000300 := by
  rw [entry, outs one two]
  exact outputs_slot one two

private theorem size_in :
    count (mem unlocking locking) (0x40000200 + 40) = unlocking.length := by
  rw [count, show (0x40000200 + 40 + 8 : Word) = 0x40000200 + BitVec.ofNat 64 (8 * 6) by decide,
    input_word one two (by decide)]
  exact Nat.mod_eq_of_lt (by omega)

private theorem size_out : count (mem unlocking locking) (0x40000300 + 8) = locking.length := by
  rw [count, show (0x40000300 + 8 + 8 : Word) = 0x40000300 + BitVec.ofNat 64 (8 * 2) by decide,
    output_word one two (by decide)]
  exact Nat.mod_eq_of_lt (by omega)

/-- The transaction is an input. -/
theorem spans :
    Spans (OpCheckSig.Far access Input old) (mem unlocking locking) tx where
  header := far_span (high_input (by decide) (by decide))
  ins := by
    rw [ins one two, count_ins one two]
    exact far_span (high_input (by decide) (by decide))
  outs := by
    rw [outs one two, count_outs one two]
    exact far_span (high_input (by decide) (by decide))
  input j hj := by
    obtain rfl : j = 0 := by rw [count_ins one two] at hj; omega
    rw [entry_in one two]
    exact far_span (high_input (by decide) (by decide))
  output j hj := by
    obtain rfl : j = 0 := by rw [count_outs one two] at hj; omega
    rw [entry_out one two]
    exact far_span (high_input (by decide) (by decide))
  unlock j hj := by
    obtain rfl : j = 0 := by rw [count_ins one two] at hj; omega
    rw [entry_in one two, size_in one two,
      show readLE (mem unlocking locking) (0x40000200 + 40) 8 = 0x40010000 from
        input_word one two (i := 5) (by decide)]
    exact far_span (high_input (by decide) (by
      change 0x40010000 + _ ≤ 0x50000000
      omega))
  lock j hj := by
    obtain rfl : j = 0 := by rw [count_outs one two] at hj; omega
    rw [entry_out one two, size_out one two,
      show readLE (mem unlocking locking) (0x40000300 + 8) 8 = 0x40020000 from
        output_word one two (i := 1) (by decide)]
    exact far_span (high_input (by decide) (by
      change 0x40020000 + _ ≤ 0x50000000
      omega))

/-- The parts of the transaction are aligned. -/
theorem aligned : Aligned (mem unlocking locking) tx where
  header := by decide
  ins := by rw [ins one two]; decide
  outs := by rw [outs one two]; decide
  input j hj := by
    obtain rfl : j = 0 := by rw [count_ins one two] at hj; omega
    rw [entry_in one two]
    decide
  output j hj := by
    obtain rfl : j = 0 := by rw [count_outs one two] at hj; omega
    rw [entry_out one two]
    decide

/-- The unlocking script of the input. -/
theorem script_in : Spend.TxRead.script (mem unlocking locking) (0x40000200 + 40) =
    ⟨⟨unlocking, by omega⟩⟩ :=
  congrArg BtcLean.Script.mk (Subtype.ext (Spend.TxRead.readSlice
    (input_word one two (i := 5) (by decide)) (input_word one two (i := 6) (by decide))
    (Nat.lt_of_le_of_lt one (by decide))
    fun _ hj => unlocking_byte one two hj))

/-- The locking script of the output. -/
theorem script_out : Spend.TxRead.script (mem unlocking locking) (0x40000300 + 8) =
    ⟨⟨locking, by omega⟩⟩ :=
  congrArg BtcLean.Script.mk (Subtype.ext (Spend.TxRead.readSlice
    (output_word one two (i := 1) (by decide)) (output_word one two (i := 2) (by decide))
    (Nat.lt_of_le_of_lt two (by decide))
    fun _ hj => locking_byte one two hj))

/-- The decoded inputs. -/
theorem inputs_list : (Spend.TxRead.body (mem unlocking locking) tx).inputs.val =
    [Spend.TxRead.input (mem unlocking locking) 0x40000200] := by
  apply List.ext_getElem
  · exact Spend.TxRead.table_length.trans (count_ins one two)
  intro j hj other
  obtain rfl : j = 0 := by simpa using other
  exact (Spend.TxRead.table_get hj).trans (by rw [entry_in one two]; rfl)

/-- The decoded outputs. -/
theorem outputs_list : (Spend.TxRead.body (mem unlocking locking) tx).outputs.val =
    [Spend.TxRead.output (mem unlocking locking) 0x40000300] := by
  apply List.ext_getElem
  · exact Spend.TxRead.table_length.trans (count_outs one two)
  intro j hj other
  obtain rfl : j = 0 := by simpa using other
  exact (Spend.TxRead.table_get hj).trans (by rw [entry_out one two]; rfl)

/-- The input holds the unlocking script. -/
theorem input_script : (Spend.TxRead.input (mem unlocking locking) 0x40000200).scriptSig.code.val =
    unlocking := by
  rw [Spend.TxRead.input, script_in one two]

/-- The output holds the locking script. -/
theorem output_script :
    (Spend.TxRead.output (mem unlocking locking) 0x40000300).scriptPubKey.code.val = locking := by
  rw [Spend.TxRead.output, script_out one two]

/-- The capacities suffice. -/
theorem full : Spend.TxRead.Full (mem unlocking locking) tx where
  unlock j hj := by
    obtain rfl : j = 0 := by rw [count_ins one two] at hj; omega
    rw [entry_in one two, size_in one two,
      show readLE (mem unlocking locking) (0x40000200 + 56) 8 = _ from
        input_word one two (i := 7) (by decide)]
    exact (Nat.mod_eq_of_lt (by omega)).ge
  lock j hj := by
    obtain rfl : j = 0 := by rw [count_outs one two] at hj; omega
    rw [entry_out one two, size_out one two,
      show readLE (mem unlocking locking) (0x40000300 + 24) 8 = _ from
        output_word one two (i := 3) (by decide)]
    exact (Nat.mod_eq_of_lt (by omega)).ge

end

end BtcLean.Impl.ISA.RV64.Example
