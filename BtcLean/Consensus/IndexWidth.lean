import BtcLean.Consensus.BlockStateless
import BtcLean.Script.Spend.SpendContext
import BtcLean.Script.Interpreter.OpcodePosition
import BtcLean.Script.Interpreter.RunStep
import BtcLean.Script.Taproot.Annex

/-!
  # The 32-bit indices of the script rule do not wrap in a valid block

  Two counters in the script rule are converted to 32 bits with
  `UInt32.ofNat`, as Core stores them in `uint32_t`: the input index in the
  BIP341 signature message (`Script/Sighash/Taproot.lean`, Core's `in_pos`)
  and the opcode position recorded by tapscript's `OP_CODESEPARATOR`
  (`Script/Interpreter/Step.lean`, Core's `opcode_pos`). `UInt32.ofNat`
  wraps at `2 ^ 32`. This module shows that the size limits the block rules
  already enforce keep both below that.

  * The input index. `CheckTransaction`, which `CheckBlock` runs on every
    transaction (`Block.AllCheckTransaction`), bounds the stripped size by
    1,000,000 bytes, and each input takes at least one byte of it
    (`Tx.inputs_length_lt_of_strippedSize`). So every input index of every
    transaction of a block passing that rule converts exactly.
  * The opcode position. `toNat_ofNat_opcodePosition` already shows the
    position stays exact for a script shorter than `2 ^ 32` bytes. Tapscript
    has no script size limit, but a tapscript is a witness element, and a
    witness element is part of the block's full serialization, so its
    length is at most the block's size, which the weight rule bounds by
    4,000,000. `Block.inputWitness_length_le_maxBlockWeight` proves that
    bound for every element of every input witness, which discharges the
    length hypothesis.
  * The script `verifyTaproot` runs. It takes the witness without its
    annex, reversed, as `control :: script :: inputs`, and runs `script`.
    `Taproot.mem_of_mem_stripAnnex` shows every element of the stripped
    witness is an element of the witness, so `script` is one
    (`Taproot.mem_of_stripAnnex_reverse_eq_cons_cons`), and the bound
    applies to the script actually run
    (`Block.toNat_ofNat_opcodePosition_of_tapscript`).
  * Every intermediate step. A tapscript `OP_CODESEPARATOR` records the
    position at the step that executes it, not at the end of the run.
    `Interpreter.RunStep` (`Script/Interpreter/RunStep.lean`) is one
    iteration of the run, and every state the run reaches from the start
    of the script with a token still to execute has a position below the
    script length, whether or not the run later succeeds.
    `Block.toNat_ofNat_opcodePosition_of_tapscript_reflTransGen_runStep`
    gives the exact conversion at every such state of the tapscript
    `verifyTaproot` runs; `Interpreter.step_codeSeparator_tapscript` shows
    that the separator executed there records exactly `UInt32.ofNat` of
    that position.

  Checked claims:
  * `Tx.CheckTransaction.toNat_ofNat_inputIndex`,
    `Block.AllCheckTransaction.toNat_ofNat_inputIndex`: under
    `CheckTransaction`, and so for every transaction of a block passing
    `checkTransactionsRule`, `UInt32.ofNat` of an input index is the index.
  * `Tx.inputWitness_length_le_encode`: an element of an input's witness is
    at most as long as the transaction's full serialization.
  * `Block.inputWitness_length_le_maxBlockWeight`: in a block within the
    weight limit, every witness element of every input is at most
    4,000,000 bytes.
  * `Block.toNat_ofNat_opcodePosition_of_inputWitness`: so the opcode
    position after a successful run of such an element as a script converts
    exactly.
  * `Taproot.mem_of_mem_stripAnnex`,
    `Taproot.mem_of_stripAnnex_reverse_eq_cons_cons`: an element of the
    witness without its annex is an element of the witness; in particular
    the script `verifyTaproot` runs is.
  * `Block.toNat_ofNat_opcodePosition_of_tapscript`: the opcode position
    after a successful run of the script `verifyTaproot` takes from an
    input's witness converts exactly.
  * `Block.toNat_ofNat_opcodePosition_of_reflTransGen_runStep`,
    `Block.toNat_ofNat_opcodePosition_of_tapscript_reflTransGen_runStep`:
    the opcode position at every step of a run of a witness element, and of
    that script, with a token still to execute converts exactly.
-/

namespace BtcLean

open Serialize Consensus

/-! ## The input index -/

/-- For a transaction passing `CheckTransaction` and an input index `i` below
its input count, `UInt32.ofNat i` is `i`. -/
theorem Tx.CheckTransaction.toNat_ofNat_inputIndex {tx : Tx} (h : tx.CheckTransaction)
    {i : Nat} (hi : i < tx.body.inputs.val.length) : (UInt32.ofNat i).toNat = i :=
  Tx.toNat_ofNat_inputIndex_of_strippedSize (Tx.strippedSize_bound_iff_core.mpr h.2.2.1) hi

/-- For a block whose every transaction passes `CheckTransaction`, a
transaction of the block, and an input index `i` below its input count,
`UInt32.ofNat i` is `i`. -/
theorem Block.AllCheckTransaction.toNat_ofNat_inputIndex {b : Block}
    (h : b.AllCheckTransaction) {tx : Tx} (htx : tx ∈ b.txs.val) {i : Nat}
    (hi : i < tx.body.inputs.val.length) : (UInt32.ofNat i).toNat = i :=
  (h tx htx).toNat_ofNat_inputIndex hi

/-! ## Witness elements -/

private theorem encode_length_le_encodeElems_length {α : Type} [Codec α] {x : α} {xs : List α}
    (hx : x ∈ xs) : (Codec.encode x).length ≤ (encodeElems xs).length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [encodeElems, List.length_append]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := ih hx; omega

private theorem encodeElems_length_le_encode_length {α : Type} [Codec α] (l : CountedList α) :
    (encodeElems l.val).length ≤ (Codec.encode l).length := by
  change (encodeElems l.val).length ≤ (encodeCountedList l).length
  simp only [encodeCountedList, List.length_append]
  omega

private theorem length_le_encode_length (element : CountedList UInt8) :
    element.val.length ≤ (Codec.encode element).length := by
  have := encodeElems_length_le_encode_length element
  rwa [Packed.encodeElems_uint8] at this

/-- An element of the witness of input `i` of `tx` is at most as long as the
transaction's full serialization. -/
theorem Tx.inputWitness_length_le_encode {tx : Tx} {i : Nat} {element : List UInt8}
    (h : element ∈ tx.inputWitness i) : element.length ≤ (Codec.encode tx).length := by
  cases tx with
  | legacy => simp [Tx.inputWitness] at h
  | empty => simp [Tx.inputWitness] at h
  | segwit version inputs outputs lockTime hw =>
    simp only [Tx.inputWitness] at h
    cases hinput : inputs.val[i]? with
    | none => simp [hinput] at h
    | some input =>
      simp only [hinput, Option.map_some, Option.getD_some, List.mem_map] at h
      obtain ⟨counted, hcounted, rfl⟩ := h
      have hmem : input ∈ inputs.val := List.mem_of_getElem? hinput
      have h1 := length_le_encode_length counted
      have h2 := encode_length_le_encodeElems_length hcounted
      have h3 := encodeElems_length_le_encode_length input.witness
      have h4 : (Codec.encode input.witness).length ≤
          (encodeElems (segwitWitnesses inputs)).length :=
        encode_length_le_encodeElems_length
          (List.mem_map.mpr ⟨input, hmem, rfl⟩ : input.witness ∈ segwitWitnesses inputs)
      change counted.val.length ≤ (encodeTx (.segwit version inputs outputs lockTime hw)).length
      simp only [encodeTx, encodeSegwitBody, List.length_append, List.length_cons]
      omega

/-- In a block whose weight is at most `MAX_BLOCK_WEIGHT`, every element of
the witness of every input of every transaction is at most
`MAX_BLOCK_WEIGHT` (4,000,000) bytes long. -/
theorem Block.inputWitness_length_le_maxBlockWeight {b : Block} (hweight : b.WeightWithinLimit)
    {tx : Tx} (htx : tx ∈ b.txs.val) {i : Nat} {element : List UInt8}
    (h : element ∈ tx.inputWitness i) : element.length ≤ maxBlockWeight := by
  have helement := Tx.inputWitness_length_le_encode h
  have htxSize : (Codec.encode tx).length ≤
      (b.txs.val.map fun tx => (Codec.encode tx).length).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨tx, htx, rfl⟩)
  have hsize := Block.size_eq b
  unfold Block.WeightWithinLimit Block.weight at hweight
  omega

/-- In a block whose weight is at most `MAX_BLOCK_WEIGHT`, a witness element
of an input of one of its transactions, run as a script to a successful
final state, leaves an opcode position that `UInt32.ofNat` converts
exactly. -/
theorem Block.toNat_ofNat_opcodePosition_of_inputWitness {b : Block}
    (hweight : b.WeightWithinLimit) {tx : Tx} (htx : tx ∈ b.txs.val) {i : Nat}
    {script : List UInt8} (hscript : script ∈ tx.inputWitness i) {flags : Script.Flags}
    {sigVersion : Script.SigVersion} {checker : Script.SignatureChecker}
    {validationWeight : Int} {stack : List (List UInt8)} {s : Script.ExecState}
    (heval : Script.evalState flags sigVersion checker validationWeight script stack = .ok s) :
    (UInt32.ofNat s.opcodePosition).toNat = s.opcodePosition := by
  have := Block.inputWitness_length_le_maxBlockWeight hweight htx hscript
  unfold maxBlockWeight at this
  exact Script.toNat_ofNat_opcodePosition heval (by omega)


/-! ## The script `verifyTaproot` runs -/

/-- An element of a witness with its annex removed is an element of the
witness. -/
theorem Script.Taproot.mem_of_mem_stripAnnex {witness : List (List UInt8)}
    {element : List UInt8} (h : element ∈ Script.Taproot.stripAnnex witness) :
    element ∈ witness := by
  unfold Script.Taproot.stripAnnex at h
  split_ifs at h
  · exact List.dropLast_subset _ h
  · exact h

/-- If the witness without its annex, reversed, is
`control :: script :: inputs` (the shape from which `verifyTaproot` takes
the tapscript it runs), then `script` is an element of the witness. -/
theorem Script.Taproot.mem_of_stripAnnex_reverse_eq_cons_cons {witness : List (List UInt8)}
    {control script : List UInt8} {inputs : List (List UInt8)}
    (h : (Script.Taproot.stripAnnex witness).reverse = control :: script :: inputs) :
    script ∈ witness := by
  apply Script.Taproot.mem_of_mem_stripAnnex
  rw [← List.mem_reverse, h]
  simp

/-- In a block whose weight is at most `MAX_BLOCK_WEIGHT`, take the witness
of an input of one of its transactions; if that witness without its annex,
reversed, is `control :: script :: inputs`, then a run of `script` to a
successful final state leaves an opcode position that `UInt32.ofNat`
converts exactly. -/
theorem Block.toNat_ofNat_opcodePosition_of_tapscript {b : Block}
    (hweight : b.WeightWithinLimit) {tx : Tx} (htx : tx ∈ b.txs.val) {i : Nat}
    {control script : List UInt8} {inputs : List (List UInt8)}
    (hwitness : (Script.Taproot.stripAnnex (tx.inputWitness i)).reverse =
      control :: script :: inputs)
    {flags : Script.Flags} {sigVersion : Script.SigVersion} {checker : Script.SignatureChecker}
    {validationWeight : Int} {stack : List (List UInt8)} {s : Script.ExecState}
    (heval : Script.evalState flags sigVersion checker validationWeight script stack = .ok s) :
    (UInt32.ofNat s.opcodePosition).toNat = s.opcodePosition :=
  Block.toNat_ofNat_opcodePosition_of_inputWitness hweight htx
    (Script.Taproot.mem_of_stripAnnex_reverse_eq_cons_cons hwitness) heval

/-! ## Every intermediate step -/

/-- In a block whose weight is at most `MAX_BLOCK_WEIGHT`, take a witness
element of an input of one of its transactions, run as a script. Every
state the run reaches from the script's start by `RunStep` steps, with a
token still to execute, has an opcode position that `UInt32.ofNat`
converts exactly. -/
theorem Block.toNat_ofNat_opcodePosition_of_reflTransGen_runStep {b : Block}
    (hweight : b.WeightWithinLimit) {tx : Tx} (htx : tx ∈ b.txs.val) {i : Nat}
    {script : List UInt8} (hscript : script ∈ tx.inputWitness i) {ctx : Script.Context}
    {stack : List (List UInt8)} {validationWeight : Int} {op : UInt8} {tail : List UInt8}
    {s : Script.ExecState}
    (hreach : Relation.ReflTransGen (Script.Interpreter.RunStep ctx)
      (script, Script.ExecState.initial stack validationWeight) (op :: tail, s)) :
    (UInt32.ofNat s.opcodePosition).toNat = s.opcodePosition := by
  have := Block.inputWitness_length_le_maxBlockWeight hweight htx hscript
  unfold maxBlockWeight at this
  exact Script.Interpreter.toNat_ofNat_opcodePosition_of_reflTransGen_runStep hreach
    (by omega)

/-- In a block whose weight is at most `MAX_BLOCK_WEIGHT`, take the witness
of an input of one of its transactions whose annex-free form, reversed, is
`control :: script :: inputs`. Every state a run of `script` reaches from
its start by `RunStep` steps, with a token still to execute, has an opcode
position that `UInt32.ofNat` converts exactly. -/
theorem Block.toNat_ofNat_opcodePosition_of_tapscript_reflTransGen_runStep {b : Block}
    (hweight : b.WeightWithinLimit) {tx : Tx} (htx : tx ∈ b.txs.val) {i : Nat}
    {control script : List UInt8} {inputs : List (List UInt8)}
    (hwitness : (Script.Taproot.stripAnnex (tx.inputWitness i)).reverse =
      control :: script :: inputs)
    {ctx : Script.Context} {stack : List (List UInt8)} {validationWeight : Int} {op : UInt8}
    {tail : List UInt8} {s : Script.ExecState}
    (hreach : Relation.ReflTransGen (Script.Interpreter.RunStep ctx)
      (script, Script.ExecState.initial stack validationWeight) (op :: tail, s)) :
    (UInt32.ofNat s.opcodePosition).toNat = s.opcodePosition :=
  Block.toNat_ofNat_opcodePosition_of_reflTransGen_runStep hweight htx
    (Script.Taproot.mem_of_stripAnnex_reverse_eq_cons_cons hwitness) hreach

end BtcLean
