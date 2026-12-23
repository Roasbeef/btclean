import BtcLean.Impl.ISA.Spend.FullTruncatedFour
import Tests.AxiomCommand

/-!
  # Four public returns after an incomplete PUSHDATA2

  Each scriptSig declares a 10,000-byte payload. Its three-byte header
  leaves too few bytes even if the entire script reaches the limit.
  Each synthetic block supplies the transaction weight bound alone.

  Checked claims:
  * The 3,841- and 10,000-byte inputs fit the block weight limit with
    either an empty witness or a one-item witness.
  * For every flag word, both btcd constructors return error 27 and
    both Core verifiers return error 15. Each case covers a P2PKH
    output and a 10,000-byte locking script.
-/

namespace Tests.FullTruncated

open BtcLean BtcLean.Script BtcLean.Impl.ISA
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open X86.Verify.SequencePool.KeyHash (flagRegisters)

set_option warningAsError true
set_option maxRecDepth 65536

private def input (n : Nat) (fits : n + 3 ≤ 10000) : TxIn :=
  ⟨⟨0, 0⟩, ⟨⟨77 :: 16 :: 39 :: List.replicate n 0, by
    rw [List.length_cons, List.length_cons, List.length_cons, List.length_replicate]
    omega⟩⟩, 0⟩

private def output : TxOut := ⟨1, ⟨⟨[81], by decide⟩⟩⟩

private def transaction (i : TxIn) : Bool → Tx
  | false => .legacy ⟨2, ⟨[i], by change 1 < 2 ^ 64; decide⟩,
      ⟨[output], by decide⟩, 0⟩ (List.cons_ne_nil _ _)
  | true =>
    let item : SegwitInput := ⟨i, ⟨[⟨[42], by decide⟩], by decide⟩⟩
    .segwit 2 ⟨[item], by change 1 < 2 ^ 64; decide⟩ ⟨[output], by decide⟩ 0
      ⟨item, List.mem_cons_self, List.cons_ne_nil _ _⟩

private def block (tx : Tx) : BtcLean.Block :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨[tx], by change 1 < 2 ^ 64; decide⟩⟩

private def keyHash : Coin :=
  ⟨⟨2, ⟨⟨payToPubKeyHashScript (List.replicate 20 1), by decide⟩⟩⟩, ⟨1, false⟩⟩

private def full : Coin :=
  ⟨⟨2, ⟨⟨List.replicate 10000 81, by rw [List.length_replicate]; decide⟩⟩⟩, ⟨1, false⟩⟩

private def Rejected (tx : Tx) (i : TxIn) (c : Coin) (mr mx : Memory) (flags : Flags) : Prop :=
  scriptCheck flags [c] 0 tx = false ∧ ∃ rv x rc xc,
    Spend.Malformed.FourObserved mr mx flags tx 0 i c rv x rc xc ∧
    rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000 ∧
    rv.regs 10 = 0 ∧ x.regs 0 = 0 ∧ rv.regs 11 ≠ 0 ∧ x.regs 3 ≠ 0 ∧
    rv.regs 12 ≠ 0 ∧ x.regs 1 ≠ 0 ∧
    readLE rv.mem (rv.regs 12) 8 = 27 ∧ readLE x.mem (x.regs 1) 8 = 27 ∧
    rc.regs 10 = 0 ∧ xc.regs 0 = 0 ∧ (readLE rc.mem 0x4000 4).truncate 32 = 15 ∧
    (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 = 15

private def Checked (i : TxIn) (size : Nat) (witness : Bool) (weight : Nat) : Prop :=
  let tx := transaction i witness
  i.scriptSig.code.val.length = size ∧
    tx.inputWitness 0 = (if witness then [[42]] else []) ∧
    (block tx).weight = weight ∧ (block tx).WeightWithinLimit ∧
    ∀ (mr mx : Memory) (flags : Flags),
      Rejected tx i keyHash mr mx flags ∧ Rejected tx i full mr mx flags

private theorem check (n : Nat) (fits : n + 3 ≤ 10000) (witness : Bool) (weight : Nat)
    (actual : (block (transaction (input n fits) witness)).weight = weight)
    (small : weight ≤ Consensus.maxBlockWeight) :
    Checked (input n fits) (n + 3) witness weight := by
  let i := input n fits
  let tx := transaction i witness
  have ordered : 1 = tx.body.inputs.val.length := by cases witness <;> rfl
  have selected : tx.body.inputs.val[0]? = some i := by cases witness <;> rfl
  have bounded : (block tx).WeightWithinLimit := actual.le.trans small
  have size : i.scriptSig.code.val.length = n + 3 := by
    change (77 :: 16 :: 39 :: List.replicate n (0 : UInt8)).length = n + 3
    rw [List.length_cons, List.length_cons, List.length_cons, List.length_replicate]
  have bad : Token.read 77 (16 :: 39 :: List.replicate n 0) = none := by
    let body := List.replicate n (0 : UInt8)
    change (if (body.take 10000).length = 10000 then
      some (Token.mk 77 (body.take 10000), body.drop 10000) else none) = none
    have short : body.length < 10000 := by simp only [body, List.length_replicate]; omega
    rw [List.length_take, min_eq_right short.le, ite_eq_right short.ne]
  refine ⟨size, by cases witness <;> rfl, actual, bounded, ?_⟩
  intro mr mx flags
  constructor
  · obtain ⟨no, rv, x, rc, xc, run, _⟩ := Spend.Malformed.agree_keyHash_four_of_weight
      (tx := tx) (coins := [keyHash]) (coin := keyHash) (hash := List.replicate 20 1)
      mr mx flags bounded List.mem_cons_self ordered selected rfl rfl (size.le.trans fits)
      bad rfl (by rw [List.length_replicate])
    exact ⟨no, rv, x, rc, xc, run, run.readbacks⟩
  · have width : full.output.scriptPubKey.code.val.length = 10000 := by
      change (List.replicate 10000 (81 : UInt8)).length = 10000
      rw [List.length_replicate]
    obtain ⟨no, rv, x, rc, xc, run, _⟩ := Spend.Malformed.agree_four_of_weight
      (tx := tx) (coins := [full]) (coin := full) mr mx flags bounded List.mem_cons_self
      ordered selected rfl rfl (size.le.trans fits) bad width.le (by omega)
    exact ⟨no, rv, x, rc, xc, run, run.readbacks⟩

private theorem beyond : Checked (input 3838 (by decide)) 3841 false 15940 :=
  check 3838 (by decide) false 15940 (by decide +kernel) (by decide)

private theorem beyondWithWitness : Checked (input 3838 (by decide)) 3841 true 15945 :=
  check 3838 (by decide) true 15945 (by decide +kernel) (by decide)

private theorem limit : Checked (input 9997 (by decide)) 10000 false 40576 :=
  check 9997 (by decide) false 40576 (by decide +kernel) (by decide)

private theorem limitWithWitness : Checked (input 9997 (by decide)) 10000 true 40581 :=
  check 9997 (by decide) true 40581 (by decide +kernel) (by decide)

set_option linter.hashCommand false in
#assert_axioms beyond
set_option linter.hashCommand false in
#assert_axioms beyondWithWitness
set_option linter.hashCommand false in
#assert_axioms limit
set_option linter.hashCommand false in
#assert_axioms limitWithWitness

end Tests.FullTruncated
