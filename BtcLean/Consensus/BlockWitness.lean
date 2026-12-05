import BtcLean.Block.WitnessCommitment
import BtcLean.Consensus.Rule
/-!
  # The witness commitment rule

  `ContextualCheckBlock` calls `CheckWitnessMalleation(block,
  DeploymentActiveAfter(pindexPrev, chainman, DEPLOYMENT_SEGWIT), state)`
  (Bitcoin Core v28.0, `src/validation.cpp:4260`). SegWit is a buried
  deployment, so the flag is "the new block's height is at least
  `SegwitHeight`" (481,824 on mainnet, `ScriptFlagParams.mainnet`). The
  function (`validation.cpp:3951-3997`) is:

  ```cpp
  if (expect_witness_commitment) {
      int commitpos = GetWitnessCommitmentIndex(block);
      if (commitpos != NO_WITNESS_COMMITMENT) {
          const auto& witness_stack{block.vtx[0]->vin[0].scriptWitness.stack};
          if (witness_stack.size() != 1 || witness_stack[0].size() != 32)
              return ... "bad-witness-nonce-size";
          // hash_witness = SHA256d(BlockWitnessMerkleRoot(block) || witness_stack[0])
          if (memcmp(hash_witness.begin(),
                     &block.vtx[0]->vout[commitpos].scriptPubKey[6], 32))
              return ... "bad-witness-merkle-match";
          return true;
      }
  }
  for (const auto& tx : block.vtx)
      if (tx->HasWitness()) return ... "unexpected-witness";
  return true;
  ```

  `Block.WitnessMalleationChecked` follows that control flow. When the
  commitment is expected and the coinbase has a commitment output, the block
  must satisfy the existing `Block.witnessCommits`: the coinbase's first
  input carries one 32-byte witness item (`Tx.witnessReservedValue?`), which
  is the `bad-witness-nonce-size` check, and the recorded commitment
  (`recordedWitnessCommitment?`) is the double-SHA-256 of the witness root
  and that item, which is the `bad-witness-merkle-match` check. In every
  other case, including every block before activation whether or not it has
  a commitment-shaped output, no transaction may carry witness data. Core's
  `HasWitness` is `Tx.isSegWit`: the SegWit constructor requires some input
  witness stack to be nonempty, and the other two forms carry no witness.

  `Block.witnessCommitmentIndex` transcribes `GetWitnessCommitmentIndex`
  (`src/consensus/validation.h:164-182`), returning `-1` for
  `NO_WITNESS_COMMITMENT`, and `Block.recordedWitnessCommitment?_isSome_iff`
  proves that the coinbase records a commitment exactly when that index is
  not `-1`. The comparison of the commitment bytes uses
  `recordedWitnessCommitment?`, which reads the last commitment-shaped
  output; `Block.coreWitnessCommitment?_eq` proves that it returns the 32
  bytes Core compares, `vout[commitpos].scriptPubKey[6..38]`.
  `Block.witnessRoot` uses the spec `Merkle.root`, which
  `Impl.BitcoinCore.computeRoot_eq_root` proves equal to Core's level fold,
  with the coinbase leaf zero as in `BlockWitnessMerkleRoot`
  (`merkle.cpp:76-85`).

  Checked claims:

  * `TxOut.witnessCommitment?_isSome_iff`: an output records a commitment
    exactly when Core's byte test in `GetWitnessCommitmentIndex` accepts its
    scriptPubKey.
  * `Block.recordedWitnessCommitment?_isSome_iff`: the coinbase records a
    commitment exactly when `GetWitnessCommitmentIndex` is not `-1`.
  * `Block.coreWitnessCommitment?_eq`: the 32 bytes after the header of the
    output at that index are the recorded commitment.
  * `Block.witnessMalleationChecked_of_lt`: before activation, the rule
    holds exactly when no transaction has witness data.
  * `Block.witnessMalleationChecked_of_le_of_isSome`: at or after
    activation, with a commitment output, the rule holds exactly when the
    reserved value is one 32-byte item and the commitment matches.
  * `Block.witnessMalleationChecked_of_le_of_isNone`: at or after
    activation, without a commitment output, the rule holds exactly when no
    transaction has witness data.
  * `witnessRule_check_iff`: the rule over (height, block) accepts exactly
    the inputs satisfying `WitnessMalleationChecked`.
-/

namespace BtcLean

/-- Core's test on one coinbase output in `GetWitnessCommitmentIndex`
(`consensus/validation.h:170-176`): the scriptPubKey has at least
`MINIMUM_WITNESS_COMMITMENT` (38) bytes and opens with `OP_RETURN`, `0x24`,
`0xaa`, `0x21`, `0xa9`, `0xed`. -/
def TxOut.isCoreWitnessCommitment (o : TxOut) : Bool :=
  let s := o.scriptPubKey.code.val
  decide (38 ≤ s.length)
    && s[0]? == some 0x6a && s[1]? == some 0x24 && s[2]? == some 0xaa
    && s[3]? == some 0x21 && s[4]? == some 0xa9 && s[5]? == some 0xed

/-- The loop of `GetWitnessCommitmentIndex` (`consensus/validation.h:168-179`)
from output index `o` onward with the current `commitpos`: each matching
output overwrites `commitpos` with its index, so the last match wins. -/
def witnessCommitmentScan : Int → Nat → List TxOut → Int
  | commitpos, _, [] => commitpos
  | commitpos, o, out :: rest =>
    witnessCommitmentScan (if out.isCoreWitnessCommitment then (o : Int) else commitpos)
      (o + 1) rest

/-- Core's `GetWitnessCommitmentIndex` (`consensus/validation.h:164-182`): the
index of the coinbase's last commitment-shaped output, or `-1`
(`NO_WITNESS_COMMITMENT`) when there is none or the block has no
transactions. -/
def Block.witnessCommitmentIndex (b : Block) : Int :=
  match b.txs.val with
  | [] => -1
  | coinbase :: _ => witnessCommitmentScan (-1) 0 coinbase.body.outputs.val

/-- An output records a commitment exactly when Core's byte test in
`GetWitnessCommitmentIndex` accepts its scriptPubKey: at least 38 bytes,
opening with `6a 24 aa 21 a9 ed`. -/
theorem TxOut.witnessCommitment?_isSome_iff (o : TxOut) :
    o.witnessCommitment?.isSome ↔ o.isCoreWitnessCommitment = true := by
  unfold TxOut.witnessCommitment? TxOut.isCoreWitnessCommitment
  generalize o.scriptPubKey.code.val = s
  rcases s with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, rest⟩⟩⟩⟩⟩⟩
  all_goals simp
  split_ifs with hhead
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hhead
    simp only [Bytes.ofListExact?_isSome_iff, List.length_take, and_true]
    omega
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    tauto

/-- From a `commitpos` that is `-1` or nonnegative, the scan returns something
other than `-1` exactly when the starting `commitpos` is not `-1` or some
output matches. -/
private theorem witnessCommitmentScan_ne_iff (commitpos : Int) (o : Nat) (outs : List TxOut)
    (hpos : commitpos = -1 ∨ 0 ≤ commitpos) :
    witnessCommitmentScan commitpos o outs ≠ -1 ↔
      commitpos ≠ -1 ∨ ∃ out ∈ outs, out.isCoreWitnessCommitment = true := by
  induction outs generalizing commitpos o with
  | nil => simp [witnessCommitmentScan]
  | cons out rest ih =>
    simp only [witnessCommitmentScan, List.mem_cons, exists_eq_or_imp]
    by_cases hout : out.isCoreWitnessCommitment = true
    · simp only [hout, ite_true]
      rw [ih _ _ (Or.inr (by omega))]
      simp only [true_or, or_true, iff_true]
      left
      omega
    · simp only [hout, Bool.false_eq_true, ite_false]
      rw [ih _ _ hpos]
      simp

/-- The coinbase records a witness commitment exactly when Core's
`GetWitnessCommitmentIndex` is not `-1` (`NO_WITNESS_COMMITMENT`). -/
theorem Block.recordedWitnessCommitment?_isSome_iff (b : Block) :
    b.recordedWitnessCommitment?.isSome ↔ b.witnessCommitmentIndex ≠ -1 := by
  unfold Block.recordedWitnessCommitment? Block.witnessCommitmentIndex
  cases b.txs.val with
  | nil => simp
  | cons coinbase rest =>
    simp only [List.head?_cons, Option.bind_some, Tx.recordedWitnessCommitment?]
    rw [witnessCommitmentScan_ne_iff _ _ _ (Or.inl rfl)]
    simp [List.findSome?_isSome_iff, TxOut.witnessCommitment?_isSome_iff]

/-- Scanning a list with one more output at the end returns that output's
index when it matches, and otherwise the scan of the shorter list. -/
private theorem witnessCommitmentScan_append_singleton (commitpos : Int) (o : Nat)
    (l : List TxOut) (x : TxOut) :
    witnessCommitmentScan commitpos o (l ++ [x]) =
      if x.isCoreWitnessCommitment then ((o + l.length : Nat) : Int)
      else witnessCommitmentScan commitpos o l := by
  induction l generalizing commitpos o with
  | nil => simp [witnessCommitmentScan]
  | cons y l ih =>
    simp only [List.cons_append, witnessCommitmentScan, List.length_cons]
    rw [ih]
    split_ifs <;> first | rfl | (congr 1; omega)

/-- From a `commitpos` that is `-1` or an index below `o`, the scan returns
`-1` or an index below `o` plus the number of outputs scanned. -/
private theorem witnessCommitmentScan_bound (commitpos : Int) (o : Nat) (l : List TxOut)
    (hpos : commitpos = -1 ∨ (0 ≤ commitpos ∧ commitpos < o)) :
    witnessCommitmentScan commitpos o l = -1 ∨
      (0 ≤ witnessCommitmentScan commitpos o l
        ∧ witnessCommitmentScan commitpos o l < o + l.length) := by
  induction l generalizing commitpos o with
  | nil => simpa [witnessCommitmentScan] using hpos
  | cons y l ih =>
    simp only [witnessCommitmentScan, List.length_cons]
    have := ih (if y.isCoreWitnessCommitment then (o : Int) else commitpos) (o + 1)
      (by split_ifs <;> omega)
    omega

/-- The commitment bytes Core compares, `vout[commitpos].scriptPubKey[6..38]`
(`validation.cpp:3974`), with `commitpos` from `GetWitnessCommitmentIndex`;
`none` when that index is `-1`. -/
def Block.coreWitnessCommitment? (b : Block) : Option (Bytes 32) :=
  match b.txs.val with
  | [] => none
  | coinbase :: _ =>
    let commitpos := witnessCommitmentScan (-1) 0 coinbase.body.outputs.val
    if commitpos = -1 then none
    else coinbase.body.outputs.val[commitpos.toNat]?.bind TxOut.witnessCommitment?

/-- Over one coinbase's outputs, the bytes at the output Core's scan selects
are the bytes of the last output recording a commitment. -/
private theorem coreSelected_eq_findSome? (outs : List TxOut) :
    (let commitpos := witnessCommitmentScan (-1) 0 outs
     if commitpos = -1 then none else outs[commitpos.toNat]?.bind TxOut.witnessCommitment?)
      = outs.reverse.findSome? TxOut.witnessCommitment? := by
  induction outs using List.reverseRecOn with
  | nil => simp [witnessCommitmentScan]
  | append_singleton l x ih =>
    simp only at ih ⊢
    rw [witnessCommitmentScan_append_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.findSome?_cons]
    by_cases hx : x.isCoreWitnessCommitment = true
    · have hsome := (TxOut.witnessCommitment?_isSome_iff x).mpr hx
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
      simp [hx, hc]
    · have hnone : x.witnessCommitment? = none := by
        simpa [Option.not_isSome_iff_eq_none] using
          mt (TxOut.witnessCommitment?_isSome_iff x).mp hx
      simp only [hx, Bool.false_eq_true, ite_false, hnone]
      rw [← ih]
      rcases witnessCommitmentScan_bound (-1) 0 l (Or.inl rfl) with h | ⟨h0, hlt⟩
      · simp [h]
      · have hne : witnessCommitmentScan (-1) 0 l ≠ -1 := by omega
        simp only [hne, ite_false]
        rw [List.getElem?_append_left (by omega)]

/-- The commitment bytes Core compares, read at the index
`GetWitnessCommitmentIndex` returns, are the block's
`recordedWitnessCommitment?`. -/
theorem Block.coreWitnessCommitment?_eq (b : Block) :
    b.coreWitnessCommitment? = b.recordedWitnessCommitment? := by
  unfold Block.coreWitnessCommitment? Block.recordedWitnessCommitment?
  cases b.txs.val with
  | nil => rfl
  | cons coinbase rest =>
    simp only [List.head?_cons, Option.bind_some, Tx.recordedWitnessCommitment?]
    exact coreSelected_eq_findSome? _

/-- Core's `CheckWitnessMalleation(block, expect_witness_commitment, state)`
with `expect_witness_commitment` true exactly when `height` is at least
`segwitHeight` (`validation.cpp:3951-3997`, called at `:4260`): when the
commitment is expected and the coinbase records one, the block satisfies
`witnessCommits` (`bad-witness-nonce-size`, `bad-witness-merkle-match`);
otherwise no transaction carries witness data (`unexpected-witness`). -/
def Block.WitnessMalleationChecked (segwitHeight height : Nat) (b : Block) : Prop :=
  if segwitHeight ≤ height ∧ b.recordedWitnessCommitment?.isSome then
    b.witnessCommits
  else
    ∀ tx ∈ b.txs.val, tx.isSegWit = false

/-- Decide the witness rule. -/
instance instDecidableWitnessMalleationChecked (segwitHeight height : Nat) :
    DecidablePred (Block.WitnessMalleationChecked segwitHeight height) :=
  fun _ => by unfold Block.WitnessMalleationChecked; infer_instance

/-- Before activation the rule holds exactly when no transaction has witness
data, whether or not the coinbase has a commitment-shaped output. -/
theorem Block.witnessMalleationChecked_of_lt {segwitHeight height : Nat} (b : Block)
    (h : height < segwitHeight) :
    b.WitnessMalleationChecked segwitHeight height ↔ ∀ tx ∈ b.txs.val, tx.isSegWit = false := by
  unfold Block.WitnessMalleationChecked
  have hn : ¬ (segwitHeight ≤ height ∧ b.recordedWitnessCommitment?.isSome) := by omega
  simp only [hn, ite_false]

/-- At or after activation, when the coinbase records a commitment, the rule
holds exactly when the coinbase's first input carries one 32-byte witness
item (`bad-witness-nonce-size`) and the recorded commitment is the
double-SHA-256 of the witness root and that item (`bad-witness-merkle-match`). -/
theorem Block.witnessMalleationChecked_of_le_of_isSome {segwitHeight height : Nat} (b : Block)
    (h : segwitHeight ≤ height) (hc : b.recordedWitnessCommitment?.isSome) :
    b.WitnessMalleationChecked segwitHeight height ↔
      ∃ reserved, b.witnessReservedValue? = some reserved
        ∧ b.recordedWitnessCommitment? = some (witnessCommitment b.witnessRoot reserved) := by
  unfold Block.WitnessMalleationChecked
  simp only [h, hc, and_self, ite_true]
  rfl

/-- At or after activation, when the coinbase records no commitment, the rule
holds exactly when no transaction has witness data. -/
theorem Block.witnessMalleationChecked_of_le_of_isNone {segwitHeight height : Nat} (b : Block)
    (hc : b.recordedWitnessCommitment? = none) :
    b.WitnessMalleationChecked segwitHeight height ↔ ∀ tx ∈ b.txs.val, tx.isSegWit = false := by
  unfold Block.WitnessMalleationChecked
  simp [hc]

namespace Consensus

/-- The witness rule over (height of the new block, block), with SegWit
active from `segwitHeight`. -/
def witnessRule (segwitHeight : Nat) : Rule (Nat × Block) :=
  Rule.ofDecidable fun input => input.2.WitnessMalleationChecked segwitHeight input.1

/-- The witness rule accepts (height, block) exactly when the block passes
`CheckWitnessMalleation` with the commitment expected from `segwitHeight`. -/
theorem witnessRule_check_iff (segwitHeight height : Nat) (b : Block) :
    (witnessRule segwitHeight).check (height, b) = true ↔
      if segwitHeight ≤ height ∧ b.recordedWitnessCommitment?.isSome then
        b.witnessCommits
      else
        ∀ tx ∈ b.txs.val, tx.isSegWit = false :=
  (witnessRule segwitHeight).check_iff (height, b)

end Consensus

end BtcLean
