import BtcLean.Impl.ISA.X86.ModelRedeem
import BtcLean.Script.Spend.MultisigSpend

/-!
  # btcd's Execute accepts signed P2SH multisig spends on x86-64

  A P2SH multisig input pushes an empty item, the signatures and the redeem
  script. The signatures are ECDSA signatures by some of the keys, in the order of
  the keys.

  Checked claims:
  * On the example memory Execute returns nil for every such input with one to
    sixteen keys.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Script

/-- btcd's Execute accepts every P2SH multisig spend with valid signatures. -/
theorem redeem_multisig_example {flags : Script.Flags} {f : Flags} {coins : List Coin} {tx : Tx}
    {i : Nat} {input : TxIn} {coin : Coin} {keys sigs chosen : List (List UInt8)}
    (some' : 1 ≤ sigs.length) (few : keys.length ≤ 16) (short : ∀ key ∈ keys, key.length ≤ 75)
    (size : (multisigScript sigs.length keys).length ≤ 520) (bounds : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (right : coin.output.scriptPubKey.code.val =
      [0xa9, 0x14] ++ Hash160.hash160 (multisigScript sigs.length keys) ++ [0x87])
    (left : input.scriptSig.code.val =
      ([] :: sigs ++ [multisigScript sigs.length keys]).flatMap pushEncoding)
    (active : flags.p2sh = true) (bare : flags.witness = true → tx.inputWitness i = [])
    (order : chosen.Sublist keys)
    (signed : List.Forall₂ (EcdsaSigned fun hashType =>
      Sighash.legacy (multisigScript sigs.length keys) tx i hashType.toUInt32) sigs chosen)
    (apart : ∀ sig ∈ sigs, sig ∉ keys) :
    Served permissions (Services.loopLibrary arena) (PayToHash.Verdict site true)
      (arriving true tx.body i input input.scriptSig.code.val coin.output.scriptPubKey.code.val
        flags f) := by
  have count : sigs.length ≤ keys.length := signed.length_eq ▸ order.length_le
  have none' : keys ≠ [] := by
    rintro rfl
    simp only [List.length_nil] at count
    omega
  have items : ∀ item ∈ [] :: sigs ++ [multisigScript sigs.length keys], item.length ≤ 520 := by
    intro item mem
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | mem | rfl
    · simp
    · obtain ⟨n, lt, rfl⟩ := List.mem_iff_getElem.mp mem
      have := (List.forall₂_iff_get.mp signed).2 n lt (signed.length_eq ▸ lt)
      exact this.length_le.trans (by decide)
    · exact size
  have total : input.scriptSig.code.val.length ≤ 10000 := by
    have one : ∀ item ∈ [] :: sigs ++ [multisigScript sigs.length keys],
        (pushEncoding item).length ≤ 523 := fun item mem => by
      have := pushEncoding_length_le (items item mem)
      have := items item mem
      omega
    rw [left, List.length_flatMap]
    refine (List.sum_le_length_nsmul _ 523 fun n mem => ?_).trans ?_
    · obtain ⟨item, here, rfl⟩ := List.mem_map.mp mem
      exact one item here
    simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil, List.length_cons,
      List.length_append, List.length_map, List.length_nil, smul_eq_mul]
    omega
  have verdict := scriptCheck_payToScriptHashMultisig flags some' few short size ordered selected
    spent right left bare order signed apart
  refine (redeem_example (flags := flags) (f := f) bounds ordered selected spent rfl rfl total ?_ ?_
    ?_ active ?_).mono fun t done => verdict ▸ done
  · rw [left]
    simp [pushEncoding]
  · rw [left]
    exact isPushOnly_pushes _ items
  · rw [right]
    exact isPayToScriptHash_scriptHashScript (Hash160.hash160_length _)
  cases on : flags.witness
  · exact .inl rfl
  refine .inr ⟨bare on, fun redeem rest top => ?_⟩
  rw [left, eval_pushes _ [] items (by simp; omega) (by simp; omega)] at top
  simp only [List.cons_append, List.reverse_cons, List.reverse_append, List.reverse_nil,
    List.nil_append, List.append_nil, Except.ok.injEq, List.cons.injEq] at top
  rw [← top.1]
  exact witnessProgram?_multisigScript _ short none'

end BtcLean.Impl.ISA.X86.Model
