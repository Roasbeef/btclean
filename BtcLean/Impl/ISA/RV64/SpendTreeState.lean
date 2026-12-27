import BtcLean.Impl.ISA.RV64.SpendKeyBase
import BtcLean.Impl.ISA.RV64.SpendKeyFetched
import BtcLean.Impl.ISA.RV64.SpendTree
import BtcLean.Impl.ISA.RV64.TreePathFetched

/-!
  # A concrete state for a Taproot script path on RV64

  The theorem about the script path in btcd assumes much about the code, the
  memory, the stack and the Go runtime. If two assumptions contradicted each
  other, the theorem would say nothing. The memory of the key spend also has a
  place for a script and a control block of at most 520 bytes.

  Checked claims:
  * The concrete state meets all assumptions about NewEngine and Execute, for
    each output key, script and control block of these sizes.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.WitnessKeyPath
open BtcLean.Impl.ISA.RV64.WitnessTree
open BtcLean.Script.Taproot (annex? stripAnnex)

set_option maxRecDepth 32768

variable {key control script : List UInt8} {flags : Script.Flags}

/-- The heap has enough room for a script path. -/
theorem tree_room (short : control.length ≤ 520) :
    arena.strict.charge 9 + arena.strict.charge 24 + treeCost arena.strict toll 600 control ≤
      0x7f0000 := by
  have few : (control.length - 33) / 32 ≤ 15 := by omega
  unfold treeCost earlyCost checkCost
  generalize (control.length - 33) / 32 = n at few
  interval_cases n <;> decide +kernel

/-- The two items of the witness. -/
private theorem parts (plain : annex? [script, control] = none) :
    (stripAnnex (keyItems script (some control))).reverse = [control, script] := by
  change (stripAnnex [script, control]).reverse = _
  rw [stripAnnex, plain]
  rfl

/-- Both items lie in the memory. -/
private theorem item (wit : Wit) (outs : List TxOut) {j : Nat}
    {l : List UInt8} (short : l.length ≤ 520) (first : 3 * j + 2 < 9)
    (ptr : readLE (keyMem key outs wit) (0x40000400 + BitVec.ofNat 64 (8 * (3 * j))) 8 =
      0x40001000 + word (0x1000 * j))
    (len : readLE (keyMem key outs wit) (0x40000400 + BitVec.ofNat 64 (8 * (3 * j + 1))) 8 =
      word l.length)
    (cap : readLE (keyMem key outs wit) (0x40000400 + BitVec.ofNat 64 (8 * (3 * j + 2))) 8 =
      word l.length)
    (bytes : ∀ i (hi : i < l.length),
      keyMem key outs wit (0x40001000 + word (0x1000 * j) + word i) = l[i].toBitVec) :
    SliceAt (fun x => access.readable x ∧ Input x) (keyMem key outs wit)
        (0x40000400 + word (24 * j)) l ∧
      (readLE (keyMem key outs wit) (0x40000400 + word (24 * j) + 16) 8).toNat < 2 ^ 63 := by
  have shift (k : Nat) : (0x40000400 : Word) + word (24 * j) + word (8 * k) =
      0x40000400 + BitVec.ofNat 64 (8 * (3 * j + k)) := by
    rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
    congr 2
    omega
  have ptr : readLE (keyMem key outs wit) (0x40000400 + word (24 * j)) 8 =
      0x40001000 + word (0x1000 * j) := by
    refine Eq.trans ?_ ptr
    congr 3
    omega
  have len := (congrArg (readLE (keyMem key outs wit) · 8) (shift 1)).trans len
  have cap := (congrArg (readLE (keyMem key outs wit) · 8) (shift 2)).trans cap
  have number : (word l.length).toNat = l.length := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have place : ((0x40001000 : Word) + word (0x1000 * j)).toNat = 0x40001000 + 0x1000 * j := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, show (0x40001000 : Word).toNat = 0x40001000
      from rfl]
    omega
  refine ⟨⟨len, ?_, ?_, ?_⟩, ?_⟩
  · rw [show readLE (keyMem key outs wit) (0x40000400 + word (24 * j) + 16) 8 = _ from cap,
      number]
    exact ⟨le_rfl, by omega⟩
  · rw [ptr]
    exact seen (by omega) (by omega)
  · rw [ptr]
    exact ShaReply.reads rfl (by omega) bytes
  · refine (congrArg BitVec.toNat cap).trans_lt ?_
    omega

/-- The concrete state with a fetcher meets all assumptions about NewEngine and
Execute for a script path. -/
theorem taprootTree {coin : TxOut} (size : key.length = 32) (short : script.length ≤ 520)
    (small : ∀ a ∈ some control, a.length ≤ 520) (plain : annex? [script, control] = none)
    (rules : flags.p2sh = true ∧ flags.witness = true ∧ flags.taproot = true)
    (yes : Script.castToBool key = true) :
    TreeFetched access Live Input respond arena.strict 0x10000 0x10000 0x1000 toll 600 600
      (fetchMem key short small coin) (keyRegs flags fetcherTable fetcher) old 0x10000 0x40000400
      1 0x40000100 0x40000200 fetchBase fetcher (arguments none_short (keyLock_short size)) flags
      (keyItems script (some control)) [] key control script := by
  have one := none_short
  have two := keyLock_short size
  have start := started one two
    (wit := keySupplied key [coin] (keyWit short small (fetching coin.value)))
  have record := fun i (hi : i < 12) => input_word one two
    (wit := keySupplied key [coin] (keyWit short small (fetching coin.value))) hi
  have words := fun i (hi : i < 9) =>
    key_word size (keyWit short small (fetching coin.value)) [coin] hi
  have total : (keyLock key).length = 34 := by simp [keyLock, size]
  have first := item (keyWit short small (fetching coin.value)) [coin] (j := 0) (l := script)
    short (by decide) (words 0 (by decide)) (words 1 (by decide)) (words 2 (by decide))
    (key_bytes size (keyWit short small (fetching coin.value)) [coin] (a := 0x40001000)
      (l := script) (by simp [spend, keySupplied, Wit.stamp, keyWit]))
  have second := item (keyWit short small (fetching coin.value)) [coin] (j := 1)
    (l := control) (small control rfl) (by decide) (words 3 (by decide)) (words 4 (by decide))
    (words 5 (by decide))
    (key_bytes size (keyWit short small (fetching coin.value)) [coin] (a := 0x40002000)
      (l := control) (by simp [spend, keySupplied, Wit.stamp, keyWit]))
  have both : ∀ j (hj : j < (keyItems script (some control)).length),
      SliceAt (fun x => access.readable x ∧ Input x) (fetchMem key short small coin)
          (0x40000400 + word (24 * j)) (keyItems script (some control))[j] ∧
        (readLE (fetchMem key short small coin) (0x40000400 + word (24 * j) + 16) 8).toNat <
          2 ^ 63 := by
    intro j hj
    have count : j < 2 := hj
    interval_cases j
    · exact first
    · exact second
  have row := entry_in one two
    (wit := keySupplied key [coin] (keyWit short small (fetching coin.value)))
  exact {
    taprootShared (coin := coin) size short small (fetching coin.value) rules yes with
    deep := by decide
    build := taproot_tools one two
    tree := tree_tools one two
    vector := data_held one two (by pick_image)
    leaf := leaf_code one two
    locks := readable (a := 0x40020000) (by decide)
    tx := spans_of one two (fun lo hi => seen (by omega) (by omega)) fun lo hi =>
      seen (by omega) (by omega)
    lined := aligned one two
    index := ⟨rfl, by
      change 0 < Spend.TxRead.count _ (tx + 8)
      rw [count_ins one two]
      decide⟩
    table := by
      change readLE _ (Spend.TxRead.entry _ (tx + 8) 0 + 72) 8 = _ ∧
        readLE _ (Spend.TxRead.entry _ (tx + 8) 0 + 64) 8 = _
      rw [row]
      exact ⟨record 9 (by decide), record 8 (by decide)⟩
    items := fun j hj => (both j hj).1
    sizes := fun j hj => (both j hj).2
    split := parts plain
    small := by omega
    short := ⟨by decide, by
      have := CompactSize.encode_length_le (UInt64.ofNat script.length)
      rw [Script.Sighash.serializeScriptCode, List.length_append]
      omega⟩
    look := fetched_input size short small
    tables := fun vm pair main alt s via =>
      table_runtime (lookup_stage start via) lookup_high (by decide)
        (by change 8 * _ ≤ _; decide)
    outputs := fun vm pair main alt s q u _ _ => fetch_runtime
    later := fun vm pair main alt q s ret => by
      obtain ⟨ready, left⟩ := world_fetched one two Spend.parses_nil rfl ret
      exact ⟨ready, (tree_room (small control rfl)).trans left,
        GoBump.strict_cached usable.1 (lt_of_lt_of_le (by decide) left)⟩ }

end BtcLean.Impl.ISA.RV64.Example
