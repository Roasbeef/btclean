import BtcLean.Impl.ISA.RV64.SpendKeyBase
import BtcLean.Impl.ISA.RV64.SpendLookup

/-!
  # A concrete state for a Taproot key spend with a fetcher on RV64

  The fetcher of the caller is a pointer to the spent output, and its method
  returns this pointer. The memory has the output and the method table at the
  place of the third witness item.

  Checked claims:
  * The table of NewEngine holds the output that the coin states, for each
    amount.
  * The concrete state meets all assumptions about NewEngine and Execute, for
    every hash type.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead readLE storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath

set_option maxRecDepth 32768

variable {key sig : List UInt8} {annex : Option (List UInt8)} {flags : Script.Flags}

/-- The method table of the fetcher. -/
def fetcherTable : Word := 0x40003000

/-- The fetcher, which is also the spent output. -/
def fetcher : Word := 0x40003020

/-- The method table with four words, and the output with its amount and its
locking script of 34 bytes. -/
def fetcherWords (amount : UInt64) : List Word :=
  [0, 0, 0, fetchBase, amount.toBitVec, 0x40020000, 34, 34]

private theorem words_eight (amount : UInt64) : (Pinned.words (fetcherWords amount)).size = 64 :=
  Pinned.words_size

/-- The bytes of the fetcher. -/
def fetching (amount : UInt64) : Spare :=
  ⟨(Pinned.words (fetcherWords amount)).toList.map UInt8.ofBitVec, by
    rw [List.length_map, Array.length_toList, words_eight]
    decide⟩

private theorem fetching_octets (amount : UInt64) :
    octets (fetching amount).val = Pinned.words (fetcherWords amount) := by
  simp [octets, fetching, Function.comp_def]

section

variable (size : key.length = 32) (short : sig.length ≤ 520)
  (small : ∀ a ∈ annex, a.length ≤ 520) {coin : TxOut}

/-- The concrete memory with a fetcher for this output. -/
abbrev fetchMem (key : List UInt8) (short : sig.length ≤ 520)
    (small : ∀ a ∈ annex, a.length ≤ 520) (coin : TxOut) : Memory :=
  keyMem key [coin] (keyWit short small (fetching coin.value))

include size

/-- The words of the fetcher in the memory. -/
theorem fetcher_word {i : Nat} (hi : i < 8) :
    readLE (fetchMem key short small coin) (fetcherTable + BitVec.ofNat 64 (8 * i)) 8 =
      (fetcherWords coin.value)[i] := by
  have at_ : (fetcherTable, octets (fetching coin.value).val) ∈ spend [] (keyLock key)
      (keySupplied key [coin] (keyWit short small (fetching coin.value))) := by
    simp [spend, keySupplied, Wit.stamp, keyWit, fetcherTable]
  have held := (spend_mapped none_short (keyLock_short size) at_).1
  rw [fetching_octets] at held
  exact Pinned.read_words held hi

/-- With the output in the entry at `q`, the table describes the coin. -/
theorem fetched_paid {m : Memory} {q : Word} {J : Word → Prop}
    (pays : coin.scriptPubKey.code.val = keyLock key)
    (same : ∀ x, Input x → m x = fetchMem key short small coin x) (wide : ∀ x, Input x → J x)
    (even : q.toNat % 8 = 0) (cell : Span (fun x => access.readable x ∧ J x) q 8)
    (entry : readLE m q 8 = fetcher) : Paid J m q 1 coin := by
  have reads (a : Word) (k : Nat) (lo : 0x30000000 ≤ a.toNat) (hi : a.toNat + k ≤ 0x50000000) :
      readLE m a k = readLE (fetchMem key short small coin) a k :=
    Taproot.read_kept same (high_input lo hi)
  have more {a : Word} {k : Nat} (lo : 0x30000000 ≤ a.toNat) (hi : a.toNat + k ≤ 0x50000000) :
      Span (fun x => access.readable x ∧ J x) a k :=
    (seen lo hi).mono fun x at_ => ⟨at_.1, wide x at_.2⟩
  have ptr : readLE m (fetcher + 8) 8 = 0x40020000 :=
    (reads _ 8 (by decide) (by decide)).trans (fetcher_word size short small (i := 5) (by decide))
  have len : readLE m (fetcher + 8 + 8) 8 = 34 :=
    (reads _ 8 (by decide) (by decide)).trans (fetcher_word size short small (i := 6) (by decide))
  have amount : readLE m fetcher 8 = coin.value.toBitVec :=
    (reads _ 8 (by decide) (by decide)).trans (fetcher_word size short small (i := 4) (by decide))
  have wide34 : (keyLock key).length = 34 := by simp [keyLock, size]
  have count : Spend.TxRead.count m (fetcher + 8) = 34 := congrArg BitVec.toNat len
  have lock : Spend.TxRead.slice m (fetcher + 8) = keyLock key := by
    refine Spend.TxRead.readSlice ptr (len.trans (by rw [wide34]; rfl)) (by omega) fun j lt => ?_
    refine (same _ ((script_spans none_short (keyLock_short size)).2.2 j lt)).trans ?_
    exact locking_byte none_short (keyLock_short size) lt
  rw [Paid, entry, count, ptr]
  refine ⟨by decide, by decide, even, cell, by decide, by decide, more (by decide) (by decide),
    more (by decide) (by decide), by decide, ?_⟩
  obtain ⟨value, ⟨⟨code, fits⟩⟩⟩ := coin
  obtain rfl : code = keyLock key := pays
  unfold Spend.TxRead.output Spend.TxRead.script
  simp only [lock, amount]

/-- The data that the lookup reads. -/
theorem fetched_input : LookupInput access Live old (fetchMem key short small coin)
    (keyRegs flags fetcherTable fetcher) 1 0x40000100 0x40000200 fetchBase := by
  have one := none_short
  have two := keyLock_short size
  have live {a : Word} {k : Nat} (lo : 0x30000000 ≤ a.toNat) (hi : a.toNat + k ≤ 0x50000000) :
      Span Live a k ∧ DisjointRead old 296 a k :=
    ⟨(high_input lo hi).mono fun _ => .inl,
      off_frame (high_input lo hi) (by decide) (by decide)⟩
  exact {
    some := by change fetcherTable ≠ 0; decide
    type := data_live one two (by pick_image)
    count := header one two (i := 2) (by decide)
    few := by decide
    inside := by change 0 < _; decide
    table := header one two (i := 1) (by decide)
    entry := by
      change Seen access Live old _ 0x40000100 0x40000200
      exact ⟨⟨by decide, readable (by decide)⟩, (live (by decide) (by decide)).1,
        (live (by decide) (by decide)).2, (arguments one two).slot.2.2⟩
    point := ⟨readable (by decide), by decide, live (by decide) (by decide)⟩
    slot := by
      change Seen access Live old _ (fetcherTable + 24) fetchBase
      exact ⟨⟨by decide, readable (by decide)⟩, (live (by decide) (by decide)).1,
        (live (by decide) (by decide)).2, fetcher_word size short small (i := 3) (by decide)⟩ }

/-- The concrete state with a fetcher meets all assumptions about NewEngine and
Execute, for every hash type. -/
theorem taprootFetched {other : Tx}
    (tag : ∀ a ∈ annex, a.head? = some Script.Taproot.annexTag)
    (rules : flags.p2sh = true ∧ flags.witness = true ∧ flags.taproot = true)
    (yes : Script.castToBool key = true) (pays : coin.scriptPubKey.code.val = keyLock key)
    (body : other.body = keyBody key (keyWit short small (fetching coin.value))) :
    KeyFetched access Live Input respond arena.strict 0x10000 0x10000 0x1000 600 600
      (fetchMem key short small coin) (keyRegs flags fetcherTable fetcher) old 0x10000 0x40000400
      1 0x40000100 0x40000200 fetchBase fetcher (arguments none_short (keyLock_short size)) flags
      ⟨[coin], 0, other⟩ (keyItems sig annex) key sig := by
  have one := none_short
  have two := keyLock_short size
  have start := started one two
    (wit := keySupplied key [coin] (keyWit short small (fetching coin.value)))
  exact {
    taprootBase (other := other) size short small (fetching coin.value) tag rules yes with
    look := fetched_input size short small
    tables := fun vm pair main alt s via =>
      table_runtime (lookup_stage start via) lookup_high (by decide)
        (by change 8 * _ ≤ _; decide)
    outputs := fun vm pair main alt s q u _ _ => fetch_runtime
    args := fun q fresh => by
      have cell : cell (keyRegs flags fetcherTable fetcher) q = q := BitVec.add_zero q
      rw [cell]
      exact key_args size short small (fetching coin.value) body
        (fun x input => ScriptHash.byte_of_read ((fresh.apart ⟨by have := x.isLt; omega,
          fun j hj => by
            obtain rfl : j = 0 := by omega
            exact (BitVec.add_zero x).symm ▸ Or.inl input⟩).read_store _ _))
        (fun _ => .inl) fun _ _ _ _ => fetched_paid size short small pays
          (fun x input => ScriptHash.byte_of_read ((fresh.apart ⟨by have := x.isLt; omega,
            fun j hj => by
              obtain rfl : j = 0 := by omega
              exact (BitVec.add_zero x).symm ▸ Or.inl input⟩).read_store _ _))
          (fun _ => .inl) fresh.2.2.1
          ⟨fresh.1.2.1.1, fun i hi => ⟨fresh.1.2.1.2 i hi, .inr (by
            rw [Inner, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
            omega)⟩⟩ (readLE_store64 ..)
    later := fun vm pair main alt q s ret => by
      obtain ⟨ready, left⟩ := world_fetched one two Spend.parses_nil rfl ret
      exact ⟨ready, (key_room _).trans left,
        GoBump.strict_cached usable.1 (lt_of_lt_of_le (by decide) left)⟩ }

end

end BtcLean.Impl.ISA.RV64.Example
