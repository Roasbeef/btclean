import BtcLean.Impl.ISA.RV64.ProgramFetched
import BtcLean.Impl.ISA.RV64.SpendLookup
import BtcLean.Impl.ISA.RV64.SpendSegwitState

/-!
  # A concrete state for a version zero spend with a fetcher on RV64

  The fetcher of the caller is a pointer to the spent output, and its method
  returns this pointer. The memory has the method table and the output after the
  three cached hashes.

  Checked claims:
  * The concrete state meets all assumptions about NewEngine and Execute, for
    every amount.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.WitnessKeyHash

set_option maxRecDepth 32768

variable {op : UInt8} {digest : List UInt8} {flags : Script.Flags}

/-- The method table of the fetcher, after the three hashes. -/
def lateTable : Word := 0x40000560

/-- The fetcher, which is also the spent output. -/
def lateFetcher : Word := 0x40000580

/-- The witness data with room for the hashes and with the fetcher after it. -/
def Wit.fetched (wit : Wit) (pay : UInt64) (size : Word) : Wit :=
  wit.stamp (List.replicate 96 0 ++ fetcherBytes pay size) (by
    rw [List.length_append, List.length_replicate, fetcherBytes_length]
    decide)

/-- The concrete memory with the fetcher. -/
abbrev lateMem (op : UInt8) (digest : List UInt8) (wit : Wit) (pay : UInt64) : Memory :=
  segwitMem op digest (wit.fetched pay (word (op.toNat + 2)))

section

variable (size : digest.length = op.toNat) (range : 2 ≤ op.toNat ∧ op.toNat ≤ 40) (wit : Wit)
  {pay : UInt64}

include size range

/-- The words of the fetcher in the memory. -/
theorem late_word {i : Nat} (hi : i < 8) :
    readLE (lateMem op digest wit pay) (lateTable + BitVec.ofNat 64 (8 * i)) 8 =
      (fetcherWords pay (word (op.toNat + 2)))[i] := by
  set all := wit.fetched pay (word (op.toNat + 2)) with eq
  have rest : all.sums.drop 96 = fetcherBytes pay (word (op.toNat + 2)) := by
    simp [eq, Wit.fetched, Wit.stamp]
  have long := fetcherBytes_length pay (word (op.toNat + 2))
  have total := sums_length (stripped op digest all)
  have held (j : Nat) (hj : j < (fetcherBytes pay (word (op.toNat + 2))).length) :
      segwitMem op digest all (lateTable + word j) =
        (fetcherBytes pay (word (op.toNat + 2)))[j].toBitVec := by
    have at_ := bytes_at size range all (a := 0x40000500)
      (l := sums (stripped op digest all) ++ fetcherBytes pay (word (op.toNat + 2)))
      (by simp [spend, supplied, Wit.stamp, rest]) (96 + j)
      (by rw [List.length_append]; omega)
    rw [show lateTable + word j = 0x40000500 + word (96 + j) by
      rw [word, word, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl, at_,
      List.getElem_append_right (by omega)]
    simp [total]
  have mapped : BtcLean.Impl.Btcd.RiscV.Text.Mapped lateTable
      (Pinned.words (fetcherWords pay (word (op.toNat + 2)))) (segwitMem op digest all) := by
    rw [← fetcher_octets]
    intro j hj
    rw [octets_size] at hj
    rw [getElem!_pos _ _ (by rwa [octets_size])]
    exact (held j hj).trans (by simp [octets])
  exact Pinned.read_words mapped hi

/-- The data that the lookup reads. -/
theorem late_input {itab : Word} (is : itab = lateTable) :
    LookupInput access Live old (lateMem op digest wit pay)
      (fetchRegs op flags pay.toBitVec itab lateFetcher) 1 0x40000100 0x40000200 fetchBase := by
  subst is
  have one := none_short
  have two := program_short size range
  have live {a : Word} {k : Nat} (lo : 0x30000000 ≤ a.toNat) (hi : a.toNat + k ≤ 0x50000000) :
      Span Live a k ∧ DisjointRead old 296 a k :=
    ⟨(high_input lo hi).mono fun _ => .inl,
      off_frame (high_input lo hi) (by decide) (by decide)⟩
  exact {
    some := by change lateTable ≠ 0; decide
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
      change Seen access Live old _ (lateTable + 24) fetchBase
      exact ⟨⟨by decide, readable (by decide)⟩, (live (by decide) (by decide)).1,
        (live (by decide) (by decide)).2, late_word size range wit (i := 3) (by decide)⟩ }

/-- The concrete state with a fetcher meets all assumptions about NewEngine and
Execute. -/
theorem programFetched {cost : Nat} (few : 0 < wit.count.val) (enough : cost ≤ 0x7f0000)
    (rules : flags.p2sh = true ∧ flags.witness = true) {other : Tx} {coins : List TxOut}
    (body : other.body = stripped op digest (wit.fetched pay (word (op.toNat + 2))))
    (amount : ∃ out, coins[0]? = some out ∧ out.value = pay) :
    ProgramFetched access Live Input respond arena.strict
      (hashes [] (program op digest) (supplied op digest (wit.fetched pay (word (op.toNat + 2)))))
      silent silent 0x10000 0x1000 64 0x1000 32 0x1000 0x1000 op wit.count cost
      (lateMem op digest wit pay) (fetchRegs op flags pay.toBitVec lateTable lateFetcher)
      old 0x10000 0x40000400 (word wit.count) 1 0x40000100 0x40000200 fetchBase lateFetcher
      (arguments none_short (program_short size range)) digest flags ⟨coins, 0, other⟩ where
  toProgramBase := programBase size range (wit.fetched pay (word (op.toNat + 2))) few rules body
    amount
  look := late_input size range wit rfl
  tables vm pair main alt s via :=
    table_runtime (lookup_stage (started none_short (program_short size range)) via) lookup_high
      (by decide) (by change 8 * _ ≤ _; decide)
  outputs vm pair main alt s q u _ _ := fetch_runtime
  later vm pair main alt q s ret := by
    obtain ⟨ready, left⟩ := world_fetched none_short (program_short size range) Spend.parses_nil rfl
      ret
    exact ⟨ready, enough.trans left,
      GoBump.strict_cached usable.1 (lt_of_lt_of_le (by decide) left)⟩

end

end BtcLean.Impl.ISA.RV64.Example
