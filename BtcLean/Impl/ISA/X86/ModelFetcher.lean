import BtcLean.Impl.ISA.X86.EngineFetcher
import BtcLean.Impl.ISA.X86.ModelTaprootAnswers
import BtcLean.Impl.ISA.X86.ModelWitnessCaller

/-!
  # A caller of btcd with a fetcher in the example on x86-64

  In the example memory the caller can pass a fetcher for spent outputs, next to
  any input script. The runtime of the example answers the two requests of the
  lookup, for a native witness program and for one inside P2SH.

  Checked claims:
  * the example with a fetcher meets every premise about this fetcher;
  * so it does without one.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.KeyFixture (table record)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)

variable {body : TxBody} {i n depth room : Nat} {input : TxIn} {sig pk : List UInt8}
  {items : List (List UInt8)} {flags : Script.Flags} {amount a cap : Word} {f : Flags}
  {one : List TxOut × Word} {given : Given} {hash : Bool} {sc : Word}

/-- A low range is an input of NewEngine. -/
private theorem low_relied (h : Low a n) : Span Relied a n :=
  h.held.mono fun _ mine => .inl mine.2.1

/-- The arguments of the lookup of the spent output. -/
theorem stocked_look (l : Fits body i input sig pk) (r : Room ledge items) :
    LookupInput permissions Relied old (stocked body i input sig pk items (.one one))
      (asking flags i pk amount (sc := sc)) (word body.inputs.val.length) 0x1000000 0x4000
      (table ledge) (record ledge) Services.fetchAt where
  some := by decide
  fetcher := coined_fetcher r
  type :=
    have mem : (btcdAMD64TxOutPointerTypeBase, btcdAMD64TxOutPointerType) ∈ data := by
      simp [data, OpCheckSig.tables, GoElement.base, GoElement.image]
    stocked_symbol r (symbol_root (List.mem_append_right code mem)) (described l mem)
  count := (stockedEntry l r).size.2.2
  few := by
    have := l.bounds.inputs
    rw [word, BitVec.toNat_ofNat]
    omega
  inside := by
    have := l.bounds.inputs
    have := l.complete.valid
    change (word i).toNat < _
    rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  table := (stockedEntry l r).data.2.2
  entry :=
    have at_ := (stockedEntry (given := .one one) l r).slot
    ⟨at_.1, low_relied (slot_at (l.complete.valid.le.trans l.bounds.inputs)).2, at_.2.1, at_.2.2⟩
  point :=
    have low : Low 0x4000 36 := .inl (by decide)
    ⟨low.read, low_relied low, low.apart (by decide) (by decide)⟩
  slot := ⟨⟨interval (by decide) fun x lo hi =>
      have user : x.toNat < 2 ^ 47 := hi.trans (by decide)
      ⟨user, Nat.le_trans (by decide) lo, user⟩,
    interval (by decide) fun x lo hi => .inr (.inr (Nat.le_trans (by decide) lo)),
    apart (by decide) (by decide) (.inl (by decide)),
    KeyFixture.method_at (coined_installed r)⟩, by decide⟩

/-- The example with a fetcher meets every premise about this fetcher. -/
theorem stocked_fetches (l : Fits body i input sig pk) (r : Room ledge items)
    (small : depth ≤ 2 ^ 40) (rich : room ≤ 8 * (0xf1fff800000 - 38849)) :
    Fetcher permissions Relied (Lasting Relied old) respond heap (seat depth) room
      (stocked body i input sig pk items (.one one)) (asking flags i pk amount (sc := sc)) f old
      tls hash 0xc000 (word sig.length) cap (word body.inputs.val.length) 0x1000000 0x4000
      (table ledge)
      (record ledge) Services.fetchAt (record ledge) := by
  have used := stocked_used (given := .one one) l r
  have inputs := l.bounds.inputs
  have valid := l.complete.valid
  have number : (word body.inputs.val.length).toNat = body.inputs.val.length := by
    rw [word, BitVec.toNat_ofNat]
    omega
  refine ⟨stocked_look l r, offers_tables used (fun _ => relied_busy) (by omega), offers_outputs,
    fun vm pair main alt g q s ret => ?_⟩
  obtain ⟨_, _, u, before, first, rest, asked, fetched, -, last, held, -⟩ := ret
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, range, rfl, count, cached⟩ :=
    asked_place used (fun _ => relied_busy) (by omega) first rest asked
  obtain ⟨still, cached⟩ := fetch_place fetched cached
  generalize arena.used _ = k at range count held ⊢
  have total : arena.used s.mem = k + body.inputs.val.length :=
    (frozen_used (.single last)).trans (still.trans (count.trans (by rw [number])))
  refine ⟨kept_arrival small (by omega)
    ((held.data.kept _ _ ⟨guard_held.1, fun j lt => .inl (guard_held.2 j lt).1⟩
      fun j lt => (guard_held.2 j lt).2).trans (stocked_guard r))
    (guard_held.mono fun _ h => .inl (lasting_relied h)) fun x mine => ?_, ?_⟩
  · rcases mine with mine | mine
    · exact ⟨(relied_place mine).1.imp_right .inr, (relied_place mine).2⟩
    have cell_at : cell (asking flags i pk amount (sc := sc)) (spot k) = spot k + word (8 * i) := by
      change spot k + word i <<< 3 = _
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [word, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    rw [cell_at] at mine
    have at_ : (spot k + word (8 * i)).toNat = 0x4000000 + 8 * k + 8 * i := by
      rw [BitVec.toNat_add, spot_nat (by omega), word, BitVec.toNat_ofNat]
      omega
    simp only [Hits, BitVec.toNat_sub, at_] at mine
    have := x.isLt
    have place : 0x4000000 + 8 * k ≤ x.toNat ∧ x.toNat < 0x4000000 + 8 * k + 8 * i + 8 := by
      omega
    exact ⟨.inr (.inl (by omega)), fun other => by have := records other; omega⟩
  rw [heap, GoHeap.guarded_room (cached_frozen (.single last) cached)]
  change room ≤ 8 * (0xf1fff800000 - arena.used s.mem)
  omega

/-- The caller in the example passes nil or a fetcher for one output. -/
theorem stocked_fetching (plain : ∀ outs, given ≠ .every outs) (l : Fits body i input sig pk)
    (r : Room ledge items)
    (small : depth ≤ 2 ^ 40) (rich : room ≤ 8 * (0xf1fff800000 - 38849)) :
    Fetching permissions Relied (Lasting Relied old) respond heap (seat depth) room
      (stocked body i input sig pk items given) (asking flags i pk amount (sc := sc)) f old tls
      hash 0xc000 (word sig.length) cap := by
  cases given with
  | none => exact .inl (witness_fetch (flags := flags) (pk := pk) (amount := amount) (sc := sc) r).2
  | one one => exact .inr ⟨_, _, _, _, _, _, _, stocked_fetches l r small rich⟩
  | every outs => exact absurd rfl (plain outs)

end BtcLean.Impl.ISA.X86.Model
