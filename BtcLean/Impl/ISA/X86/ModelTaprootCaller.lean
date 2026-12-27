import BtcLean.Impl.ISA.LoopNestedRule
import BtcLean.Impl.ISA.X86.KeyPathReturned
import BtcLean.Impl.ISA.X86.LoopImageSteady
import BtcLean.Impl.ISA.X86.ModelNativeFacts
import BtcLean.Impl.ISA.X86.ModelTaprootAnswers
import BtcLean.Impl.ISA.X86.ModelTaprootEngine

/-!
  # The example meets the premises about the caller of a Taproot key spend on x86-64

  The premises cover the caller of NewEngine, the linked program, the runtime,
  the fetcher and the witness. They hold together for every key spend that fits
  in the example.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.KeyFixture (Around record table)
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Spend (versionOneScript)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Above Room things things_bytes)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.WitnessKeyPath
open BtcLean.Impl.ISA.X86.WitnessTap
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex? stripAnnex)

variable {i depth room most : Nat} {input : TxIn} {key sig : List UInt8}
  {items : List (List UInt8)} {flags : Script.Flags} {f : Flags} {ctx : SpendContext} {o : TxOut}
  {amount : Word}

private theorem ledge_nat : ledge.toNat = 0x7e0000000000 := rfl

/-- The witness is among the inputs of Execute. -/
private theorem stored_above (few : items.flatten.length ≤ 2 ^ 40) :
    Above ledge items (Seen permissions Stored) := fun x lo hi => by
  rw [ledge_nat] at lo hi
  exact ⟨show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega, .inr ⟨lo, by omega⟩⟩

/-- So are the cached hashes and the spent output. -/
private theorem stored_around : Around ledge (Seen permissions Stored) := fun x lo hi => by
  rw [ledge_nat] at lo hi
  exact ⟨show 0x1000 ≤ x.toNat ∧ x.toNat < 2 ^ 47 by omega, .inr ⟨by omega, by omega⟩⟩

/-- The arguments of the lookup of the spent output. -/
private theorem key_look {body : TxBody} {pk : List UInt8} {outs : List TxOut} {amount : Word}
    (l : Fits body i input [] pk) (r : Room ledge items) :
    LookupInput permissions lasts old (minted body i input pk items outs amount)
      (keyRegisters flags i pk amount) (word body.inputs.val.length) 0x1000000 0x4000
      (table ledge) (record ledge) Services.fetchAt where
  some := by decide
  fetcher := minted_fetcher r
  type := key_data l r (t := (btcdAMD64TxOutPointerTypeBase, btcdAMD64TxOutPointerType)) (by
    simp [data, OpCheckSig.tables, GoElement.base, GoElement.image])
  count := (keyArguments l r).size.2.2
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
  table := (keyArguments l r).data.2.2
  entry :=
    have at_ := (keyArguments (outs := outs) (amount := amount) l r).slot
    ⟨at_.1, low_lasts (slot_at (l.complete.valid.le.trans l.bounds.inputs)).2, at_.2.1, at_.2.2⟩
  point :=
    have low : Low 0x4000 36 := .inl (by decide)
    ⟨low.read, low_lasts low, low.apart (by decide) (by decide)⟩
  slot := ⟨⟨interval (by decide) fun x lo hi =>
      have user : x.toNat < 2 ^ 47 := hi.trans (by decide)
      ⟨user, Nat.le_trans (by decide) lo, user⟩,
    interval (by decide) fun x lo hi => .inr ⟨Nat.le_trans (by decide) lo, hi.trans (by decide)⟩,
    apart (by decide) (by decide) (.inl (by decide)),
    KeyFixture.method_at (minted_installed r)⟩, by decide⟩

/-- An output script for Taproot has complete tokens. -/
private theorem key_parses (size : key.length = 32) : Spend.Parses (versionOneScript key) := by
  refine Spend.parses_of_isPushOnly ?_
  have read : Script.Token.read 0x51 (Script.pushEncoding key) =
      some (⟨0x51, []⟩, Script.pushEncoding key) := rfl
  rw [versionOneScript, Script.isPushOnly]
  split
  · next none => rw [read] at none; cases none
  · next token rest some =>
      rw [read] at some
      cases some
      exact Loop.push_only (by omega)

/-- The example memory meets every premise about the caller of a Taproot output. -/
theorem minted_tap (l : Fits ctx.tx.body i input [] (versionOneScript key))
    (few : items.length ≤ 4000000 ∧ items.flatten.length ≤ 2 ^ 40) (index : ctx.index = i)
    (own : ctx.tx.inputWitness i = items) (paired : flags.p2sh = true)
    (active : flags.witness = true ∧ flags.taproot = true) (size : key.length = 32)
    (small : depth ≤ 2 ^ 40) (rich : room ≤ 8 * (0xf1fff800000 - 38838)) :
    TapCaller permissions lasts Stored respond heap (seat depth) room
      (minted ctx.tx.body i input (versionOneScript key) items ctx.spentOutputs amount)
      (keyRegisters flags i (versionOneScript key) amount) f old 0 0x400000
      (word ctx.tx.body.inputs.val.length) 0x1000000 0x4000 (table ledge) (record ledge)
      Services.fetchAt (record ledge) ledge (things ledge items items.length) items.length key
      (keyArguments l (ledge_room few.1 few.2)) flags ctx := by
  have r := ledge_room few.1 few.2
  have e := minted_engine (depth := depth) (f := f) (flags := flags) (outs := ctx.spentOutputs)
    (amount := amount) l r index (key_parses size) own fun _ => paired
  have used := minted_used (outs := ctx.spentOutputs) (amount := amount) l r
  obtain ⟨-, -, -, -, -, entry⟩ := posted_below
    (m := minted ctx.tx.body i input (versionOneScript key) items ctx.spentOutputs
      amount) l fun x low away => minted_low r (by omega) away
  have inputs := l.bounds.inputs
  have valid := l.complete.valid
  have number : (word ctx.tx.body.inputs.val.length).toNat = ctx.tx.body.inputs.val.length := by
    rw [word, BitVec.toNat_ofNat]
    omega
  exact {
    toEngineBase := e
    active := active
    program := size
    present := ⟨(by decide : (0x9000 : Word) ≠ 0), fun x mem _ =>
      WitnessFixture.things_present r le_rfl x mem⟩
    look := key_look l r
    tables := gives_tables used (by omega)
    outputs := gives_outputs
    slice := by
      change RV64.NewEngine.SliceAt _ (Spend.TxRead.entry _ (0x2000 + 8) i + 64) _ _ _
      rw [entry, WitnessFixture.things_length]
      exact WitnessFixture.slice_at (minted_witness r)
    held := WitnessFixture.witnessed r (minted_witness r) (stored_above few.2)
    small := by
      rw [WitnessFixture.things_length]
      exact few.1.trans_lt (by decide)
    hashes := (by decide : WitnessFixture.cache ledge ≠ 0)
    later := fun vm pair main alt q s ret => by
      have done := e.rested (fetched_done ret).1
      have same := done.carry (J := Stored) fun _ => id
      obtain ⟨_, u, before, first, asked, fetched, -, last, -, -⟩ := ret
      obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, count, cached⟩ := table_place used (by omega) first asked
      obtain ⟨still, cached⟩ := fetch_place fetched cached
      have total : arena.used s.mem = 6070 + ctx.tx.body.inputs.val.length :=
        (frozen_used (.single last)).trans (still.trans (count.trans (by rw [number])))
      have low : Low (thread + 16) 8 := by unfold Low; decide
      have guard : readLE s.mem (thread + 16) 8 = 0 :=
        (read_steady low.stored fun x h => ⟨h, (same x h).2⟩).trans
          ((minted_read r low (.inr (by decide))).trans
            (word_loaded l (field_mem (by simp [fields]))))
      refine ⟨kept_arrival small (by omega) guard
        (low.stored.mono fun _ h => .inl h.2) fun x mine => ?_, ?_⟩
      · rcases mine with (mine | mine) | mine
        · exact ⟨.inl mine.1, mine.2⟩
        · exact ⟨.inr (.inr (.inr mine.1)), fun other => by have := records other; omega⟩
        rw [cell_eq (i := i) rfl] at mine
        have at_ : (spot 6070 + word (8 * i)).toNat = 0x4000000 + 8 * 6070 + 8 * i := by
          rw [BitVec.toNat_add, spot_nat (by decide), word, BitVec.toNat_ofNat]
          omega
        simp only [Hits, BitVec.toNat_sub, at_] at mine
        have := x.isLt
        have place : 0x4000000 + 8 * 6070 ≤ x.toNat ∧
            x.toNat < 0x4000000 + 8 * 6070 + 8 * i + 8 := by
          omega
        exact ⟨.inr (.inl (by omega)), fun other => by have := records other; omega⟩
      rw [heap, GoHeap.guarded_room (cached_frozen (.single last) cached)]
      change room ≤ 8 * (0xf1fff800000 - arena.used s.mem)
      omega }

/-- The example memory meets every premise about the caller of a spend with signatures. -/
theorem minted_signed (l : Fits ctx.tx.body i input [] (versionOneScript key))
    (few : items.length ≤ 4000000 ∧ items.flatten.length ≤ 2 ^ 40) (index : ctx.index = i)
    (own : ctx.tx.inputWitness i = items) (paired : flags.p2sh = true)
    (active : flags.witness = true ∧ flags.taproot = true) (size : key.length = 32)
    (annex : ∀ x, annex? items = some x → (Script.Sighash.serializeScriptCode x).length ≤ most)
    (spent : ctx.spentOutputs.length = ctx.tx.body.inputs.val.length)
    (coin : ctx.spentOutputs[i]? = some o) (right : o.scriptPubKey.code.val = versionOneScript key)
    (short : 434 ≤ most) (small : depth ≤ 2 ^ 40) (rich : room ≤ 8 * (0xf1fff800000 - 38838)) :
    SignCaller permissions lasts Stored respond heap (seat depth) room
      (minted ctx.tx.body i input (versionOneScript key) items ctx.spentOutputs o.value.toBitVec)
      (keyRegisters flags i (versionOneScript key) o.value.toBitVec) f old 0 0x400000
      (word ctx.tx.body.inputs.val.length) 0x1000000 0x4000 (table ledge) (record ledge)
      Services.fetchAt (record ledge) ledge (things ledge items items.length) items.length most key
      (keyArguments l (ledge_room few.1 few.2)) flags ctx where
  toTapCaller := minted_tap l few index own paired active size small rich
  annex := by rw [things_bytes]; exact annex
  cached := KeyFixture.hashed (ledge_room few.1 few.2) (minted_installed (ledge_room few.1 few.2))
    stored_around
  spent := spent
  output := by
    have r := ledge_room few.1 few.2
    have long := l.pkSmall
    exact ⟨o, coin, KeyFixture.spent_at (script := 0x9000) r
      (by rw [right]; exact minted_installed r) stored_around
      (by
        rw [right]
        exact Low.stored (a := 0x9000) (.inl ⟨by decide, by change 0x9000 + _ ≤ _; omega⟩))
      (fun j lt => by
        simp only [right] at lt ⊢
        have at_ : ((0x9000 : Word) + word j).toNat = 0x9000 + j := by
          rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
          change (0x9000 + _) % _ = _
          omega
        exact ((minted_low r (by omega) (by omega)).trans (ite_eq_left (by omega))).trans
          (Spend.SplitFixture.lockingWith l.front j lt))
      (by rw [right, Loop.key_length size]; omega)
      (.inr (by rw [right, Loop.key_length size]; decide))⟩

/-- The example memory meets every premise about the caller of a key spend. -/
theorem minted_caller (l : Fits ctx.tx.body i input [] (versionOneScript key))
    (few : items.length ≤ 4000000 ∧ items.flatten.length ≤ 2 ^ 40) (index : ctx.index = i)
    (own : ctx.tx.inputWitness i = items) (paired : flags.p2sh = true)
    (active : flags.witness = true ∧ flags.taproot = true) (size : key.length = 32)
    (shape : stripAnnex items = [sig]) (lengths : sig.length ≤ most ∧
      ∀ x, annex? items = some x → (Script.Sighash.serializeScriptCode x).length ≤ most)
    (spent : ctx.spentOutputs.length = ctx.tx.body.inputs.val.length)
    (coin : ctx.spentOutputs[i]? = some o) (right : o.scriptPubKey.code.val = versionOneScript key)
    (short : 434 ≤ most) (small : depth ≤ 2 ^ 40) (rich : room ≤ 8 * (0xf1fff800000 - 38838)) :
    KeyCaller permissions lasts Stored respond heap (seat depth) room
      (minted ctx.tx.body i input (versionOneScript key) items ctx.spentOutputs o.value.toBitVec)
      (keyRegisters flags i (versionOneScript key) o.value.toBitVec) f old 0 0x400000
      (word ctx.tx.body.inputs.val.length) 0x1000000 0x4000 (table ledge) (record ledge)
      Services.fetchAt (record ledge) ledge (things ledge items items.length) items.length most key
      sig (keyArguments l (ledge_room few.1 few.2)) flags ctx where
  toSignCaller := minted_signed l few index own paired active size lengths.2 spent coin right short
    small rich
  shape := by rw [things_bytes]; exact shape
  length := lengths.1

end BtcLean.Impl.ISA.X86.Model
