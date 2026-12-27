import BtcLean.Impl.ISA.RV64.SpendKeyState

/-!
  # The concrete state of a Taproot key spend is ready for NewEngine on RV64

  Checked claims:
  * The concrete state meets the assumptions about NewEngine and Execute that
    do not depend on the fetcher, for each witness of one or two items.
-/

namespace BtcLean.Impl.ISA.RV64.Example

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime
open BtcLean.Impl.ISA.RV64.WitnessKeyPath

set_option maxRecDepth 32768

variable {key sig : List UInt8} {annex : Option (List UInt8)} {flags : Script.Flags}

private theorem lock_parses (size : key.length = 32) : Spend.Parses (keyLock key) :=
  (Spend.parses_cons _ _).mpr ⟨⟨0x51, []⟩, _, rfl,
    (Spend.parses_cons _ _).mpr ⟨_, _, Execute.programToken (op := 0x20) size (by decide),
      Spend.parses_nil⟩⟩

/-- The concrete state meets the common assumptions about a Taproot spend. The
fetcher can be any pair of words. The witness has one or two items. -/
theorem taprootShared {coin : TxOut} {itab obj : Word} (size : key.length = 32)
    (short : sig.length ≤ 520) (small : ∀ a ∈ annex, a.length ≤ 520) (extra : Spare)
    (rules : flags.p2sh = true ∧ flags.witness = true ∧ flags.taproot = true)
    (yes : Script.castToBool key = true) :
    TapBase access Live Input respond arena.strict 0x10000 (keyItems sig annex).length
      (keyMem key [coin] (keyWit short small extra)) (keyRegs flags itab obj) old 0x10000 0x40000400
      (arguments none_short (keyLock_short size)) flags key := by
  have one := none_short
  have two := keyLock_short size
  have wide : (keyLock key).length = 34 := by simp [keyLock, size]
  have start := started one two (wit := keySupplied key [coin] (keyWit short small extra))
  have ours := (script_spans one two).1
  have theirs := (script_spans one two).2
  have span : Span Input tx 64 := high_input (by decide) (by decide)
  have number : (keySupplied key [coin] (keyWit short small extra)).count.val =
      (keyItems sig annex).length := by
    cases annex <;> rfl
  have few : (keyItems sig annex).length ≤ 2 := by cases annex <;> simp [keyItems]
  exact {
    top := rfl
    even := (by decide : (0x10000 : Word) &&& ~~~1 = 0x10000 ∧ (0x10000 : Word) &&& ~~~1 = 0x10000)
    mask := by
      change ((Spend.btcdFlagWord flags).zeroExtend 64).truncate 32 = _
      simp
    rules := rules
    cache := by change (0x40000500 : Word) ≠ 0; decide
    length := ⟨by change (0x40020000 : Word) ≠ 0; decide, by
      rw [show (0x51 :: 0x20 :: key).length = 34 from wide]; rfl⟩
    size := size
    yes := yes
    unlockAt := parse_input one two ours (fun _ => unlocking_byte one two) one Spend.parses_nil
    lockAt := by
      have parsed := parse_input one two
        (wit := keySupplied key [coin] (keyWit short small extra)) theirs
        (fun _ => locking_byte one two) two (lock_parses size)
      rw [wide] at parsed
      exact parsed
    setup := setup one two
    parser := parser one two
    builder := builder one two
    lookup := code_live one two (by pick_image)
    guard := ⟨⟨(by decide : (thread + 16).toNat % 8 = 0),
      readable (a := thread + 16) (by decide)⟩, by
      change (readLE _ (thread + 16) 8).toNat < _
      rw [guard_zero one two]
      decide⟩
    bound := high_input (a := thread + 16) (by decide) (by decide)
    stack := stack one two
    free := free
    source := ⟨readable (a := tx) (by decide), (by decide : tx.toNat % 8 = 0),
      span.mono fun _ => .inl,
      off_frame span (by decide) (by decide)⟩
    observed := by
      rw [← number]
      exact witness_fields one two
    objects := objects start
    apart := fun vm pair t via =>
      have h := pair_within start via
      ⟨arena_clear h.1, arena_clear h.2.1⟩
    allocations := allocations start
    inputs := fun x input => ⟨.inl input, input.off (by decide) (by decide)⟩
    script := theirs
    rows := seen (by decide) (by change 0x40000400 + _ ≤ _; omega)
    rowsAligned := by decide
    tools := tools one two
    push := push_code one two
    program := code_linked one two (by pick_image)
    room := by decide
    steady := responds ▸ Runtime.steady usable performs
    boxes := responds ▸ Runtime.boxes usable }

/-- The concrete state meets the common assumptions about NewEngine and Execute.
The fetcher can be any pair of words. -/
theorem taprootBase {other : Tx} {coin : TxOut} {itab obj : Word} (size : key.length = 32)
    (short : sig.length ≤ 520) (small : ∀ a ∈ annex, a.length ≤ 520) (extra : Spare)
    (tag : ∀ a ∈ annex, a.head? = some Script.Taproot.annexTag)
    (rules : flags.p2sh = true ∧ flags.witness = true ∧ flags.taproot = true)
    (yes : Script.castToBool key = true) :
    KeyBase access Live Input respond arena.strict 0x10000 0x10000 0x1000 toll 600
      (keyMem key [coin] (keyWit short small extra)) (keyRegs flags itab obj) old 0x10000 0x40000400
      (arguments none_short (keyLock_short size)) flags ⟨[coin], 0, other⟩ (keyItems sig annex)
      key sig := by
  have one := none_short
  have two := keyLock_short size
  exact {
    taprootShared size short small extra rules yes with
    shape := by
      cases annex with
      | none => exact .inl rfl
      | some a =>
        refine .inr ⟨a, rfl, (Script.Taproot.annex?_eq_some_iff _ _).mpr ⟨le_rfl, rfl, tag a rfl⟩⟩
    spends := code_linked one two (by pick_image)
    build := taproot_tools one two
    deep := by decide }

end BtcLean.Impl.ISA.RV64.Example
