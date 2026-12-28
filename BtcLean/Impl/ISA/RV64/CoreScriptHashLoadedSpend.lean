import BtcLean.Impl.ISA.Core.LegacyLoadedObject
import BtcLean.Impl.ISA.RV64.CoreEvalServices
import BtcLean.Impl.ISA.RV64.CoreScriptHashLoadedCall
import BtcLean.Impl.ISA.RV64.CoreScriptHashOutside
import BtcLean.Impl.ISA.RV64.CoreScriptHashSpend

/-!
  # The transaction and the static values in the RV64 memory

  The caller has the fields of the transaction that a legacy digest reads
  at 0x2400000 and the constants of Bitcoin Core at their linked addresses.

  Checked claims:
  * The checker names the transaction and the input that it checks.
  * Its method table names Core's two timelock checks.
  * The jump tables, the static numbers, the two answers and their guards
    are initialised.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (interval separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open BtcLean.Secp256k1 (Point)
open CoreEval
open CoreSpend (Data HashHeld HeldRange HeldTx SecpHeld)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {lib : Library} {m : Memory} {flags : Script.Flags}
  {empty : Bool} {sig pk : List UInt8} {items : List (List UInt8)} {a : Word} {n : Nat}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The caller holds each readable range above the stack. -/
theorem foreign (held : Reserved H m) (read : Span permissions.readable a n)
    (lo : 0x282d4 ≤ a.toNat) (hi : a.toNat + n ≤ 0x90000000) :
    HeldRange permissions H stack m a n := by
  refine ⟨⟨by omega, fun j lt => ⟨read.2 j lt, held.owned hi j lt⟩⟩, ?_⟩
  unfold StackBlock.Away
  rw [BitVec.add_zero]
  exact separate (by decide) (by omega) (.inl (le_trans (by decide) lo))

/-- The transaction in a memory that has it at its fixed address. -/
theorem transaction {body : TxBody} {i : Nat} {coin : Coin} (limits : Spend.TxLimits body)
    (keep : Tokenizer.Keeps Core.Legacy.region (Core.Legacy.image body i coin) m)
    (held : Reserved H m) :
    HeldTx permissions H stack m Core.Legacy.transaction body := by
  have layout := Core.Legacy.bodyAt (Core.Legacy.kept limits keep) limits
  exact {
    object := Core.Legacy.Object.loaded (ok := CoreSpend.Held permissions H m)
      (z := (0#64, stack.2)) (sp := stack.1) (Core.Legacy.kept limits keep) limits
      fun a n lo hi =>
        foreign held (interval (by omega) fun _ low high => .inr (.inl ⟨by omega, by omega⟩))
          (by omega) (by omega)
    even := by decide
    inputsEven := by
      rw [layout.inputStart]
      decide
    outputsEven := by
      erw [layout.outputStart]
      decide }

/-- The constants of the signature hash. -/
theorem constants (small : pk.length ≤ 10000) (held : Reserved H (memory m empty sig pk)) :
    HashHeld permissions H stack (memory m empty sig pk) where
  thirteen := foreign held (readable (by decide)) (by decide) (by decide)
  inputInverse := constant (j := imageIndex coreRV64InverseThirteenBase) small rfl
    (by decide) (by decide) (by decide) (by decide)
  five := foreign held (readable (by decide)) (by decide) (by decide)
  outputInverse := constant (j := imageIndex coreRV64InverseFiveBase) small rfl
    (by decide) (by decide) (by decide) (by decide)
  oneSlot := foreign held (readable (by decide)) (by decide) (by decide)
  oneEntry := field (j := imageIndex coreRV64LegacyOneSlotBase) small rfl (by decide)
  one := image (j := imageIndex coreRV64LegacyOneBase) small rfl (by decide +kernel)
  oneRange := foreign held (readable (by decide)) (by decide) (by decide)

/-- The curve functions and their context belong to the caller. -/
theorem library (small : pk.length ≤ 10000) (held : Reserved H (memory m empty sig pk)) :
    SecpHeld permissions H stack (memory m empty sig pk) where
  mapped := curve small
  entryOwn := held.owned (by decide)
  entryAway := apart (.inr (by decide)) (by decide)
  slotOwn := held.owned (by decide)
  slotAway := apart (.inr (by decide)) (by decide)
  own := held.owned (by decide +kernel)
  away := apart (.inr (by decide +kernel)) (by decide +kernel)

/-- The method table of the checker names Core's two timelock checks. -/
theorem timelockMethods (small : pk.length ≤ 10000) (held : Reserved H (memory m empty sig pk)) :
    TimelockMethods permissions H stack (memory m empty sig pk)
      (coreRV64TransactionCheckerVTableBase + 16) where
  lockTime := field (j := imageIndex (coreRV64TransactionCheckerVTableBase + 32)) small rfl
    (by decide)
  lockTimeRead := access (by decide) (by decide)
  sequence := field (j := imageIndex (coreRV64TransactionCheckerVTableBase + 40)) small rfl
    (by decide)
  sequenceRead := access (by decide) (by decide)
  own := held.owned (by decide)
  away := apart (.inr (by decide)) (by decide)

/-- The checker and the transaction. -/
theorem spend {ctx : Script.CheckContext} {coin : Coin} (small : pk.length ≤ 10000)
    (limits : Spend.TxLimits ctx.tx.body) (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63)
    (held : Reserved H (memory (Core.Legacy.image ctx.tx.body ctx.index coin) empty sig pk))
    (plain : ctx.cache = none := by rfl) :
    VerifySpend permissions H lib stack
      (memory (Core.Legacy.image ctx.tx.body ctx.index coin) empty sig pk)
      (call flags sig pk items) (coreRV64TransactionCheckerVTableBase + 16)
      Core.Legacy.transaction 0 ctx flags := by
  have keep : Tokenizer.Keeps Core.Legacy.region (Core.Legacy.image ctx.tx.body ctx.index coin)
      (memory (Core.Legacy.image ctx.tx.body ctx.index coin) empty sig pk) :=
    Core.LongUnlock.keeps (Core.Legacy.Loader.keeps (available small))
  have fields := (Core.Legacy.fields (coin := coin) limits (List.getElem?_eq_getElem valid) keep).1
  exact {
    spend := {
      kind := .generic plain (field
        (j := imageIndex (coreRV64TransactionCheckerVTableBase + 64)) small rfl (by decide))
      object := {
        read := readable (a := 0x4800) (by decide)
        even := (by decide : (0x4800 : Word).toNat % 8 = 0)
        own := held.owned (a := 0x4800) (by decide)
        away := apart (a := 0x4800) (.inl (by decide)) (by decide)
        method := field (a := 0x4800) (j := 2) small rfl (by decide)
        tx := fields.txPtr
        index := fields.index
        amount := by
          erw [fields.amountValue]
          exact amount
        cache := fields.cache
        entryRead := access (by decide) (by decide)
        entryOwn := held.owned (by decide)
        entryAway := apart (.inr (by decide)) (by decide) }
      transaction := transaction limits keep held
      valid := valid
      amount := fun no => by cases no
      cached := fun no => by cases no
      constants := constants small held
      secp := library small held }
    entry := field (j := imageIndex (coreRV64TransactionCheckerVTableBase + 16)) small rfl
      (by decide)
    entryRead := access (by decide) (by decide)
    entryOwn := held.owned (by decide)
    entryAway := apart (.inr (by decide)) (by decide)
    timelocks := timelockMethods small held
    flagsArg := rfl }

/-- The vectors for true and false. -/
theorem answers (held : Reserved H (memory m empty sig pk)) (small : pk.length ≤ 10000) :
    Answers permissions H stack (memory m empty sig pk) := by
  intro bit
  cases bit with
  | false =>
    refine ⟨0, ?_, readable (by decide), held.owned (by decide), apart (.inr (by decide))
      (by decide), ⟨by decide, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩, held.owned (by decide),
      apart (.inl (by decide)) (by decide)⟩
    exact {
      first := field (j := imageIndex coreRV64FalseVector) small rfl (by decide)
      last := field (j := imageIndex (coreRV64FalseVector + 8)) small rfl (by decide)
      stop := field (j := imageIndex (coreRV64FalseVector + 16)) small rfl (by decide)
      fits := le_rfl
      small := by decide
      null := by decide
      data := rfl }
  | true =>
    refine ⟨truthByte, ?_, readable (by decide), held.owned (by decide),
      apart (.inr (by decide)) (by decide), readable (by decide), held.owned (by decide),
      apart (.inl (by decide)) (by decide)⟩
    exact {
      first := field (j := imageIndex coreRV64TrueVector) small rfl (by decide)
      last := field (j := imageIndex (coreRV64TrueVector + 8)) small rfl (by decide)
      stop := field (j := imageIndex (coreRV64TrueVector + 16)) small rfl (by decide)
      fits := le_rfl
      small := by decide
      null := by decide
      data := ShaReply.reads rfl (by decide) fun j lt => by
        have byte := image (m := m) (empty := empty) (sig := sig)
          (j := imageIndex truthByte) small rfl (by decide) j lt
        obtain rfl : j = 0 := Nat.lt_one_iff.mp lt
        exact byte }

/-- A static number. -/
theorem number {v : Word} {j : Nat} (held : Reserved H (memory m empty sig pk))
    (small : pk.length ≤ 10000) (listed : (parts empty pk)[j]? = some (.field a v))
    (place : 0x282d4 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x1000000) (even : a.toNat % 8 = 0) :
    StaticWord permissions H stack (memory m empty sig pk) a 8 v :=
  ⟨field small listed (by omega), access even place.2 (by omega), held.owned (by omega),
    apart (.inr place.1) (by omega)⟩

/-- The functions, the tables and the numbers behind the arithmetic opcodes. -/
theorem numeric (held : Reserved H (memory m empty sig pk)) (small : pk.length ≤ 10000) :
    Numeric permissions H stack (memory m empty sig pk) where
  serialize := writer small
  move := mover small
  table := image (j := imageIndex coreRV64NumberDispatchBase) small rfl (by decide +kernel)
  tableRead := readable (by decide)
  tableOwned := held.owned (by decide +kernel)
  tableAway := apart (.inr (by decide)) (by decide +kernel)
  zero := number (j := imageIndex coreRV64NumberZero) held small rfl (by decide) (by decide)
  one := number (j := imageIndex coreRV64NumberOne) held small rfl (by decide) (by decide)

/-- The outside functions and the tables behind the opcodes. -/
theorem services (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair) (held : Reserved H (memory m empty sig pk))
    (small : pk.length ≤ 10000) :
    Services permissions H lib stack (memory m empty sig pk) encode pair where
  sha := functions.sha
  short := functions.short
  compare := functions.compare
  secp := functions.secp
  faithful := faithful
  answers := answers held small
  table := image (j := imageIndex coreRV64EvalDispatchBase) small rfl (by decide +kernel)
  tableRead := readable (by decide)
  tableOwned := held.owned (by decide +kernel)
  tableAway := apart (.inr (by decide)) (by decide +kernel)
  helpers := helpers small
  timelocks := timelockCode small
  numeric := numeric held small
  guards := functions.guards
  statics := by
    simp only [staticGuards, List.forall_mem_cons]
    exact ⟨static (j := imageIndex coreRV64ZeroGuard) held small rfl (by decide) (by decide)
        (by decide) (by decide) (by decide),
      static (j := imageIndex coreRV64OneGuard) held small rfl (by decide) (by decide)
        (by decide) (by decide) (by decide),
      static (j := imageIndex coreRV64FalseGuard) held small rfl (by decide) (by decide)
        (by decide) (by decide) (by decide),
      static (j := imageIndex coreRV64TrueGuard) held small rfl (by decide) (by decide)
        (by decide) (by decide) (by decide), by simp⟩

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
