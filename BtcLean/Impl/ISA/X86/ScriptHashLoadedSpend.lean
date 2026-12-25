import BtcLean.Impl.ISA.Core.LegacyLoadedObject
import BtcLean.Impl.ISA.X86.InterpreterServices
import BtcLean.Impl.ISA.X86.InterpreterTimelockMethods
import BtcLean.Impl.ISA.X86.ScriptHashLoadedCall
import BtcLean.Impl.ISA.X86.ScriptHashLoadedHelpers
import BtcLean.Impl.ISA.X86.ScriptHashOutside
import BtcLean.Impl.ISA.X86.ScriptHashSpend

/-!
  # The transaction and the static values in the concrete memory

  The loader puts the fields of the transaction that a legacy digest reads
  at 0x2400000 and the constants of Bitcoin Core at their linked addresses.

  Checked claims:
  * The checker names the transaction and the input that it checks.
  * Its method table names Core's two timelock checks.
  * The jump tables, the two answers, the two numbers and their guards are
    initialised.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.CheckSig (Held)
open BtcLean.Impl.ISA.X86.Interpreter
open BtcLean.Secp256k1 (Point)
open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open Verify.SequencePool (permissions imageIndex readable)
open Verify.SequencePool.KeyHash (flagMemory)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {lib : Library} {m : Memory} {flags : Script.Flags}
  {empty : Bool} {sig pk : List UInt8} {items : List (List UInt8)} {a : Word} {n : Nat}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The method table names Core's two timelock checks. -/
theorem timelocks (small : pk.length ≤ 10000)
    (held : Reserved H (flagMemory (carried m) empty sig pk)) :
    TimelockMethods permissions H stack (flagMemory (carried m) empty sig pk)
      coreAMD64TransactionCheckerSlot where
  lockTime := carriedField (j := 11) small rfl
  sequence := carriedField (j := 12) small rfl
  read := Verify.SequencePool.readable (by decide)
  own := held.owned (by decide)
  away := apart (.inr (by decide)) (by decide)

/-- The caller holds each range between the stack and the heap. -/
theorem foreign (held : Reserved H m) (lo : 0x2a000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x4500000) :
    StackBlock.Foreign (Held permissions H m) (0#64, stack.2) stack.1 a n := by
  refine ⟨⟨by omega, fun j lt => ?_⟩, ?_⟩
  · have at_ : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine ⟨⟨by omega, ?_⟩, held _ (by omega)⟩
    change (a + BitVec.ofNat 64 j).toNat < 0x90000000
    omega
  unfold StackBlock.Away
  rw [BitVec.add_zero]
  exact separate (by decide) (by omega) (.inl (le_trans (by decide) lo))

/-- The method table names Core's two timelock checks. -/
theorem timelocks (small : pk.length ≤ 10000)
    (held : Reserved H (flagMemory (carried m) empty sig pk)) :
    TimelockMethods permissions H stack (flagMemory (carried m) empty sig pk)
      coreAMD64TransactionCheckerSlot where
  lockTime := carriedField (j := 11) small rfl
  sequence := carriedField (j := 12) small rfl
  read := readable (by decide)
  own := held.owned (by decide)
  away := apart (.inr (by decide)) (by decide)

/-- The checker and the transaction. -/
theorem spend {ctx : Script.SpendContext} {coin : Coin} (short : sig.length ≤ 3840)
    (small : pk.length ≤ 10000) (limits : Spend.TxLimits ctx.tx.body)
    (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63)
    (held : Reserved H
      (flagMemory (carried (Core.Legacy.image ctx.tx.body ctx.index coin)) empty sig pk)) :
    VerifySpend permissions H stack
      (flagMemory (carried (Core.Legacy.image ctx.tx.body ctx.index coin)) empty sig pk)
      (call flags sig pk items) coreAMD64TransactionCheckerSlot Core.Legacy.transaction 0 ctx
      flags := by
  have entry := (Verify.SequencePool.KeyHash.flagMemory.entry
    (carried (Core.Legacy.image ctx.tx.body ctx.index coin)) empty flags short small).keep
  have keep : Tokenizer.Keeps Core.Legacy.region _ _ := fun a inside =>
    (entry a inside).trans (carriedKeeps a inside)
  have fields := (Core.Legacy.fields (coin := coin) limits (List.getElem?_eq_getElem valid) keep).1
  exact {
    spend := {
      object := {
        read := readable (a := 0x4800) (by decide)
        own := held.owned (a := 0x4800) (by decide)
        away := apart (a := 0x4800) (.inl (by decide)) (by decide)
        method := field (a := 0x4800) (j := 5) small rfl (by decide)
        tx := fields.txPtr
        index := fields.index
        amount := by
          erw [fields.amountValue]
          exact amount
        cache := fields.cache
        entryRead := readable (by decide)
        entryOwn := held.owned (by decide)
        entryAway := apart (.inr (by decide)) (by decide)
        entry := field (j := imageIndex (coreAMD64TransactionCheckerSlot + 48)) small rfl
          (by decide) }
      transaction := Core.Legacy.Object.loaded (Core.Legacy.kept limits keep) limits
        fun a n lo hi => foreign held (by omega) (by omega)
      valid := valid
      amount := fun no => by cases no
      cached := fun no => by cases no
      one := image (j := imageIndex coreAMD64LegacyOneBase) small rfl (by decide +kernel)
      oneRange := foreign held (by decide) (by decide)
      secp := {
        mapped := curve small
        slotOwn := held.owned (by decide)
        slotAway := apart (.inr (by decide)) (by decide)
        own := held.owned (by decide +kernel)
        away := apart (.inr (by decide +kernel)) (by decide +kernel) } }
    entry := field (j := imageIndex coreAMD64TransactionCheckerSlot) small rfl (by decide)
    entryRead := readable (by decide)
    entryOwn := held.owned (by decide)
    entryAway := apart (.inr (by decide)) (by decide)
    timelocks := timelocks small held
    flagsArg := rfl }

/-- One guard of a static value. -/
private theorem guard (held : Reserved H (flagMemory m empty sig pk)) (small : pk.length ≤ 10000)
    (listed : (Verify.SequencePool.parts pk)[imageIndex a]? = some (.field a 1))
    (place : 0x2a000 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x4000000) :
    readLE (flagMemory m empty sig pk) a 1 = 1 ∧ UserSpan permissions.readable a 1 ∧
      H.Owned (flagMemory m empty sig pk) a 1 ∧ Apart stack (a, 1) :=
  ⟨firstByte (field small listed (by omega)), readable (by omega), held.owned (by omega),
    apart (.inr (by omega)) (by omega)⟩

/-- The vectors for true and false. -/
theorem answers (held : Reserved H (flagMemory m empty sig pk)) (small : pk.length ≤ 10000) :
    Answers permissions H stack (flagMemory m empty sig pk) := by
  intro bit
  cases bit with
  | false =>
    refine ⟨0, ?_, readable (by decide), held.owned (by decide), apart (.inr (by decide))
      (by decide), readable (by decide), held.owned (by decide), apart (.inl (by decide))
      (by decide)⟩
    exact {
      first := field (j := imageIndex coreAMD64FalseVector) small rfl (by decide)
      last := field (j := imageIndex (coreAMD64FalseVector + 8)) small rfl (by decide)
      stop := field (j := imageIndex (coreAMD64FalseVector + 16)) small rfl (by decide)
      fits := le_rfl
      small := by decide
      null := by decide
      data := rfl }
  | true =>
    refine ⟨Verify.SequencePool.truthByte, ?_, readable (by decide), held.owned (by decide),
      apart (.inr (by decide)) (by decide), readable (by decide), held.owned (by decide),
      apart (.inr (by decide)) (by decide)⟩
    exact {
      first := field (j := imageIndex coreAMD64TrueVector) small rfl (by decide)
      last := field (j := imageIndex (coreAMD64TrueVector + 8)) small rfl (by decide)
      stop := field (j := imageIndex (coreAMD64TrueVector + 16)) small rfl (by decide)
      fits := le_rfl
      small := by decide
      null := by decide
      data := ShaReply.reads rfl (by decide) fun j lt => by
        have byte := image (m := m) (empty := empty) (sig := sig)
          (j := imageIndex Verify.SequencePool.truthByte) small rfl (by decide) j lt
        obtain rfl : j = 0 := Nat.lt_one_iff.mp lt
        exact byte }

/-- The functions, the tables and the numbers of the arithmetic opcodes. -/
theorem numeric (held : Reserved H (flagMemory (carried m) empty sig pk))
    (small : pk.length ≤ 10000) :
    Numeric permissions H stack (flagMemory (carried m) empty sig pk) := by
  have data (a : Word) (n : Nat) (place : 0x2a000 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000000) :
      ProgramData permissions H stack (flagMemory (carried m) empty sig pk) a n :=
    ⟨readable (by omega), held.owned (by omega), apart (.inr (by omega)) (by omega)⟩
  exact {
    serialize := image (j := imageIndex coreAMD64ScriptNumBase) small rfl (by decide +kernel)
    serializeRun := Verify.SequencePool.executable (by decide +kernel) (by decide +kernel)
    move := image (j := imageIndex coreAMD64StackMoveBase) small rfl (by decide +kernel)
    moveRun := Verify.SequencePool.executable (by decide +kernel) (by decide +kernel)
    table := numberTables small
    tableData := data _ _ (by decide +kernel)
    zero := carriedField (j := 14) small rfl
    zeroData := data _ _ (by decide)
    one := carriedField (j := 13) small rfl
    oneData := data _ _ (by decide) }

/-- The outside functions and the tables behind the opcodes. -/
theorem services (functions : Outside permissions H lib encode pair)
    (faithful : Faithful encode pair) (held : Reserved H (flagMemory (carried m) empty sig pk))
    (small : pk.length ≤ 10000) :
    Services permissions H lib stack (flagMemory (carried m) empty sig pk) encode pair where
  sha := functions.sha
  ripemd := functions.ripemd
  compare := functions.compare
  secp := functions.secp
  faithful := faithful
  answers := answers held small
  table := image (j := imageIndex coreAMD64EvalDispatchBase) small rfl (by decide +kernel)
  tableRead := readable (by decide)
  tableOwned := held.owned (by decide +kernel)
  tableAway := apart (.inr (by decide)) (by decide +kernel)
  helpers := helpers small
  statics := by
    simp only [staticGuards, List.forall_mem_cons]
    exact ⟨guard held small rfl (by decide), guard held small rfl (by decide),
      guard held small rfl (by decide), guard held small rfl (by decide), by simp⟩
  numeric := numeric held small

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
