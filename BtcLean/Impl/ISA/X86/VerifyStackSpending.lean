import BtcLean.Impl.ISA.Core.LegacyLoadedObject
import BtcLean.Impl.ISA.X86.CheckSigSpending
import BtcLean.Impl.ISA.X86.VerifyStackRequest

/-!
  # The transaction at the x86-64 interpreter's call

  The caller loads the checker and the legacy projection of the transaction
  before VerifyScript starts. Nothing before EvalChecksig writes to them.

  Checked claims:
  * The checker names the original transaction and input.
  * The transaction, the constant digest and the secp256k1 context are in use
    and lie outside the helper's stack.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (headers)
open KeyHash (flagMemory)
open StackItems (Items)
open CheckSig (stackRange Spending Held)

variable {flags : Script.Flags} {pk key signature sig : List UInt8} {m : Memory}
  {s z u : State} {p q a : Word} {items : Items} {capacity next i : Nat} {empty : Bool}
  {H : Heap (Data permissions)} {body : TxBody} {coin : Coin}

/-- A range of the caller's memory above the stacks is held by the caller. -/
theorem foreign {n : Nat} (held : Reserved H m) (lo : 0x2a000 ≤ a.toNat)
    (hi : a.toNat + n ≤ 0x4500000) :
    StackBlock.Foreign (Held permissions H m) (0#64, (stackRange helperStack).2)
      (stackRange helperStack).1 a n := by
  refine ⟨⟨by omega, fun j lt => ?_⟩, ?_⟩
  · have loc : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine ⟨⟨by omega, .inl ?_⟩, held _ (by omega)⟩
    change (a + BitVec.ofNat 64 j).toNat < 0x90000000
    omega
  unfold StackBlock.Away
  rw [BitVec.add_zero]
  exact separate (by decide) (by omega) (.inl (le_trans (by decide) lo))

/-- The call keeps the checker and the transaction. -/
theorem AtCheckSig.legacy (call : AtCheckSig flags pk signature key p q next s z u)
    (lock : Lock flags pk capacity items (flagMemory m empty sig pk) s)
    (short : sig.length ≤ 3840) (small : pk.length ≤ 10000) :
    Tokenizer.Keeps Core.Legacy.region m u.mem := by
  intro a inside
  refine Eq.trans ?_ ((KeyHash.flagMemory.entry m empty flags short small).keep a inside)
  unfold Core.Legacy.region at inside
  have eq := call.source lock (a := a) (n := 1) (by omega)
    (separate (by decide) (by omega) (by
      rw [show low.toNat = 0x27538 from rfl]
      omega))
    (separate (by decide) (by omega) (by
      rw [show (registers 9).toNat = 0x4000 from rfl]
      omega))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The signature check finds the original transaction and input. -/
theorem AtCheckSig.spending {ctx : Script.SpendContext}
    (call : AtCheckSig flags pk signature key p q next s z u)
    (lock : Lock flags pk capacity items
      (flagMemory (Core.Legacy.image ctx.tx.body ctx.index coin) empty sig pk) s)
    (short : sig.length ≤ 3840) (small : pk.length ≤ 10000) (limits : Spend.TxLimits ctx.tx.body)
    (valid : ctx.index < ctx.tx.body.inputs.val.length)
    (amount : coin.output.value.toBitVec.toNat < 2 ^ 63) (held : Reserved H u.mem) :
    Spending permissions H (stackRange helperStack) u.mem (registers 8)
      coreAMD64TransactionCheckerSlot Core.Legacy.transaction 0 ctx .base := by
  let supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (Core.Legacy.image ctx.tx.body ctx.index coin) empty⟩
  have keep := call.legacy lock short small
  have fields := (Core.Legacy.fields (coin := coin) limits
    (List.getElem?_eq_getElem valid) keep).1
  have above {a : Word} {n : Nat} (hi : 0x2a000 ≤ a.toNat ∧ a.toNat + n ≤ 0x4000000) :
      readLE u.mem a n = readLE (flagMemory (Core.Legacy.image ctx.tx.body ctx.index coin)
        empty sig pk) a n :=
    call.source lock hi.2
      (separate (by decide) (by omega) (.inl (le_trans (by decide : low.toNat + 2768 ≤ 0x2a000)
        hi.1)))
      (separate (by decide) (by omega)
        (.inl (le_trans (by decide : (registers 9).toNat + 4 ≤ 0x2a000) hi.1)))
  have image {a : Word} {code : Array (BitVec 8)}
      (at' : 0x2a000 ≤ a.toNat ∧ a.toNat + code.size ≤ 0x4000000)
      (old : Mapped a code (flagMemory (Core.Legacy.image ctx.tx.body ctx.index coin)
        empty sig pk)) : Mapped a code u.mem :=
    mapped_of_reads old fun j less => by
      have loc : (a + word j).toNat = a.toNat + j := by
        rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      exact above (by omega)
  have field {a v : Word} {j : Nat} (idx : (parts pk)[j]? = some (.field a v))
      (at' : 0x2a000 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x4000000) : readLE u.mem a 8 = v :=
    (above at').trans (Core.Legacy.Loader.readField (ordered small) idx
      (Core.SplitScript.apart ⟨by omega, .inr (by omega)⟩))
  exact {
    object := {
      read := readable (by decide)
      own := held.owned (by decide)
      away := stackApart (.inl (by decide)) (by decide)
      method := (call.source lock (by decide) (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))).trans
          (Core.Legacy.Loader.readField (i := 5) (ordered small) rfl
            (Core.SplitScript.apart (by decide)))
      tx := fields.txPtr
      index := fields.index
      amount := by
        erw [fields.amountValue]
        exact amount
      cache := fields.cache
      entryRead := readable (by decide)
      entryOwn := held.owned (by decide)
      entryAway := stackApart (.inr (by decide)) (by decide)
      entry := field (j := imageIndex (coreAMD64TransactionCheckerSlot + 48)) rfl (by decide) }
    transaction := Core.Legacy.Object.loaded (Core.Legacy.kept limits keep) limits
      fun a n lo hi => foreign held (by omega) (by omega)
    valid := valid
    amount := fun no => by cases no
    cached := fun no => by cases no
    one := image (by decide) (Core.Legacy.Loader.mapped (i := imageIndex coreAMD64LegacyOneBase)
      (ordered small) rfl (Core.SplitScript.apart (by decide +kernel)))
    oneRange := foreign held (by decide) (by decide)
    secp := {
      mapped := {
        code := fun k => by
          have listed : (parts pk)[imageIndex k.base]? = some (.image k.base k.image) := by
            cases k <;> rfl
          refine ⟨image ?_ (Core.Legacy.Loader.mapped (ordered small) listed
            (Core.SplitScript.apart ?_)), ?_⟩
          · cases k <;> decide +kernel
          · cases k <;> decide +kernel
          · cases k <;> exact executable (by decide +kernel) (by decide +kernel)
        slot := field (j := imageIndex coreAMD64SecpContextSlotBase) rfl (by decide)
        slotRead := readable (by decide)
        context := image (by decide +kernel) (Core.Legacy.Loader.mapped
          (i := imageIndex coreAMD64SecpContextBase) (ordered small) rfl
            (Core.SplitScript.apart (by decide +kernel)))
        contextRead := readable (by decide +kernel) }
      slotOwn := held.owned (by decide)
      slotAway := stackApart (.inr (by decide)) (by decide)
      own := held.owned (by decide +kernel)
      away := stackApart (.inr (by decide +kernel)) (by decide +kernel) } }

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
