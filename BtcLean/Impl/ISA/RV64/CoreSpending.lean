import BtcLean.Impl.ISA.RV64.CoreCheckerObject
import BtcLean.Impl.ISA.RV64.CoreLegacyDigest
import BtcLean.Impl.ISA.RV64.CoreSecpHeld
import BtcLean.Script.Spend.SpendContext

/-!
  # The caller's spend as RV64 EvalChecksig finds it

  The interpreter passes a checker object. It refers to the transaction,
  the input index, the amount and the prepared transaction hashes. The
  objects belong to the caller and lie outside the helper's stack.

  Checked claims:
  * The amount and the prepared hashes are needed for BIP143 only.
  * The objects hold at a later point of a caller, for any part of the
    stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SigVersion SpendContext)

/-- The objects of one spend outside the helper's stack `S`. -/
structure Spending (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (checker table tx cache : Word) (ctx : SpendContext) (version : SigVersion) : Prop where
  /-- The checker with its method table. -/
  object : CheckerObject p H S base checker table tx (word ctx.index) cache
  /-- The transaction with all of its records. -/
  transaction : HeldTx p H S base tx ctx.tx.body
  /-- The index names an input. -/
  valid : ctx.index < ctx.tx.body.inputs.val.length
  /-- The amount of the spent output. -/
  amount : version = .witnessV0 → readLE base (checker + 24#64) 8 = ctx.amount.toBitVec
  /-- The prepared transaction hashes. -/
  cached : version = .witnessV0 →
    Core.Bip143.Cached (Held p H base) (0#64, S.2) S.1 base cache ctx.tx.body
  /-- The constants of the digest function. -/
  constants : HashHeld p H S base
  /-- The secp256k1 functions and their context. -/
  secp : SecpHeld p H S base

variable {p : Permissions} {H : Heap (Data p)} {S T : Word × Nat} {base m : Memory}
  {checker table tx cache index a : Word} {mine : List (Word × Nat)} {k n : Nat}
  {ctx : SpendContext} {version : SigVersion}

/-- A range outside the whole stack is apart from it. -/
private theorem outside {ok : Word → Prop} (own : StackBlock.Foreign ok (0#64, S.2) S.1 a n) :
    Apart S (a, n) := by
  have := Apart.of_reads (r := (a, n)) own.2
  rwa [BitVec.add_zero] at this

/-- What an outer caller owns is unchanged. -/
private theorem heldLater (work : HeapWork H S base m mine k) (part : Part T S) :
    Core.Moves (Held p H base) (0#64, S.2) S.1 base (Held p H m) (0#64, T.2) T.1 m := by
  refine ⟨fun a n own => ⟨⟨own.1.1, fun i lt => ⟨(own.1.2 i lt).1, work.old (own.1.2 i lt).2⟩⟩, ?_⟩,
    fun a own => ?_⟩
  · have := ((outside own).mono part).reads
    change StackBlock.Away (0#64, T.2) T.1 a n
    unfold StackBlock.Away
    rwa [BitVec.add_zero]
  · have taken : H.Owned base a 1 := fun i lt => (own.1.2 i lt).2
    simpa using work.keeps.byte taken (Clear.single (outside own).reads) (Nat.lt_succ_self 0)

/-- The checker object at the later point. -/
theorem CheckerObject.later (h : CheckerObject p H S base checker table tx index cache)
    (work : HeapWork H S base m mine k) (part : Part T S) :
    CheckerObject p H T m checker table tx index cache where
  read := h.read
  even := h.even
  own i lt := work.old (h.own i lt)
  away := h.away.mono part
  method := by simpa using (h.field work 0 8 (by decide)).trans (by simpa using h.method)
  tx := (h.field work 8 8 (by decide)).trans h.tx
  index := (h.field work 20 4 (by decide)).trans h.index
  amount := by
    rw [show readLE m (checker + 24#64) 8 = _ from h.field work 24 8 (by decide)]
    exact h.amount
  cache := (h.field work 32 8 (by decide)).trans h.cache
  entryRead := h.entryRead
  entryOwn i lt := work.old (h.entryOwn i lt)
  entryAway := h.entryAway.mono part
  entry := (work.read h.entryOwn h.entryAway.reads).trans h.entry

/-- The constants at the later point. -/
theorem HashHeld.later (h : HashHeld p H S base) (work : HeapWork H S base m mine k)
    (part : Part T S) : HashHeld p H T m :=
  have go := heldLater work part
  ⟨go.range _ _ h.thirteen, (go.read h.thirteen).trans h.inputInverse, go.range _ _ h.five,
    (go.read h.five).trans h.outputInverse, go.range _ _ h.oneSlot,
    (go.read h.oneSlot).trans h.oneEntry, fun i lt => (go.at_ h.oneRange lt).trans (h.one i lt),
    go.range _ _ h.oneRange⟩

/-- The transaction at the later point. -/
theorem HeldTx.later {body : TxBody} (h : HeldTx p H S base tx body)
    (work : HeapWork H S base m mine k) (part : Part T S) : HeldTx p H T m tx body :=
  have go := heldLater work part
  ⟨h.object.move go, h.even, (go.read (h.object.header.head 8 (by decide))) ▸ h.inputsEven,
    (go.read (h.object.header.field 24 8 (by decide))) ▸ h.outputsEven⟩

/-- The whole spend at the later point. -/
theorem Spending.later (h : Spending p H S base checker table tx cache ctx version)
    (write : Span p.writable S.1 S.2) (work : HeapWork H S base m mine k) (part : Part T S) :
    Spending p H T m checker table tx cache ctx version where
  object := h.object.later work part
  transaction := h.transaction.later work part
  valid := h.valid
  amount v := (h.object.field work 24 8 (by decide)).trans (h.amount v)
  cached v := (h.cached v).move (heldLater work part)
  constants := h.constants.later work part
  secp := ⟨h.secp.mapped.work write h.secp.entryOwn h.secp.entryAway h.secp.slotOwn
      h.secp.slotAway h.secp.own h.secp.away work,
    fun i lt => work.old (h.secp.entryOwn i lt), h.secp.entryAway.mono part,
    fun i lt => work.old (h.secp.slotOwn i lt), h.secp.slotAway.mono part,
    fun i lt => work.old (h.secp.own i lt), h.secp.away.mono part⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
