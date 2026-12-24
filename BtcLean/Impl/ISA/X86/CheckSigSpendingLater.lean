import BtcLean.Impl.ISA.X86.CheckSigSpending

/-!
  # The spend at a later point of a caller on x86-64

  VerifyScript and EvalScript change only their stack and new storage. The
  objects of the spend belong to an outer caller, so they are the same when
  EvalScript calls EvalChecksig.

  Checked claims:
  * `Spending.later`: the objects hold at the later point, for any part of
    the stack.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SigVersion SpendContext)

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

/-- The whole spend at the later point. -/
theorem Spending.later (h : Spending p H S base checker table tx cache ctx version)
    (write : UserSpan p.writable S.1 S.2) (work : HeapWork H S base m mine k) (part : Part T S) :
    Spending p H T m checker table tx cache ctx version where
  object := h.object.later work part
  transaction := h.transaction.move (heldLater work part)
  valid := h.valid
  amount v := (h.object.field work 24 8 (by decide)).trans (h.amount v)
  cached v := (h.cached v).move (heldLater work part)
  one := work.keeps.mapped (fun i lt => (h.oneRange.1.2 i lt).2)
    (Clear.single (outside h.oneRange).reads) h.one
  oneRange := (heldLater work part).range _ _ h.oneRange
  secp := ⟨h.secp.mapped.work write h.secp.slotOwn h.secp.slotAway h.secp.own h.secp.away work,
    fun i lt => work.old (h.secp.slotOwn i lt), h.secp.slotAway.mono part,
    fun i lt => work.old (h.secp.own i lt), h.secp.away.mono part⟩

end BtcLean.Impl.ISA.X86.CheckSig
