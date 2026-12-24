import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCountLive

/-!
  # The RV64 count call in the reached transaction

  The vector endpoints belong to the same input body used by
  SignatureHash. The version write never changes those endpoints.
  No caller chooses the value passed to the count encoder.

  Checked claims:
  * Each continuation at +254 reaches the bounded count call.
  * The full vector count survives in its register and local slot.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {body : TxBody} {method : UInt8} {i n : Nat}

open Script.Sighash (anyoneCanPay)
open Core.Legacy (inputCount inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn} {script : List UInt8}

/-- A checked path reaches the CompactSize writer with the exact
active count, its saved caller and the four preceding bytes. -/
structure CountSite (body : TxBody) (i : Nat) (method : UInt8)
    (entry s t : State) : Prop where
  /-- The count writer follows the actual returned version write. -/
  path : CheckedTrace permissions s t
  /-- The receiver and the caller still describe this transaction. -/
  live : Live entry i method (Codec.encode body.version) t
  /-- The effective count, link, permissions and guard satisfy the helper. -/
  call : CompactEntry (Codec.encode body.version) (inputCount body method.toUInt32)
    (countLink method) t
  /-- The full-vector branch has a nonempty input register and matching spill. -/
  full : anyoneCanPay method.toUInt32 = false →
    t.regs 18 = word body.inputs.val.length ∧
    readLE t.mem (hashFrame + 24) 8 = word body.inputs.val.length

/-- The first post-version branch passes the original vector count or
one to the linked serializer for the same selected transaction. -/
theorem AtCount.call (h : AtCount tx.body i method s t)
    (image : ScriptImage (supplied := caller tx i coin) script s.mem)
    (guard : readLE s.mem 0x6028 8 = 0xc0ffee) (size : script.length ≤ 10000)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input) :
    ∃ u, CountSite tx.body i method s t u := by
  let supplied := caller tx i coin
  obtain ⟨pc, flag, stride, live⟩ := h
  have current := live.writes.image image
  obtain ⟨mapped, ex⟩ := current.signatureHash size
  have view := (Core.Legacy.fields limits selected (current.keepsCaller size)).2.toHeaderAt
  have valid : i < tx.body.inputs.val.length := (List.getElem?_eq_some_iff.mp selected).choose
  have bound := (countBounds limits valid method).2
  obtain ⟨u, run, atEntry, link, ptr, count, same, saved, mem⟩ :=
    countCall mapped ex live.top live.receiver live.sources.2 flag stride view limits
  rw [← pc] at run
  have next : Live s i method (Codec.encode tx.body.version) u := by
    apply live.count
    · intro j hj
      apply same
      simp only [List.mem_cons, List.not_mem_nil, or_false] at *
      omega
    rw [mem]
    exact countMem_frame _ _ _
  refine ⟨u, run, next, ⟨atEntry, next.top, ⟨link, countLink_access ex method⟩, ⟨ptr, count⟩,
    by omega, next.stream, ?_, next.writes.guard guard⟩, ?_⟩
  · change 4 + 5 < 2 ^ 64
    decide
  intro all
  refine ⟨saved all, ?_⟩
  rw [mem, countMem, all, ite_eq_right (by decide), Scan.read_eight]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
