import BtcLean.Impl.ISA.GoEarlier
import BtcLean.Impl.ISA.RV64.EngineLateBlocks
import BtcLean.Impl.ISA.RV64.FetchAll
import BtcLean.Impl.ISA.RV64.SigHashesRun

/-!
  # What NewEngine needs to compute the signature hashes on RV64

  A caller that passes no cached hashes supplies the code of fetchPrevOuts and
  newTxSigHashes, a fetcher that finds every spent output, and the services that
  both functions call.

  Checked claims:
  * These supplies stay valid while the inputs keep their values.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.SigHashes (BodyTools)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {A : StackArea} {I J : Word → Prop}
  {start m : Memory} {e fee most : Nat} {tx itab obj method q g : Word}
  {answer : OutPoint → Option TxOut} {outs : List TxOut}

namespace FetchAll

/-- The arguments of fetchPrevOuts stay valid while the inputs keep their
values. -/
theorem Given.now (h : Given p lib H I start e fee most tx itab obj method answer outs)
    (f : GoFrame p H A g I start m) :
    Given p lib H I m e fee most tx itab obj method answer outs := by
  have byte : ∀ x, p.readable x ∧ I x → m x = start x := fun x mem => f.same x mem.2
  exact {
    code := ⟨h.code.1, h.code.2.1, h.code.now f⟩
    barrier := ⟨h.barrier.1, (TxRead.Spans.keep byte h.barrier.1).trans h.barrier.2⟩
    whole := h.whole.now f
    some := h.some
    slot := ⟨h.slot.1, (TxRead.Spans.keep byte h.slot.1).trans h.slot.2.1, h.slot.2.2⟩
    fetches := fun s out enter => h.fetches s out
      { enter with frame := enter.frame.earlier f.same }
    found := by
      rw [h.whole.same f]
      exact h.found }

end FetchAll

namespace NewEngine

/-- The supplies for a caller that passes no cached hashes. The fetcher `obj`
has the interface table `itab`, and it finds the outputs `outs` for the inputs of
the transaction at `tx`. Each call may use `e` bytes of stack and takes at most
`fee` from the heap. A hashed message has at most `most` bytes. -/
structure HashSupplies (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (start : Memory) (e fee most : Nat) (tx itab obj method : Word)
    (answer : OutPoint → Option TxOut) (outs : List TxOut) : Prop where
  /-- The code of fetchPrevOuts, the transaction and the fetcher. -/
  given : FetchAll.Given p lib H I start e fee most tx itab obj method answer outs
  /-- The runtime makes the table of outputs. -/
  rows : FetchAll.MakesRows p lib H e
  /-- The jump to the function that makes it. -/
  hops : Linked p I start (btcdRV64MakeSliceTrampolineBase, btcdRV64MakeSliceTrampoline)
  /-- That function. -/
  make : Linked p I start (btcdRV64MakeSliceBase, btcdRV64MakeSlice)
  /-- The type of its entries. -/
  type : Constant p I start FetchAll.rowType
  /-- The code and the services of newTxSigHashes. -/
  tools : BodyTools p lib H I start e fee most
  /-- The code of NewEngine. -/
  engine : Linked p I start engineCode
  /-- The bytes of the outputs. -/
  outputs : (encodeElems (TxRead.body start tx).outputs.val).length ≤ most
  /-- The bytes of the outpoints. -/
  points : (encodeElems (RV64.SigHashes.points start tx)).length ≤ most
  /-- The bytes of the sequence numbers. -/
  numbers : (encodeElems (RV64.SigHashes.numbers start tx)).length ≤ most
  /-- The bytes of the spent amounts. -/
  amounts : (encodeElems (outs.map TxOut.value)).length ≤ most
  /-- The bytes of the spent scripts. -/
  scripts : (encodeElems (outs.map TxOut.scriptPubKey)).length ≤ most

namespace HashSupplies

/-- The tools of newTxSigHashes for a caller with more inputs. -/
theorem wider (h : HashSupplies p lib H I start e fee most tx itab obj method answer outs)
    (f : GoFrame p H A g I start m) :
    BodyTools p lib H (fun x => I x ∨ J x) m e fee most where
  tools := h.tools.tools.widen f
  code := h.tools.code.widen f
  compares := h.tools.compares.widen f
  type := h.tools.type.widen f
  makes := h.tools.makes

/-- The supplies stay valid while the inputs keep their values. -/
theorem now (h : HashSupplies p lib H I start e fee most tx itab obj method answer outs)
    (f : GoFrame p H A g I start m) :
    HashSupplies p lib H I m e fee most tx itab obj method answer outs := by
  have body := h.given.whole.same f
  have tools := h.wider (J := fun _ => False) f
  rw [show (fun x => I x ∨ False) = I from funext fun _ => or_false _] at tools
  refine ⟨h.given.now f, h.rows, ⟨h.hops.1, h.hops.2.1, h.hops.now f⟩,
    ⟨h.make.1, h.make.2.1, h.make.now f⟩, ⟨h.type.1, h.type.2.1, h.type.now f⟩, tools,
    ⟨h.engine.1, h.engine.2.1, h.engine.now f⟩, by rw [body]; exact h.outputs,
    by rw [RV64.SigHashes.points, body]; exact h.points,
    by rw [RV64.SigHashes.numbers, body]; exact h.numbers, h.amounts, h.scripts⟩

/-- With the table of the spent outputs, newTxSigHashes gets what it needs. -/
theorem inputs (h : HashSupplies p lib H I start e fee most tx itab obj method answer outs)
    (f : GoFrame p H A g I start m) (even : q.toNat % 8 = 0)
    (rows : SpentTable (fun x => p.readable x ∧ J x) m q outs most) :
    RV64.SigHashes.Inputs p (fun x => I x ∨ J x) m tx q (word outs.length) outs most := by
  have h := h.now f
  have wide : ∀ x, p.readable x ∧ I x → p.readable x ∧ (I x ∨ J x) :=
    fun _ mem => ⟨mem.1, .inl mem.2⟩
  have tx := h.given.whole
  exact ⟨⟨RV64.Legacy.spans_mono wide tx.spans, tx.lined, tx.full, tx.short⟩,
    rows.kept fun _ mem => ⟨⟨mem.1, .inr mem.2⟩, rfl⟩, even, h.given.size, rfl, h.outputs, h.points,
    h.numbers, h.amounts, h.scripts⟩

end HashSupplies

end NewEngine

end BtcLean.Impl.ISA.RV64
