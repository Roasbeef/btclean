import BtcLean.Impl.ISA.X86.EngineLateBlocks
import BtcLean.Impl.ISA.X86.FetchAll
import BtcLean.Impl.ISA.X86.FetchAllGiven
import BtcLean.Impl.ISA.X86.SigHashesRun

/-!
  # What NewEngine needs to compute the signature hashes on x86-64

  A caller that passes no cached hashes supplies the code of fetchPrevOuts and
  newTxSigHashes, a fetcher that finds every spent output, and the services that
  both functions call.

  Checked claims:
  * These supplies stay valid while the inputs keep their values.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigHashes (BodyTools points numbers)
open BtcLean.Serialize

/-- The supplies for a caller that passes no cached hashes. The fetcher `obj`
has the interface table `itab`, and it finds the outputs `outs` for the inputs of
the transaction at `tx`. Each call may use `e` bytes of stack and takes at most
`fee` from the heap. A hashed message has at most `most` bytes. For the message
with the spent scripts these bounds are `dear` and `bulk`. -/
structure HashSupplies (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (start : Memory) (e fee most dear bulk : Nat) (tx itab obj method : Word)
    (answer : OutPoint → Option TxOut) (outs : List TxOut) : Prop where
  /-- The code of fetchPrevOuts, the transaction and the fetcher. -/
  given : FetchAll.Given p lib H I start e fee most tx itab obj method answer outs
  /-- The runtime makes the table of outputs. -/
  slices : Slices p lib H e
  /-- The function that makes it. -/
  make : Linked p I start (btcdAMD64MakeSliceBase, btcdAMD64MakeSlice)
  /-- The type of its entries. -/
  type : Constant p I start (GoElement.outputPointer.base, GoElement.outputPointer.image)
  /-- The code and the services of newTxSigHashes. -/
  tools : BodyTools p lib H I start e fee most dear bulk
  /-- The code of NewEngine. -/
  engine : Linked p I start engineCode
  /-- The parts of the transaction are aligned. -/
  lined : TxRead.Aligned start tx
  /-- The bytes of the outputs. -/
  outputs : (encodeElems (TxRead.body start tx).outputs.val).length ≤ most
  /-- The bytes of the outpoints. -/
  points : (encodeElems (points start tx)).length ≤ most
  /-- The bytes of the sequence numbers. -/
  numbers : (encodeElems (numbers start tx)).length ≤ most
  /-- The bytes of the spent amounts. -/
  amounts : (encodeElems (outs.map TxOut.value)).length ≤ most
  /-- The bytes of the spent scripts. -/
  scripts : (encodeElems (outs.map TxOut.scriptPubKey)).length ≤ bulk

variable {p : Permissions} {lib : Library} {H : GoHeap} {I J : Word → Prop} {start m : Memory}
  {e fee most dear bulk : Nat} {tx itab obj method : Word} {answer : OutPoint → Option TxOut}
  {outs : List TxOut} {t : Word × Array (BitVec 8)} {q : Word}

/-- Linked code for a caller with more inputs. -/
theorem linked_wider (h : Linked p I start t) (same : ∀ x, I x → m x = start x) :
    Linked p (fun x => I x ∨ J x) m t :=
  ⟨h.1, h.2.1.mono fun _ => .inl, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩

/-- A linked constant for a caller with more inputs. -/
theorem constant_wider (h : Constant p I start t) (same : ∀ x, I x → m x = start x) :
    Constant p (fun x => I x ∨ J x) m t :=
  ⟨h.1, h.2.1.mono fun _ => .inl, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩

/-- The tools of the hash functions for a caller with more inputs. -/
theorem tools_wider (h : X86.SigHashes.Tools p lib H I start e fee most)
    (same : ∀ x, I x → m x = start x) :
    X86.SigHashes.Tools p lib H (fun x => I x ∨ J x) m e fee most :=
  { h with
    texts := fun t mem => linked_wider (h.texts t mem) same
    constants := fun t mem => constant_wider (h.constants t mem) same
    writers := h.writers.widen (fun _ => .inl) same
    sums := h.sums.widen (fun _ => .inl) same
    amounts := h.amounts.widen (fun _ => .inl) same }

private theorem none (I : Word → Prop) : (fun x => I x ∨ False) = I := funext fun _ => or_false _

namespace HashSupplies

/-- The tools of newTxSigHashes for a caller with more inputs. -/
theorem wider (h : HashSupplies p lib H I start e fee most dear bulk tx itab obj method answer outs)
    (same : ∀ x, I x → m x = start x) :
    BodyTools p lib H (fun x => I x ∨ J x) m e fee most dear bulk where
  tools := tools_wider h.tools.tools same
  wide := tools_wider h.tools.wide same
  code := linked_wider h.tools.code same
  compares := ⟨linked_wider h.tools.compares.entry same, linked_wider h.tools.compares.body same⟩
  type := constant_wider h.tools.type same
  makes := h.tools.makes

/-- The supplies stay valid while the inputs keep their values. -/
theorem now (h : HashSupplies p lib H I start e fee most dear bulk tx itab obj method answer outs)
    (same : ∀ x, I x → m x = start x) :
    HashSupplies p lib H I m e fee most dear bulk tx itab obj method answer outs := by
  have byte : ∀ x, p.readable x ∧ I x → m x = start x := fun x mem => same x mem.2
  have body : TxRead.body m tx = TxRead.body start tx := h.given.whole.spans.body byte
  have tools := h.wider (J := fun _ => False) same
  have make := linked_wider (J := fun _ => False) h.make same
  have type := constant_wider (J := fun _ => False) h.type same
  have engine := linked_wider (J := fun _ => False) h.engine same
  rw [none] at tools make type engine
  refine ⟨h.given.now same, h.slices, make, type, tools, engine,
    h.lined.kept byte h.given.whole.spans, by rw [body]; exact h.outputs,
    by rw [SigHashes.points, body]; exact h.points,
    by rw [SigHashes.numbers, body]; exact h.numbers, h.amounts, h.scripts⟩

/-- With the table of the spent outputs, newTxSigHashes gets what it needs. -/
theorem inputs
    (h : HashSupplies p lib H I start e fee most dear bulk tx itab obj method answer outs)
    (same : ∀ x, I x → m x = start x)
    (rows : SpentTable (fun x => p.readable x ∧ J x) m q outs most) :
    X86.SigHashes.Inputs p (fun x => I x ∨ J x) m tx q (word outs.length) outs most := by
  have h := h.now same
  have wide : ∀ x, p.readable x ∧ I x → p.readable x ∧ (I x ∨ J x) :=
    fun _ mem => ⟨mem.1, .inl mem.2⟩
  exact ⟨⟨RV64.Legacy.spans_mono wide h.given.whole.spans, h.given.whole.full,
    h.given.whole.short⟩, h.lined, rows.kept fun _ mem => ⟨⟨mem.1, .inr mem.2⟩, rfl⟩,
    h.given.size, rfl, h.outputs, h.points, h.numbers, h.amounts⟩

end HashSupplies

end BtcLean.Impl.ISA.X86.NewEngine
