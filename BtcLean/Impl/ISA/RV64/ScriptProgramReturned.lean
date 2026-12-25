import BtcLean.Impl.ISA.RV64.ProgramReturned
import BtcLean.Impl.ISA.RV64.ScriptProgramAgree

/-!
  # Execute after NewEngine for P2WSH on btcd for RV64

  Checked claims:
  * Execute on the engine that NewEngine returns agrees with the Script rule,
    for an output to the SHA-256 of a key hash script. The witness is a
    signature and a key of at most 520 bytes and the script. The list of spent
    outputs is arbitrary.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (BuiltWith ProgramBase)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {live I J : Word → Prop} {respond : State → Option State}
  {H : GoHeap} {S V E : Service} {m : Memory} {r : Nat → Word}
  {depth e fee e' fee' k v i n sigCap keyCap : Nat}
  {old ra wit wcap sigPtr keyPtr q space vm pair main alt list len most : Word}
  {digest inner sig key : List UInt8}
  {flags : Script.Flags} {s : State}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i n 0}

/-- Execute agrees with the Script rule on the engine of NewEngine, for a
signature and a key of at most 520 bytes and a key hash script. -/
theorem agree_builtScript {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (h : ProgramBase p live I respond H S V E depth e fee e' fee' k v 0x20 3 m r old ra wit wcap at_
      digest flags ⟨coins.map Coin.output, i, tx⟩)
    (tools : ScriptTools p (Responds respond) H I m v)
    (ok : BuiltWith p live old vm pair m r at_.script at_.cap main alt 0 (r 10 + 2)
      (word digest.length) (r 12 + -2) list len most s)
    (w : Execute.World p H J s.mem old (r 27) vm pair main depth) (wide : ∀ x, I x → J x)
    (own : ∀ x, Inner pair 48 x → J x) (cached : writerAssert.Cached p H s.mem)
    (room : scriptHashCost H V E fee fee' ≤ H.room s.mem)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = 0 :: 0x20 :: digest)
    (held : tx.inputWitness i = [sig, key, Script.payToPubKeyHashScript inner])
    (yes : Script.castToBool digest = true) (width : inner.length = 20)
    (hash : Sha256.sha256 (Script.payToPubKeyHashScript inner) = digest)
    (sigItem : NewEngine.SliceAt m wit sigPtr (word sig.length) (word sigCap))
    (keyItem : NewEngine.SliceAt m (wit + word 24) keyPtr (word key.length) (word keyCap))
    (scriptItem : NewEngine.SliceAt m (wit + word 48) q 25 space)
    (sigRead : Span I sigPtr sig.length ∧ Span p.readable sigPtr sig.length ∧
      ∀ i (hi : i < sig.length), m (sigPtr + word i) = sig[i].toBitVec)
    (keyRead : Span I keyPtr key.length ∧ Span p.readable keyPtr key.length ∧
      ∀ i (hi : i < key.length), m (keyPtr + word i) = key[i].toBitVec)
    (parsed : ParseInput p I m old (r 27) q space (Script.payToPubKeyHashScript inner))
    (view : Span p.readable q 25)
    (sizes : sig.length ≤ 520 ∧ key.length ≤ 520)
    (caps : (sig.length ≤ sigCap ∧ sigCap < 2 ^ 63) ∧ key.length ≤ keyCap ∧ keyCap < 2 ^ 63) :
    Served p (Responds respond) (fun t => t.pc = ra ∧ t.regs 2 = old + 200 ∧
      (t.regs 10 == 0) = Script.scriptCheck flags coins i tx) (invoke s ra) := by
  have opened := h.opened rfl (List.getElem?_eq_some_iff.mp selected).1 ok w wide own cached
  have same := (h.frame ok w wide).same
  have regs : s.regs 2 = old + 200 ∧ s.regs 27 = r 27 ∧ s.regs 10 = vm := by
    obtain ⟨-, sp, g, ptr, -⟩ := ok
    exact ⟨sp.trans h.top, g, ptr⟩
  have text (b : Word) (l : List UInt8) (read : Span I b l.length ∧ Span p.readable b l.length ∧
      ∀ i (hi : i < l.length), m (b + word i) = l[i].toBitVec) :
      Span J b l.length ∧ Span p.readable b l.length ∧
        ∀ i (hi : i < l.length), s.mem (b + word i) = l[i].toBitVec :=
    ⟨read.1.mono wide, read.2.1, fun i hi => (same _ (read.1.2 i hi)).trans (read.2.2 i hi)⟩
  have head (off : Nat) (fits : off + 24 ≤ 24 * 3) {x y z : Word}
      (item : NewEngine.SliceAt m (wit + word off) x y z) :
      NewEngine.SliceAt s.mem (wit + word off) x y z := by
    have row := h.witness.1.field off 24 fits
    exact ⟨(Taproot.read_kept same (row.field 0 8 (by decide))).trans item.1,
      (Taproot.read_kept same (row.field 8 8 (by decide))).trans item.2.1,
      (Taproot.read_kept same (row.field 16 8 (by decide))).trans item.2.2⟩
  have first : NewEngine.SliceAt s.mem wit sigPtr (word sig.length) (word sigCap) := by
    simpa [word] using head 0 (by decide) (by simpa [word] using sigItem)
  exact (agree_executeScript (t := invoke s ra) h.services h.concats
    (tools.carry wide same) opened ordered selected spent left right held h.rules.2 yes width hash
    first (head 24 (by decide) keyItem) (head 48 (by decide) scriptItem) (text _ _ sigRead)
    (text _ _ keyRead) (parsed.rebase same wide) view sizes caps h.even.2 room rfl rfl regs.1
      regs.2.1 regs.2.2
    rfl).bind fun t done => .done ⟨done.1, done.2.1, done.2.2.2.1⟩

end BtcLean.Impl.ISA.RV64.WitnessScriptHash
