import BtcLean.Impl.ISA.RV64.ProgramFetchedSpend
import BtcLean.Impl.ISA.RV64.ScriptProgramReturned

/-!
  # The P2WSH theorem for btcd on RV64 with a fetcher

  Checked claims:
  * NewEngine asks the fetcher and returns an engine, and Execute on it agrees with the Script rule,
    for an output to the SHA-256 of a key hash script. The witness is a
    signature and a key of at most 520 bytes and the script.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (ProgramFetched ReturnedOutputs)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State}
  {H : GoHeap} {S V E : Service} {m : Memory} {r : Nat → Word}
  {depth e fee e' fee' k v i count sigCap keyCap : Nat}
  {old ra wit wcap sigPtr keyPtr q space n rows row method out : Word}
  {digest inner sig key : List UInt8}
  {flags : Script.Flags} {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0}

/-- btcd's NewEngine and Execute on RV64 agree with the Script rule on a P2WSH
spend with a signature and a key of at most 520 bytes and a key hash script.
The caller passes a fetcher. -/
theorem agree_scriptFetched {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (h : ProgramFetched p live I respond H S V E depth e fee e' fee' k v 0x20 3
      (scriptHashCost H V E fee fee') m r old ra wit wcap n rows row
        method out at_
      digest flags ⟨coins.map Coin.output, i, tx⟩)
    (tools : ScriptTools p (Responds respond) H I m v)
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
    ∃ vm pair main alt t s, ReturnedOutputs p live respond old vm pair main alt r m at_.script
        at_.cap digest.length n row method out t s ∧
      Served p (Responds respond) (fun t => t.pc = ra ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags coins i tx) (invoke s ra) := by
  obtain ⟨vm, pair, main, alt, t, s, ret⟩ := h.start
  obtain ⟨w, room, cached⟩ := h.later vm pair main alt t s ret
  have ⟨_, _, _, _, _, _, _, _, ok, _⟩ := ret
  exact ⟨vm, pair, main, alt, t, s, ret, agree_builtScript h.toProgramBase tools ok w
    (fun _ => .inl) (fun _ mem => .inr (.inl mem)) cached room ordered selected spent left right
    held yes width hash sigItem keyItem scriptItem sigRead keyRead parsed view sizes caps⟩

end BtcLean.Impl.ISA.RV64.WitnessScriptHash
