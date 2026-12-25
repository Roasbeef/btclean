import BtcLean.Impl.ISA.RV64.ProgramFetched
import BtcLean.Impl.ISA.RV64.ProgramReturned

/-!
  # A P2WPKH spend on btcd for RV64 with a fetcher

  Checked claims:
  * NewEngine asks the fetcher and returns an engine for the witness program.
  * NewEngine and Execute together answer as the Script rule, for every witness
    of a signature and a key of at most 520 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyHash

open BtcLean.Impl.Btcd.RiscV hiding entry
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (base invoke)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (aligned_kept)
open BtcLean.Impl.ISA.Spend.TxRead (count entry)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {S V E : Service} {m : Memory} {r : Nat → Word} {depth e fee e' fee' k v i count : Nat}
  {old ra wit wcap vm pair main alt sigPtr keyPtr n rows row method out : Word}
  {digest sig key : List UInt8}
  {flags : Script.Flags} {ctx : SpendContext} {s : State} {sigCap keyCap : Nat}
  {op : UInt8} {items cost : Nat} {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i
    count 0}

/-- NewEngine asks the fetcher and returns an engine for the witness program. -/
theorem ProgramFetched.start
    (h : ProgramFetched p live I respond H S V E depth e fee e' fee' k v op items cost m r old ra
      wit wcap n rows row method out at_ digest flags ctx) :
    ∃ vm pair main alt q s, ReturnedOutputs p live respond old vm pair main alt r m at_.script
      at_.cap digest.length n row method out q s := by
  obtain ⟨clean, push, active, minimal, witness⟩ := h.bits
  obtain ⟨plain, found⟩ := h.program_found
  exact returns_fetched h.setup at_ clean push plain found h.top h.guard.1 h.guard.2 h.objects
    h.apart h.free h.parser h.unlockAt h.lockAt h.size.2 h.stack h.allocations minimal witness
    active h.observed h.builder h.lookup h.size.1 h.caches.2 h.look h.tables h.outputs h.source
    h.even.1

/-- btcd's NewEngine and Execute on RV64 agree with the Script rule on a P2WPKH
spend with a signature and a key of at most 520 bytes. The
caller passes a fetcher. -/
theorem agree_programFetched {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (h : ProgramFetched p live I respond H S V E depth e fee e' fee' k v 0x14 2
      (programCost H V E fee fee') m r old ra wit wcap n rows row
        method out at_
      digest flags ⟨coins.map Coin.output, i, tx⟩)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = 0 :: 0x14 :: digest)
    (held : tx.inputWitness i = [sig, key]) (yes : Script.castToBool digest = true)
    (sigItem : NewEngine.SliceAt m wit sigPtr (word sig.length) (word sigCap))
    (keyItem : NewEngine.SliceAt m (wit + word 24) keyPtr (word key.length) (word keyCap))
    (sigRead : Span I sigPtr sig.length ∧ Span p.readable sigPtr sig.length ∧
      ∀ i (hi : i < sig.length), m (sigPtr + word i) = sig[i].toBitVec)
    (keyRead : Span I keyPtr key.length ∧ Span p.readable keyPtr key.length ∧
      ∀ i (hi : i < key.length), m (keyPtr + word i) = key[i].toBitVec)
    (sizes : sig.length ≤ 520 ∧ key.length ≤ 520)
    (caps : (sig.length ≤ sigCap ∧ sigCap < 2 ^ 63) ∧ key.length ≤ keyCap ∧ keyCap < 2 ^ 63) :
    ∃ vm pair main alt q s, ReturnedOutputs p live respond old vm pair main alt r m at_.script
        at_.cap digest.length n row method out q s ∧
      Served p (Responds respond) (fun t => t.pc = ra ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags coins i tx) (invoke s ra) := by
  obtain ⟨vm, pair, main, alt, q, s, ret⟩ := h.start
  obtain ⟨w, room, cached⟩ := h.later vm pair main alt q s ret
  have ⟨_, _, _, _, _, _, _, _, ok, _⟩ := ret
  exact ⟨vm, pair, main, alt, q, s, ret, agree_builtProgram h.toProgramBase ok w (fun _ => .inl)
    (fun _ mem => .inr (.inl mem)) cached room ordered selected spent left right held yes
    sigItem keyItem sigRead keyRead sizes caps⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyHash
