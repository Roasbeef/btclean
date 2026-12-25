import BtcLean.Impl.ISA.RV64.KeyPathBuilt
import BtcLean.Impl.ISA.RV64.KeyPathEntry

/-!
  # A Taproot key spend on btcd for RV64

  Checked claims:
  * NewEngine returns an engine that fits the premises of Execute.
  * NewEngine and Execute together answer as the Script rule, for a witness of
    a signature and at most one annex.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV hiding entry
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Execute (base invoke)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner pushCode)
open BtcLean.Impl.ISA.RV64.Taproot (KeySpend)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

set_option maxRecDepth 32768

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {m : Memory} {r : Nat → Word} {depth below e fee most i n : Nat}
  {old ra wit vm pair main alt : Word} {witness : List (List UInt8)} {sig key : List UInt8}
  {flags : Script.Flags} {ctx : SpendContext} {s : State}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i n 0}

/-- The engine of the constructor fits the premises of Execute. -/
theorem KeyEntry.opened
    (h : KeyEntry p live I respond H depth below e fee most m r old ra wit at_ flags ctx witness
      key sig)
    (ret : ReturnedKey p live respond old vm pair main alt r m at_.script at_.cap s) :
    KeyOpened p (Responds respond) H (fun x => I x ∨ Inner pair 48 x) s.mem old (r 27) vm pair main
      (r 10) (r 12) wit depth depth e fee most ctx witness key sig := by
  obtain ⟨w, -, cached⟩ := h.later vm pair main alt s ret
  obtain ⟨-, -, -, -, ok⟩ := ret
  have wide : ∀ x, I x → I x ∨ Inner pair 48 x := fun _ => .inl
  obtain ⟨keySpend, table⟩ := h.arguments ok w h.args h.table (h.frame ok w wide).same wide
    fun _ mem => mem
  exact h.toKeyBase.opened ok w wide cached (h.args.full h.size) keySpend table

/-- NewEngine returns an engine for the witness program. -/
theorem KeyEntry.start
    (h : KeyEntry p live I respond H depth below e fee most m r old ra wit at_ flags ctx witness
      key sig) :
    ∃ vm pair main alt s,
      ReturnedKey p live respond old vm pair main alt r m at_.script at_.cap s := by
  obtain ⟨clean, push, active, minimal, segwit⟩ :
      ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0 ∧
      ((r 15).truncate 32).zeroExtend 64 &&& 4096 ≠ 0 := by
    have rules := h.rules
    rw [h.mask]
    generalize flags = f at rules
    cases f
    decide +revert +kernel
  have plain : Script.isPayToScriptHash (0x51 :: 0x20 :: key) = false := by
    simp [Script.isPayToScriptHash]
  have found : Script.witnessProgram? (0x51 :: 0x20 :: key) = some (1, key) := by
    simp [Script.witnessProgram?, h.size]
  obtain ⟨vm, pair, main, alt, before, t, path, last, step, ok⟩ := returns_program h.setup at_ clean
    push plain found h.top h.guard.1 h.guard.2 h.objects h.apart h.free h.parser h.unlockAt h.lockAt
    h.length.2 h.stack h.allocations minimal segwit active h.observed h.builder h.lookup h.length.1
    h.cache h.fetcher h.source h.even.1
  rw [h.size] at ok
  exact ⟨vm, pair, main, alt, t, before, path, last, step, ok⟩

/-- btcd's NewEngine and Execute on RV64 agree with the Script rule on a
Taproot key spend with a signature and at most one annex. The caller passes no
fetcher, so the hash type of the signature is not ANYONECANPAY. -/
theorem agree_taprootKey {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (h : KeyEntry p live I respond H depth below e fee most m r old ra wit at_ flags
      ⟨coins.map Coin.output, i, tx⟩ witness key sig)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: key)
    (held : tx.inputWitness i = witness) :
    ∃ vm pair main alt s, ReturnedKey p live respond old vm pair main alt r m at_.script at_.cap
        s ∧
      Served p (Responds respond) (fun t => t.pc = ra ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags coins i tx) (invoke s ra) := by
  obtain ⟨vm, pair, main, alt, s, ret⟩ := h.start
  have opened := h.opened ret
  obtain ⟨-, room, -⟩ := h.later vm pair main alt s ret
  have regs : s.regs 2 = old + 200 ∧ s.regs 27 = r 27 ∧ s.regs 10 = vm := by
    obtain ⟨-, -, -, -, -, sp, g, ptr, -⟩ := ret
    exact ⟨sp.trans h.top, g, ptr⟩
  exact ⟨vm, pair, main, alt, s, ret, (agree_executeKey (t := invoke s ra) opened ordered selected
    spent left right held h.shape h.rules.2.1 h.rules.2.2 h.even.2 room rfl rfl regs.1 regs.2.1
    regs.2.2 rfl).mono fun t done => ⟨done.1, done.2.1, done.2.2.2.1⟩⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
