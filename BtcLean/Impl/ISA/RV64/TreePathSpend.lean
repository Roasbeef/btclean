import BtcLean.Impl.ISA.RV64.TreePathAgree
import BtcLean.Impl.ISA.RV64.TreePathBuilt
import BtcLean.Impl.ISA.RV64.TreePathEntry
import BtcLean.Impl.ISA.RV64.TreePathFetched

/-!
  # A Taproot script path on btcd for RV64, up to the run of the script

  Checked claims:
  * NewEngine and Execute together answer as the Script rule for every script
    path that the rule decides before it runs the script, for a witness with
    any number of items. This holds without a fetcher and with one.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV hiding entry
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (ReturnedKey ReturnedWith)
open BtcLean.Impl.ISA.Spend (earlyVerdict)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {m : Memory} {r : Nat → Word} {depth below e fee most more i c : Nat}
  {old ra wit n rows row method out : Word} {witness rest : List (List UInt8)}
  {key control tapscript : List UInt8} {ok : Bool} {flags : Script.Flags} {coins : List Coin}
  {tx : Tx} {input : TxIn} {coin : Coin}
  {at_ : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i c 0}

/-- The output key is not at address zero. -/
private theorem present
    (h : TreeBase p live I respond H depth below e fee most more m r old ra wit at_ flags witness
      rest key control tapscript) : r 10 + 2 ≠ 0 := by
  intro zero
  have fits := h.locks.1
  have eq := congrArg BitVec.toNat zero
  have := (r 10).isLt
  rw [BitVec.toNat_add, show (2 : Word).toNat = 2 from rfl, show (0 : Word).toNat = 0 from rfl]
    at eq
  omega

/-- btcd's NewEngine and Execute on RV64 agree with the Script rule on a
Taproot script path that ends before its script runs. The caller passes no
fetcher. -/
theorem agree_treeEarly
    (h : TreeEntry p live I respond H depth below e fee most more m r old ra wit at_ flags witness
      rest key control tapscript)
    (early : earlyVerdict key control tapscript = some ok)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: key)
    (held : tx.inputWitness i = witness) :
    ∃ vm pair main alt s, ReturnedKey p live respond old vm pair main alt r m at_.script at_.cap
        s ∧
      Served p (Responds respond) (fun t => t.pc = ra ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags coins i tx) (invoke s ra) := by
  obtain ⟨vm, pair, main, alt, s, ret⟩ := h.toTapBase.start h.fetcher
  obtain ⟨w, room, cached⟩ := h.later vm pair main alt s ret
  obtain ⟨-, -, -, -, built⟩ := id ret
  have opened := h.toTreeBase.opened built w (fun _ => .inl) cached (present h.toTreeBase)
  obtain ⟨-, sp, g, ptr, -⟩ := id built
  exact ⟨vm, pair, main, alt, s, ret, (agree_executeEarly (t := invoke s ra) opened early ordered
    selected spent left right held h.rules.2.1 h.rules.2.2 h.even.2 room rfl rfl (sp.trans h.top) g
    ptr rfl).mono fun t done => ⟨done.1, done.2.1, done.2.2.2.1⟩⟩

/-- btcd's NewEngine and Execute on RV64 agree with the Script rule on a
Taproot script path that ends before its script runs. The caller passes a
fetcher that knows the spent output. -/
theorem agree_treeFetched
    (h : TreeFetched p live I respond H depth below e fee most more m r old ra wit n rows row
      method out at_ flags witness rest key control tapscript)
    (early : earlyVerdict key control tapscript = some ok)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: key)
    (held : tx.inputWitness i = witness) :
    ∃ vm pair main alt q s, ReturnedWith p live respond old vm pair main alt r m at_.script at_.cap
        n row method out q s ∧
      Served p (Responds respond) (fun t => t.pc = ra ∧ t.regs 2 = old + 200 ∧
        (t.regs 10 == 0) = Script.scriptCheck flags coins i tx) (invoke s ra) := by
  obtain ⟨vm, pair, main, alt, q, s, ret⟩ := h.startWith h.look h.tables h.outputs
  obtain ⟨w, room, cached⟩ := h.later vm pair main alt q s ret
  obtain ⟨-, -, -, -, -, -, -, -, built, -⟩ := id ret
  have opened := h.toTreeBase.opened built w (fun _ => .inl) cached (present h.toTreeBase)
  obtain ⟨-, sp, g, ptr, -⟩ := id built
  exact ⟨vm, pair, main, alt, q, s, ret, (agree_executeEarly (t := invoke s ra) opened early
    ordered selected spent left right held h.rules.2.1 h.rules.2.2 h.even.2 room rfl rfl
    (sp.trans h.top) g ptr rfl).mono fun t done => ⟨done.1, done.2.1, done.2.2.2.1⟩⟩

end BtcLean.Impl.ISA.RV64.WitnessTree
