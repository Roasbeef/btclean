import BtcLean.Impl.ISA.RV64.LoopNativeInput
import BtcLean.Impl.ISA.RV64.LoopTapRun
import BtcLean.Impl.ISA.RV64.TapNeeds
import BtcLean.Impl.ISA.RV64.TapscriptRuns

/-!
  # Execute for a Taproot output spent by a tapscript on RV64

  This module puts the proofs of all opcodes, of the loop and of verifyWitnessProgram
  together. The result covers every tapscript that btcd runs: the control block commits to
  it, its leaf version is 0xc0, it parses, and it has no OP_SUCCESS opcode.

  Checked claims:
  * Execute returns nil if and only if `verifyScript` accepts the input.
  * It returns nil if and only if the consensus rule `scriptCheck` accepts the input.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (TimeGiven ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Script
open BtcLean.Script.Taproot (annex?)

variable {j : Job} {lib : Library} {S V E : Service} {spend : SpendContext} {index : Nat}
  {scripts : Scripts} {mark : Word} {depth cost inner e sum deep big room : Nat} {w : Turn}
  {link prog wit : Word} {items : List Item} {s : State} {I : Word → Prop}
  {key control script : List UInt8} {inputs : List (List UInt8)}
  {deep' e' below fee most more : Nat} {witness : List (List UInt8)}

/-- The premises of Step for the tapscript. -/
theorem LoopNeeds.leafed
    (N : LoopNeeds j lib S V E spend index scripts mark depth cost inner e sum)
    (T : TapNeeds j lib spend (annex? witness) script.length cost inner deep' e' fee most)
    (few : j.pl.count + 1 < 2 ^ 63) {o arr text : Word} {size : Nat} :
    StepNeeds ((Job.at_ j scripts 1).leaf o spend witness most arr text size script) lib := by
  have deep := N.deep
  have stack := T.stack
  let job : Job := (Job.at_ j scripts 1).leaf o spend witness most arr text size script
  let k : Job := job.core
  have M : OpcodeNeeds k lib spend depth cost inner := {
    image := fun I m extra => (N.given I m extra.1).image
    calls := N.calls
    times := fun I m extra => by
      have old := (N.given I m extra.1).checks.times N.engine.1
      exact ⟨old.tx, old.lined, old.body, old.held, old.index, ⟨rfl, rfl⟩⟩
    write := N.engine.2
    data := N.data
    fees := T.fees
    deep := by
      change 1064 ≤ j.need - 176 ∧ 304 + depth ≤ j.need - 176
      omega }
  have L : TapscriptNeeds (k.plain inner) lib spend (annex? witness) (tapleafHash 0xc0 script)
      deep' e' fee most := {
    version := rfl
    checker := rfl
    texts := fun I m extra =>
      ⟨(N.given I m extra.1).checks.texts _ (List.mem_append_right _ (.head _)),
        (N.given I m extra.1).checks.texts _ (List.mem_append_left _ (.head _))⟩
    leaf := fun I m extra => extra.2
    calls := fun I m extra => T.calls I m extra.1
    cache := fun I m extra => T.cache I m extra.1
    null := T.null
    cached := T.cached
    deep := by
      change _ ∧ _ ∧ 1056 + deep' ≤ j.need - 176 - 48
      omega
    empty := by
      have number := T.fees.number
      have byte := T.fees.message 1 (by decide)
      change j.H.charge 24 + j.H.charge 1 ≤ inner ∧ 2 * j.H.charge 24 + j.H.charge 9 ≤ inner
      omega
    price := T.price }
  have runs := execute_every (M.tapscript L)
    fun I m extra => (M.image I m extra).texts _ (by in_image)
  have same : (k.under 104).under 72 = job := by
    change ({ job with need := j.need - 176 + 104 + 72 } : Job)
      = _
    rw [show j.need - 176 + 104 + 72 = j.need by omega]
    rfl
  rw [same] at runs
  exact {
    code := fun I m extra => LoopImage.step (G := idle j I m) (N.given I m extra.1).image
    box := fun v m extra =>
      LoopImage.box (G := ground j v m) (N.given _ _ extra.1).image N.calls
    runs := runs
    deep := by change 104 ≤ j.need; omega
    few := few }

/-- Execute returns nil exactly if `verifyScript` accepts the input. -/
theorem LoopNeeds.tapped
    (N : LoopNeeds j lib S V E spend index scripts 0 depth cost inner e sum)
    (W : ProgramCallNeeds j lib deep big)
    (T : TapNeeds j lib spend (annex? (items.map Item.bytes).reverse) script.length cost inner deep'
      e' fee most)
    (P : TapSpend (Job.at_ j scripts 1) lib w spend I index prog key wit items inputs control script
      room 2 below e' fee most more big s.mem)
    (list : j.pl.count = 2 ∧ j.pl.index = 0 ∧ (scripts 0).1 = [])
    (output : (scripts 1).1 = 0x51 :: 0x20 :: key) (slim : inputs.length ≤ 1000)
    (rules : j.ctx.flags.witness = true ∧ j.ctx.flags.taproot = true)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 48 ≤ w.a.top)
    (h : Called (Job.at_ j scripts 1) w link s) :
    Served j.p lib (Returned j w link
      (verifyScript j.ctx.flags spend (scripts 0).1 (scripts 1).1
        (items.map Item.bytes).reverse = .ok ()) s) s := by
  obtain ⟨two, first, none⟩ := list
  rw [none, output]
  exact execute_tap two (by omega) (N.listed (by rw [two]; decide)) N.turns.toEndNeeds N.checked
    (W.verify N) (fun _ _ _ _ _ => N.leafed T (by omega)) N.entered
    (fun I m extra => (N.given I m extra).marked.2) N.rules.2 output ⟨N.rules.1, rules⟩ P slim
    fresh top h

/-- Execute returns nil exactly if the consensus rule accepts the input `index` of the
transaction, which spends the coin `coin`. -/
theorem LoopNeeds.tapped_accepts {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (N : LoopNeeds j lib S V E ⟨coins.map Coin.output, index, tx⟩ index scripts 0 depth cost inner
      e sum)
    (W : ProgramCallNeeds j lib deep big)
    (T : TapNeeds j lib ⟨coins.map Coin.output, index, tx⟩
      (annex? (items.map Item.bytes).reverse) script.length cost inner deep' e' fee most)
    (P : TapSpend (Job.at_ j scripts 1) lib w ⟨coins.map Coin.output, index, tx⟩ I index prog key
      wit items inputs control script room 2 below e' fee most more big s.mem)
    (list : j.pl.count = 2 ∧ j.pl.index = 0 ∧ (scripts 0).1 = [])
    (output : (scripts 1).1 = 0x51 :: 0x20 :: key) (slim : inputs.length ≤ 1000)
    (rules : j.ctx.flags.witness = true ∧ j.ctx.flags.taproot = true)
    (fresh : w.st = .initial [] 0 ∧ w.pos = 0) (top : 48 ≤ w.a.top)
    (h : Called (Job.at_ j scripts 1) w link s)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[index]? = some input) (spent : coins[index]? = some coin)
    (sig : (scripts 0).1 = input.scriptSig.code.val)
    (pk : (scripts 1).1 = coin.output.scriptPubKey.code.val)
    (witness : tx.inputWitness index = (items.map Item.bytes).reverse) :
    Served j.p lib (Returned j w link (scriptCheck j.ctx.flags coins index tx = true) s) s := by
  have done := N.tapped W T P list output slim rules fresh top h
  have same : scriptCheck j.ctx.flags coins index tx = true ↔
      verifyScript j.ctx.flags ⟨coins.map Coin.output, index, tx⟩ (scripts 0).1 (scripts 1).1
        (items.map Item.bytes).reverse = .ok () := by
    rw [scriptCheck_eq _ ordered selected spent, ← sig, ← pk, witness]
    cases verifyScript j.ctx.flags ⟨coins.map Coin.output, index, tx⟩ (scripts 0).1 (scripts 1).1
      (items.map Item.bytes).reverse with
    | error e => simp [spendVerdict]
    | ok u => simp [spendVerdict]
  rw [propext same]
  exact done

end BtcLean.Impl.ISA.RV64.Loop
