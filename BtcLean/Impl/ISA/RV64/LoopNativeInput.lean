import BtcLean.Impl.ISA.RV64.LongSupplies
import BtcLean.Impl.ISA.RV64.LoopCrossNeeds
import BtcLean.Impl.ISA.RV64.LoopInput
import BtcLean.Impl.ISA.RV64.LoopNative
import BtcLean.Impl.ISA.RV64.LoopNativeCall
import BtcLean.Impl.ISA.RV64.LoopWitnessNeeds

/-!
  # Execute for P2WPKH and P2WSH outputs on RV64

  This module puts the proofs of all opcodes, of the loop and of verifyWitnessProgram
  together. The result covers every output with a version-zero witness program and every
  witness of at most 1000 items.

  Checked claims:
  * Execute returns nil if and only if `verifyScript` accepts the input.
  * It returns nil if and only if the consensus rule `scriptCheck` accepts the input.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler (ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.WitnessStart (StartCode)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Script

variable {j : Job} {lib : Library} {S V E : Service} {spend : SpendContext} {index : Nat}
  {scripts : Scripts} {mark : Word} {depth cost inner e sum deep big room : Nat} {w : Turn}
  {link prog wit : Word} {program : List UInt8} {items : List Item} {s : State}

/-- The code of verifyWitnessProgram and of its callees, on every table of the main stack. -/
theorem ProgramCallNeeds.start
    (N : LoopNeeds j lib S V E spend index scripts mark depth cost inner e sum)
    (W : ProgramCallNeeds j lib deep big) {v : Visit} {m : Memory} (extra : j.extra v.I m)
    (main : Word) (rows : Nat) :
    StartCode { ground j v m with main := main, rows := rows } lib deep depth cost := by
  have G := N.given _ _ extra
  have text := G.image.texts
  exact {
    self := W.code _ _ extra
    redeem := LoopImage.redeem (G := { ground j v m with main := main, rows := rows }) G.image
      N.calls N.data
    save := LoopImage.save (G := idle j v.I m) G.image N.calls
    pay := W.pay _ _ extra
    sha := N.calls.sha
    shaCode := text _ (by in_image)
    shaJump := text _ (by in_image)
    equal := text _ (by in_image)
    equalJump := text _ (by in_image)
    scalar := ⟨⟨by have := Execute.vectorFlag.isLt; omega, fun i lt => by
      obtain rfl : i = 0 := by omega
      rw [show Execute.vectorFlag + BitVec.ofNat 64 0 = Execute.vectorFlag from
        BitVec.add_zero _]
      exact ⟨G.image.scalar.1, G.image.scalar.2.1⟩⟩, G.image.scalar.2.2⟩ }

/-- The premises of the call of verifyWitnessProgram. -/
theorem ProgramCallNeeds.verify
    (N : LoopNeeds j lib S V E spend index scripts mark depth cost inner e sum)
    (W : ProgramCallNeeds j lib deep big) :
    VerifyNeeds j lib deep depth cost j.fee big where
  code _ _ extra := W.start N extra _ _
  deep := by
    have := N.deep
    have := W.stack
    omega
  cached := W.cached
  turns n small := (N.fees.message n small).trans (by
    have := N.fees.verify 0 (by decide)
    omega)
  copies := W.copy

/-- The premises of the call for any number of items. -/
theorem ProgramCallNeeds.crosses {d rate size : Nat}
    (N : LoopNeeds j lib S V E spend index scripts mark depth cost inner e sum)
    (W : ProgramCallNeeds j lib deep big) (three : j.pl.rows = 1003)
    (L : LongSupplies j.p lib j.H j.need d rate size) : CrossNeeds j lib deep depth cost d rate
    where
  three := three
  code _ _ main rows extra := W.start N extra main rows
  stack I m extra := LoopImage.stack (G := idle j I m) (N.given I m extra).image N.calls
  grows := L.grows
  price := L.price
  deep := by
    have := N.deep
    have := L.deep
    omega

/-- The premises of Step for a witness script. -/
theorem LoopNeeds.witnessed
    (N : LoopNeeds j lib S V E spend index scripts mark depth cost inner e sum)
    (W : WitnessNeeds j lib V E spend e sum inner deep big) (two : j.pl.count = 2)
    {arr text : Word} {size : Nat} {script : List UInt8} (lined : arr.toNat % 8 = 0)
    (small : script.length ≤ 10000) :
    StepNeeds ((Job.at_ j scripts 1).witness arr text size script) lib :=
  N.follows (version := .witnessV0) (by decide) (fun _ => W.program) small
    (show j.pl.count + 1 < 2 ^ 63 by omega) lined

/-- Execute returns nil exactly if `verifyScript` accepts the input. NewEngine sets the
mark only for a P2SH output. -/
theorem LoopNeeds.native
    (N : LoopNeeds j lib S V E spend index scripts 0 depth cost inner e sum)
    (W : WitnessNeeds j lib V E spend e sum inner deep big)
    (h : NativeCall j scripts w link index prog program wit items room big s)
    (found : witnessProgram? (scripts 1).1 = some (0, program))
    (active : j.ctx.flags.witness = true) :
    Served j.p lib (Returned j w link
      (verifyScript j.ctx.flags spend (scripts 0).1 (scripts 1).1
        (items.map Item.bytes).reverse = .ok ()) s) s := by
  obtain ⟨two, first, none⟩ := h.list
  have checker : j.ctx.checker = spend.signatureChecker .none .none := N.signatures.checker
  refine (execute_native two (by omega) (N.listed (by rw [two]; decide)) N.turns.toEndNeeds
    N.checked (W.toProgramCallNeeds.verify N)
    (fun arr text size script lined small => N.witnessed W two lined small)
    N.entered (fun I m extra => (N.given I m extra).marked.2) N.rules.2 found h.program h.fresh
    h.top h.rich h.called).mono fun t done => ?_
  refine ⟨done.pc, done.stack, done.thread, done.verdict.trans ?_, done.spent⟩
  rw [none, native_rule found active j.ctx.script, ← checker]
  obtain ⟨⟨flags, version, checker, script⟩, base⟩ : ∃ c, j.ctx = c := ⟨_, rfl⟩
  rw [base]
  unfold ProgramRule TopTrue segwit
  simp

/-- Execute returns nil exactly if the consensus rule accepts the input `index` of the
transaction, which spends the coin `coin`. -/
theorem LoopNeeds.native_accepts {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (N : LoopNeeds j lib S V E ⟨coins.map Coin.output, index, tx⟩ index scripts 0 depth cost inner
      e sum)
    (W : WitnessNeeds j lib V E ⟨coins.map Coin.output, index, tx⟩ e sum inner deep big)
    (h : NativeCall j scripts w link index prog program wit items room big s)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[index]? = some input) (spent : coins[index]? = some coin)
    (sig : (scripts 0).1 = input.scriptSig.code.val)
    (pk : (scripts 1).1 = coin.output.scriptPubKey.code.val)
    (witness : tx.inputWitness index = (items.map Item.bytes).reverse)
    (found : witnessProgram? (scripts 1).1 = some (0, program))
    (active : j.ctx.flags.witness = true) :
    Served j.p lib (Returned j w link (scriptCheck j.ctx.flags coins index tx = true) s) s := by
  have done := N.native W h found active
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
