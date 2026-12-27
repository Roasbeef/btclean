import BtcLean.Impl.ISA.RV64.LongSupplies
import BtcLean.Impl.ISA.RV64.LoopCrossNeeds
import BtcLean.Impl.ISA.RV64.LoopInput
import BtcLean.Impl.ISA.RV64.LoopLongCall
import BtcLean.Impl.ISA.RV64.LoopNative
import BtcLean.Impl.ISA.RV64.LoopNativeCall
import BtcLean.Impl.ISA.RV64.LoopPressing
import BtcLean.Impl.ISA.RV64.LoopWitnessNeeds

/-!
  # Execute for P2WPKH and P2WSH outputs on RV64

  This module puts the proofs of all opcodes, of the loop and of verifyWitnessProgram
  together. The result covers every output with a version-zero witness program and every
  witness. If the witness has more than 1,001 items, then the runtime must be able to move the
  table of the main stack.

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
  {scripts : Scripts} {mark : Word} {depth cost inner e sum deep big more room : Nat} {w : Turn}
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

/-- The premises of the loop for a long witness, for any script of the list. -/
theorem LoopNeeds.longs {d rate size count i cap : Nat} {table text : Word} {script : List UInt8}
    (N : LoopNeeds j lib S V E spend index scripts mark depth cost inner e sum)
    (W : WitnessNeeds j lib V E spend e sum inner deep big) (three : j.pl.rows = 1003)
    (L : LongSupplies j.p lib j.H j.need d rate size) (few : count + 1 < 2 ^ 63) :
    LongNeeds (j.next { j.ctx with script := script }
      { j.pl with table := table, count := count, index := i, text := text, cap := cap }) lib deep
        depth cost d rate := by
  have C := W.toProgramCallNeeds.crosses N three L
  have need := N.deep
  have deep' := L.deep
  exact {
    three := C.three
    code := C.code
    stack := C.stack
    grows := C.grows
    price := C.price
    deep := C.deep
    error := fun I m extra =>
      LoopImage.failure (G := idle j I m) (N.given I m extra).image N.calls
    check := fun v m main rows extra =>
      LoopImage.check (G := ground (j.moved main rows) v m) (N.given _ _ extra).image N.calls
        N.engine.2
    steps := fun arr text cap script main rows lined small =>
      N.follows (version := .witnessV0) (by decide) (fun _ => W.program) small few lined
    presses := fun arr text cap script main rows => by
      let job : Job := movedJob (j.next { j.ctx with script := script }
        { j.pl with table := table, count := count, index := i, text := text, cap := cap }) arr text
          cap script main rows
      let k : Job := { job with need := j.need - 176 }
      have same : (k.pay job.fee).under 176 = job := by
        change ({ job with need := j.need - 176 + 176 } : Job) = _
        rw [Nat.sub_add_cancel (by omega)]
        rfl
      have number := N.fees.number
      have verify := N.fees.verify 0 (by decide)
      have done := pressing_of (j := k) (F := job.fee) (bulk := j.fee + (2 * rows + 1) * rate)
        (depth := depth) (cost := cost) (d := d) (lib := lib)
        { image := fun I m extra => (N.given I m extra).image
          calls := N.calls
          deep := by change 320 ≤ j.need - 176 ∧ 168 + d ≤ j.need - 176; omega
          grows := L.grows
          price := fun n le => by
            have one : j.H.charge (24 * n) ≤ (n + 1) * rate := L.price.2 n
            have two : (n + 1) * rate ≤ (2 * rows + 1) * rate :=
              Nat.mul_le_mul_right _ (Nat.succ_le_succ le)
            change j.H.charge 9 + j.H.charge (24 * n) ≤ j.fee + (2 * rows + 1) * rate
            omega } N.data fun n le => by
          have := N.fees.message n le
          change j.H.charge n + j.H.charge 24 ≤ _
          omega
      rwa [same] at done }

/-- Execute returns nil exactly if `verifyScript` accepts the input. NewEngine sets the
mark only for a P2SH output. -/
theorem LoopNeeds.native
    (N : LoopNeeds j lib S V E spend index scripts 0 depth cost inner e sum)
    (W : WitnessNeeds j lib V E spend e sum inner deep big)
    (h : NativeCall j scripts w link index prog program wit items room big more s)
    (long : 1001 < items.length → ∃ d rate, LongCall j lib w wit items d rate s.mem ∧
      longBudget j.fee rate items.length ≤ more)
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
    N.entered (fun I m extra => (N.given I m extra).marked.2) N.rules.2 found
    ⟨h.program, fun many => by
      obtain ⟨d, rate, L, le⟩ := long many
      exact ⟨d, rate, ⟨N.longs W L.three L.supplies (by omega), L.witness, L.supplies.few,
        ⟨L.freed.extra, L.freed.guard⟩⟩, le⟩⟩ h.fresh h.top h.rich h.called).mono fun t done => ?_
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
    (h : NativeCall j scripts w link index prog program wit items room big more s)
    (long : 1001 < items.length → ∃ d rate, LongCall j lib w wit items d rate s.mem ∧
      longBudget j.fee rate items.length ≤ more)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[index]? = some input) (spent : coins[index]? = some coin)
    (sig : (scripts 0).1 = input.scriptSig.code.val)
    (pk : (scripts 1).1 = coin.output.scriptPubKey.code.val)
    (witness : tx.inputWitness index = (items.map Item.bytes).reverse)
    (found : witnessProgram? (scripts 1).1 = some (0, program))
    (active : j.ctx.flags.witness = true) :
    Served j.p lib (Returned j w link (scriptCheck j.ctx.flags coins index tx = true) s) s := by
  have done := N.native W h long found active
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
