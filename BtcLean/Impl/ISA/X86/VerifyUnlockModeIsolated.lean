import BtcLean.Impl.ISA.X86.VerifyUnlockModeChosen
import BtcLean.Impl.ISA.X86.VerifyUnlockModePointReach

/-!
  # Signing a single input under ANYONECANPAY

  After the selected row the effective count is exhausted. The receiver
  is read from that same return, before the output count is submitted.

  Checked claims:
  * The terminal cursor and all five actual writes agree with the independent prefix.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash hiding inputCount
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {method : UInt8}

open BtcLean.Script.Sighash (anyoneCanPay isSingle isNone)
open Core.Legacy (inputCount inputSource selectedInput inputSource_selected inputSource_valid)
variable {work : Fin 5 → Memory} {x : TxIn}
variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}
open Core.Legacy (inputPrefix selectedInput_valid)

/-- The measured receiver at the effective count contains the exact
prefix through the selected record and all other effective inputs. -/
theorem ModeCursor.inputPrefix (valid : i < body.inputs.val.length)
    (regular : ¬ (isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i))
    (size : hash.length = 20)
    (h : ModeCursor method body i coin hash signature (inputCount body method.toUInt32)
      (modeBytes method body i hash signature size (inputCount body method.toUInt32)) s) :
    let n := (Core.Legacy.inputPrefix body method.toUInt32).length +
      41 * inputCount body method.toUInt32 + (Spend.keyHashCode hash signature).length
    readLE s.mem (writerContext + 96) 8 = word n ∧ Core.Sha.Buffered s.mem writerContext
      ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature) body i
        method.toUInt32).take n) := by
  intro n
  have len := Core.Legacy.record_length (sig := signature) (method := method.toUInt32)
    valid size le_rfl
  dsimp only at len
  rw [ite_eq_left (selectedInput_valid valid method.toUInt32)] at len
  have count := h.stream.count
  have pre := Core.Legacy.records_take (sig := signature) valid regular size le_rfl
  dsimp only at pre
  rw [modeBytes, len] at count
  rw [len] at pre
  exact ⟨count, by rw [show n = _ from rfl, pre]; exact h.stream⟩

/-- Every regular matching ANYONECANPAY caller submits exactly one
record with the selected script, even at a nonzero original index. -/
theorem reachModeIsolated_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (one : anyoneCanPay method.toUInt32) :
    let code := Spend.keyHashCode hash sig.data
    ModeCountThrough method tx i input coin hash sig pub (fun d _ out =>
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      ∃ y, CheckedTrace permissions out y ∧ y.pc = coreAMD64SignatureHashBase + 324 ∧
        readLE y.mem (hashSP + 72) 8 = word (104 * i) ∧
        ∀ scratch : Fin 5 → Memory, ∃ finish,
          ModeChosen method tx.body i 0 (inputPrefix tx.body method.toUInt32)
            code input scratch y finish ∧
          finish.pc = coreAMD64SignatureHashBase + 960 ∧ finish.regs 14 = 1 ∧
          readLE finish.mem (writerContext + 96) 8 = word (46 + code.length) ∧
          Core.Sha.Buffered finish.mem writerContext
            ((Script.Sighash.legacyPreimage code tx.body i method.toUInt32).take
              (46 + code.length))) := by
  intro code
  have limits := Spend.TxLimits.of_weight weight member
  obtain ⟨valid, row⟩ := List.getElem?_eq_some_iff.mp selected
  have number : inputCount tx.body method.toUInt32 = 1 := ite_eq_left one
  apply reachModeCount limits selected seq pk size same good last regular
  intro ptr address array v u t d ctor back call scratch s start out first second version count
  obtain ⟨y, path, site, _, offset, ready⟩ :=
    count.beginInputs version limits selected size (seq.bounds sig (by simp)).2
  refine ⟨version.decision.agrees weight member ordered selected spent seq pk size same good,
    y, path, site, offset, ?_⟩
  intro work
  obtain ⟨finish, oneRow, cursor⟩ := ready.chosen size site (fun _ => offset)
    (by rw [number]; decide) (by rw [selectedInput, ite_eq_left one]) work
  have pc := oneRow.site
  rw [modeSite, number, ite_eq_right (by decide)] at pc
  have firstRow : modeBytes method tx.body i hash sig.data size 0 =
      inputPrefix tx.body method.toUInt32 := (Core.Legacy.inputPrefix_eq valid _).symm
  rw [row, firstRow] at oneRow
  refine ⟨finish, oneRow, pc, cursor.regs.2.2.1, ?_⟩
  have read := ModeCursor.inputPrefix (s := finish) (coin := coin) (signature := sig.data)
    valid regular size
  rw [number, inputPrefix, number] at read
  exact read cursor

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
