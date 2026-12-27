import BtcLean.Impl.ISA.LoopLaterRule
import BtcLean.Impl.ISA.X86.LoopNestedRun
import BtcLean.Impl.ISA.X86.LoopProgramGuarded
import BtcLean.Impl.ISA.X86.LoopProgramLibrary
import BtcLean.Impl.ISA.X86.ModelGuarded
import BtcLean.Impl.ISA.X86.ModelNested

/-!
  # btcd's Execute on concrete P2SH-P2WPKH and P2SH-P2WSH spends on x86-64

  The theorem about witness programs inside P2SH has many assumptions about the machine. Here
  all of them hold at once, for one memory, one heap and one library. The memory holds the
  whole program, any transaction of moderate size, the witness of the input and the engine of
  btcd for the input. The witness script can be any script.

  Checked claims:
  * On this memory Execute returns nil if and only if `scriptCheck` accepts the input. No
    assumption about the machine is left.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.WitnessFixture (things things_bytes)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script
open BtcLean.Serialize

variable {i : Nat} {input : TxIn} {pk redeem program : List UInt8}
  {flags : Script.Flags} {f : Flags}

/-- The bound for the heap of one opcode. -/
private def toll : Nat := 2 ^ 30 + 100

/-- What the run needs besides the opcodes of the input script. -/
private def reserve : Nat := 10546 * toll + 100000

/-- btcd's Execute agrees with the Script rule on every spend of a version-zero witness program
inside P2SH that fits in the example. The input script is the push of the redeem script. -/
theorem nested_example {coins : List Coin} {tx : Tx} {coin : Coin}
    (bounds : Spend.TxLimits tx.body) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = pushEncoding redeem)
    (right : coin.output.scriptPubKey.code.val = pk)
    (lock : isPayToScriptHash pk = true) (found : witnessProgram? redeem = some (0, program))
    (p2sh : flags.p2sh = true) (active : flags.witness = true)
    (many : (tx.inputWitness i).length ≤ 1000)
    (few : (tx.inputWitness i).flatten.length ≤ 2 ^ 40) :
    Served permissions (Services.loopLibrary arena)
      (PayToHash.Verdict site (scriptCheck flags coins i tx))
      (executing f (nestedBoard tx.body i input (pushEncoding redeem) pk (tx.inputWitness i) flags
        (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec)) := by
  obtain ⟨-, -, high⟩ := program_shape found
  have long : (pushEncoding redeem).length = program.length + 3 := by rw [push_shape found]; rfl
  have short : pk.length ≤ 10000 := by
    obtain ⟨tail, eq, length⟩ := scriptHash_head lock
    rw [eq, List.length_cons, List.length_cons, length]
    decide
  have l := fits_of bounds selected left (by omega) short
  have r := ledge_room (many.trans (by decide)) few
  have c24 := heap_charge 24
  have c96 := heap_charge 96
  have more : ∀ n ≤ 29, 2 ^ 30 + (heap.charge n + heap.charge 24) ≤ toll := fun n few => by
    have := heap_charge n
    unfold toll
    omega
  have copy : ∀ n ≤ 1000, heap.charge (24 * n) ≤ 30000 := fun n few => by
    have := heap_charge (24 * n)
    omega
  have rich (F : Nat) : nestedBudget heap F 30000 ≤ 10546 * F + 100000 := by
    unfold nestedBudget WitnessStart.startCost
    omega
  have e := nested_wired (base := laden tx.body i input pk (tx.inputWitness i)
    (pushEncoding redeem)) (flags := flags) (i := i) (left := (pushEncoding redeem).length)
    (right := pk.length)
    (amount := (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec)
  have facts := e.facts (ctx := ⟨coins.map Coin.output, i, tx⟩)
    (pl := sceneAt 0 0xc000 (pushEncoding redeem).length)
    l r few rfl (UInt64.ofBitVec_toBitVec _) rfl rfl rfl
  have small : redeem.length ≤ 520 := (Spend.witnessProgram_shape found).1.trans (by decide)
  have called : Called ((programJob permissions heap flags ⟨coins.map Coin.output, i, tx⟩
      (sceneAt 0 0xc000 (pushEncoding redeem).length) (pair (pushEncoding redeem) pk) toll
      (2200 + 248) 1).script (pair (pushEncoding redeem) pk) 0)
      (dawn 2704 reserve) 0x400000 (executing f (nestedBoard tx.body i input
        (pushEncoding redeem) pk (tx.inputWitness i) flags
        (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount.toBitVec)) := by
    refine entered nested_dawning (laden_guard l r) (e.listed l r 0 (by decide)) _
      (Spend.parses_of_isPushOnly (push_only small))
      (fun t mem => ⟨rfl, .inr (push_bare small t mem)⟩)
      (by decide : 2448 + 256 ≤ 2704) (by decide) carried ?_ facts
    refine le_trans ?_ ground_room.ge
    have : (pushEncoding redeem).length * toll ≤ 43 * toll := Nat.mul_le_mul_right _ (by omega)
    refine (Nat.add_le_add_right this reserve).trans ?_
    decide
  refine (execute_nested_accepts (S := pair (pushEncoding redeem) pk)
    (pl := sceneAt 0 0xc000 (pushEncoding redeem).length)
    (base := 2 ^ 30) (F := toll) (need := 2200) (c := 30000) (w := dawn 2704 reserve)
    (Services.loop_services usable 0).guarded (Services.program_services usable 0).guarded
    Services.wire_services.guarded (Services.loop_services usable 0).guarded.sums rfl rfl rfl ?_
    more copy ordered selected spent left.symm right.symm things_bytes.symm rfl lock found p2sh
      active
    ⟨rfl, rfl⟩ (by decide) (rich toll) ((nested_program l r many few found rfl rfl rfl).given
      (WitnessFixture.things_length.trans_le many)) called
    (sc := 0) (C := fun _ _ x => x = 0)
    (checks := fun K heap _ =>
      ((Services.loop_services usable 0).guarded.signing K heap).checks)).mono fun t done => ?_
  · refine fun version pl' script ecdsa vm small =>
      prices rfl rfl bounds (fun I m h => ?_) small le_rfl le_rfl
    have := h.whole.inputs.spend.body
    rw [← vm] at this
    exact this.symm
  refine ⟨done.run.pc, done.run.stack, ?_⟩
  have := done.verdict
  cases eq : scriptCheck flags coins i tx <;> simp_all

end BtcLean.Impl.ISA.X86.Model
