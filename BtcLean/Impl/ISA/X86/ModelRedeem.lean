import BtcLean.Impl.ISA.X86.LoopGuarded
import BtcLean.Impl.ISA.X86.LoopModelImage
import BtcLean.Impl.ISA.X86.LoopModelPrices
import BtcLean.Impl.ISA.X86.LoopRedeemLibrary
import BtcLean.Impl.ISA.X86.LoopRedeemRun
import BtcLean.Impl.ISA.X86.ModelLoop

/-!
  # btcd's Execute on concrete P2SH spends on x86-64

  The theorem about P2SH has many assumptions about the machine. Here all of them
  hold at once, for one memory, one heap and one library. The memory holds the
  whole program, any transaction of moderate size and the engine of btcd for the
  input. The redeem script can be any script, for example multisig.

  Checked claims:
  * On this memory Execute returns nil if and only if `scriptCheck` accepts the
    P2SH input. No assumption about the machine is left.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Script

variable {body : TxBody} {i depth : Nat} {input : TxIn} {sig pk : List UInt8}
  {flags : Script.Flags} {mark : Bool} {f : Flags}

/-- The guarded heap has the same frames and the same objects. -/
private theorem heap_carried {m : Memory} : Carried heap depth m where
  frame h := h.guarded
  owned _ _ h := h.guarded

/-- The guarded heap has room for the whole run. -/
private theorem heap_room :
    heap.room (board mark body i input sig pk flags) = 8 * (2 ^ 42 - 6070) := by
  refine (GoHeap.guarded_room board_cached).trans ?_
  change 8 * (2 ^ 42 - arena.used _) = _
  rw [board_used]

private theorem heap_charge (n : Nat) : heap.charge n ≤ n + 7 := by
  change 8 * ((n + 7) / 8) ≤ _
  omega

/-- The fixed facts of a P2SH spend hold in the example. -/
private theorem redeem_facts {ctx : SpendContext} (l : Fits ctx.tx.body i input sig pk)
    (index : ctx.index = i) :
    RedeemInputs permissions ctx (scenery sig.length) (pair sig pk) granted
      (board true ctx.tx.body i input sig pk flags) where
  inputs := {
    image := (loop_image l).steady fun _ h => ⟨.inl (issued_lasting h), board_same h⟩
    spend := spending (mark := true) l index
    entry := listed l }
  image := (hash_image l).steady fun _ h => ⟨.inl h, rfl⟩

/-- The bound for the heap of one opcode. -/
private def toll : Nat := 2 ^ 30 + 100

/-- What the run needs besides the opcodes. -/
private def reserve : Nat := 543 * toll + 50000

/-- The caller of the example has called Execute. -/
private theorem redeem_called {ctx : SpendContext} (l : Fits ctx.tx.body i input sig pk)
    (index : ctx.index = i) (push : isPushOnly sig = true) (some' : sig ≠ []) :
    Called ((redeemJob permissions heap flags ctx (scenery sig.length) (pair sig pk) toll
      (2200 + 248)).script (pair sig pk) (nextIndex (pair sig pk) 0 2)) (dawn 2704 reserve)
      0x400000 (arriving true ctx.tx.body i input sig pk flags f) := by
  rw [show nextIndex (pair sig pk) 0 2 = 0 from ite_eq_right fun both => some' both.2]
  refine dawned l _ (Spend.parses_of_isPushOnly push) (by decide : 2448 + 256 ≤ 2704)
    (by decide) heap_carried ?_
    (redeem_facts l index)
  have := l.sigSmall
  have : sig.length * toll ≤ 10000 * toll := Nat.mul_le_mul_right _ this
  refine (Nat.add_le_add_right this reserve).trans (le_trans ?_ heap_room.ge)
  decide

/-- btcd's Execute agrees with the Script rule on every P2SH spend that fits in
the example. The input script has only pushes, and there is no witness data. -/
theorem redeem_example {coins : List Coin} {tx : Tx} {coin : Coin}
    (bounds : Spend.TxLimits tx.body) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (size : sig.length ≤ 10000) (some' : sig ≠ []) (push : isPushOnly sig = true)
    (lock : isPayToScriptHash pk = true) (active : flags.p2sh = true)
    (legacy : flags.witness = false ∨ tx.inputWitness i = [] ∧ ∀ redeem rest,
      eval flags .base (SpendContext.signatureChecker ⟨coins.map Coin.output, i, tx⟩ none none) 0
        sig [] = .ok (redeem :: rest) → witnessProgram? redeem = none) :
    Served permissions (Services.loopLibrary arena)
      (PayToHash.Verdict site (scriptCheck flags coins i tx))
      (arriving true tx.body i input sig pk flags f) := by
  have short : pk.length ≤ 10000 := by
    obtain ⟨tail, eq, length⟩ := scriptHash_head lock
    rw [eq, List.length_cons, List.length_cons, length]
    decide
  have l := fits_of bounds selected left size short
  have c24 := heap_charge 24
  have c96 := heap_charge 96
  have more : ∀ n ≤ 29, 2 ^ 30 + (heap.charge n + heap.charge 24) ≤ toll := fun n few => by
    have := heap_charge n
    unfold toll
    omega
  have copy : ∀ n ≤ 1000, heap.charge (24 * n) ≤ 30000 := fun n few => by
    have := heap_charge (24 * n)
    omega
  have rich : 543 * toll + heap.charge 96 + 6 * heap.charge 24 + 30000 ≤ reserve := by
    unfold reserve
    generalize 543 * toll = most
    omega
  refine (execute_scriptHash_spend (S := pair sig pk) (pl := scenery sig.length) (base := 2 ^ 30)
    (F := toll) (need := 2200) (c := 30000) (w := dawn 2704 reserve)
    (Services.loop_services usable 0).guarded (Services.redeem_services usable 0).guarded rfl rfl
    ?_ more copy ordered selected spent left right size push lock active legacy ⟨rfl, rfl⟩
    (by decide) rich
    (redeem_called (ctx := ⟨coins.map Coin.output, i, tx⟩) l rfl push some')
    (board_word (k := 49) (by decide)) (board_word (k := 18) (by decide))).mono fun t done => ?_
  · refine fun pl' script vm small => prices rfl rfl bounds (fun I m h => ?_) small le_rfl le_rfl
    have := h.inputs.spend.body
    rw [← vm] at this
    exact this.symm
  refine ⟨done.run.pc, done.run.stack, ?_⟩
  have := done.verdict
  cases eq : scriptCheck flags coins i tx <;> simp_all

end BtcLean.Impl.ISA.X86.Model
