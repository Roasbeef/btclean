import BtcLean.Impl.ISA.X86.LoopGuarded
import BtcLean.Impl.ISA.X86.LoopLibrary
import BtcLean.Impl.ISA.X86.LoopModelImage
import BtcLean.Impl.ISA.X86.LoopSpendCheck
import BtcLean.Impl.ISA.X86.ModelGuarded

/-!
  # The assumptions about btcd's script loop on x86-64 can hold together

  The theorem about Execute assumes facts about the code, the stack, the engine,
  the heap and the library calls. If two of them contradicted each other, the
  theorem would say nothing. This module gives one memory, one heap and one
  library that meet them all, for every bare spend that fits in the example.

  Checked claims:
  * The example meets all assumptions, for any transaction in range, any flags, any output
    script and any nonempty input script.
  * So on the example Execute agrees with the full Script check on every bare
    spend, without any assumption about the machine.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Script (SpendContext scriptCheck)
open BtcLean.Serialize

variable {i : Nat} {input : TxIn} {sig pk : List UInt8} {flags : Script.Flags} {f : Flags}
  {ctx : SpendContext} {mark : Bool}

/-- What one opcode takes from the heap at most. -/
def price : Nat := 2 ^ 30

/-- What one step takes from the heap at most. It may also build an error with
its message. -/
def stepPrice : Nat := 2 ^ 30 + 128

/-- The fixed facts about the example. -/
theorem inputs (l : Fits ctx.tx.body i input sig pk) (index : ctx.index = i) :
    SpendInputs permissions ctx (scenery sig.length) (pair sig pk) granted
      (board false ctx.tx.body i input sig pk flags) where
  image := (loop_image l).steady fun _ h => ⟨.inl (issued_lasting h), board_same h⟩
  spend := spending l index
  entry := listed l

/-- On the example Execute agrees with the full Script check on every bare
spend. -/
theorem legacy_example {coins : List Coin} {tx : Tx} {coin : Coin}
    (bounds : Spend.TxLimits tx.body) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (some' : sig ≠ []) (size : sig.length ≤ 10000 ∧ pk.length ≤ 10000)
    (parsed : Spend.Parses sig ∧ Spend.Parses pk) (bare : Bare flags pk (tx.inputWitness i)) :
    Served permissions (Services.loopLibrary arena)
      (Returned (spendJob permissions heap flags ⟨coins.map Coin.output, i, tx⟩
        (scenery sig.length) (pair sig pk) stepPrice 2448) (dawn 4096 (10000 * stepPrice + 128))
          0x400000 (scriptCheck flags coins i tx = true)
            (arriving false tx.body i input sig pk flags f))
      (arriving false tx.body i input sig pk flags f) := by
  have l : Fits tx.body i input sig pk := fits_of bounds selected left size.1 size.2
  have facts := inputs (ctx := ⟨coins.map Coin.output, i, tx⟩) (flags := flags) l rfl
  have cost (n : Nat) : heap.charge n ≤ n + 7 := by
    change 8 * ((n + 7) / 8) ≤ _
    omega
  have first : nextIndex (pair sig pk) 0 2 = 0 := ite_eq_right fun both => some' both.2
  refine execute_bare_spend (base := price) (need := 2200) (f := fees)
    (Services.loop_services usable 0).guarded rfl rfl rfl (fun k lt => ?_) (fun n le => ?_)
    (fun k lt => ?_) (fun none => absurd none some') size ordered selected spent left right bare
    ⟨rfl, rfl⟩ (by decide) ?_ ?_ (board_word (k := 49) (by decide))
  · refine prices rfl rfl bounds (fun I m extra => ?_) ?_ (le_refl 2200) le_rfl
    · exact (SpendInputs.spend extra).body.symm
    · have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl
      · exact size.1
      · exact size.2
  · have := cost n
    have := cost 24
    change 2 ^ 30 + _ ≤ 2 ^ 30 + 128
    omega
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · exact parsed.1
    · exact parsed.2
  · rw [first]
    have := cost 24
    have := Nat.mul_le_mul_right stepPrice size.2
    change (pk.length * stepPrice + heap.charge 24 + 0) + 2 * heap.charge 24 ≤
      10000 * stepPrice + 128
    omega
  rw [first]
  refine dawned l _ parsed.1 (by decide : 2448 + 256 ≤ 4096) (by decide) carried ?_ facts
  have := Nat.mul_le_mul_right stepPrice size.1
  change sig.length * stepPrice + (10000 * stepPrice + 128) ≤ heap.room _
  rw [heap_room]
  have : stepPrice = 2 ^ 30 + 128 := rfl
  omega

end BtcLean.Impl.ISA.X86.Model
