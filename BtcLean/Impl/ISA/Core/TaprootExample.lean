import BtcLean.Impl.ISA.Core.TaprootInput

/-!
  # The conditions on a loaded Taproot input can be met

  Checked claims:
  * `exists_taprootInput`: for every program of 32 bytes and every witness
    within the size limits there is a transaction whose input meets all
    conditions, so also for a witness that reveals a tapscript.
-/

namespace BtcLean.Impl.ISA.Core.WitnessLoader

open BtcLean.Impl.ISA.Spend (versionOneScript)
open BtcLean.Script (pushEncoding_of_length_le)

variable {program : List UInt8} {items : List (List UInt8)}

private theorem script_length (size : program.length = 32) :
    (versionOneScript program).length = 34 := by
  rw [versionOneScript, pushEncoding_of_length_le (by omega)]
  simp [size]

/-- Each item can be counted. -/
private theorem item_length (limits : WitnessLimits items) {item : List UInt8}
    (mem : item ∈ items) : item.length < 2 ^ 64 :=
  lt_of_le_of_lt (limits.each item mem) (by decide)

/-- For every program of 32 bytes and every nonempty witness within the size
limits there is a transaction with one input that reveals the witness and
spends an output with the program. -/
theorem exists_taprootInput (size : program.length = 32) (limits : WitnessLimits items)
    (some : items ≠ []) :
    ∃ coins tx input coin, TaprootInput coins 0 tx input coin program 0 ∧
      tx.inputWitness 0 = items := by
  have count := limits.count
  have long := script_length size
  let stack : WitnessStack :=
    ⟨items.attach.map fun x => ⟨x.1, item_length limits x.2⟩, by simp; omega⟩
  have items_eq : stack.val.map Subtype.val = items := by
    simp [stack, List.map_map, Function.comp_def]
  let out : TxOut := ⟨0, ⟨⟨versionOneScript program, by omega⟩⟩⟩
  let input : TxIn := ⟨⟨0, 0⟩, ⟨⟨[], by decide⟩⟩, 0⟩
  have revealed : stack.NonEmpty := fun none => some (by rw [← items_eq, none]; rfl)
  let tx : Tx := .segwit 2 ⟨[⟨input, stack⟩], by simp⟩ ⟨[], by decide⟩ 0
    ⟨_, List.mem_singleton_self _, revealed⟩
  have witness : tx.inputWitness 0 = items := items_eq
  refine ⟨[⟨out, ⟨0, false⟩⟩], tx, input, ⟨out, ⟨0, false⟩⟩, ?_, witness⟩
  exact {
    limits := ⟨(by decide : 1 ≤ 2 ^ 15), Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    ordered := rfl
    selected := rfl
    spent := rfl
    amount := (by decide : (0 : UInt64).toBitVec.toNat < 2 ^ 63)
    small := by
      change (versionOneScript program).length ≤ _
      omega
    witness := witness ▸ limits
    joint := by
      rw [witness]
      exact (Nat.zero_add _).trans_le (longest_le limits.each)
    lock := rfl
    size := size
    outputs := ⟨by simp, by simp [out, long]⟩
    simple := trivial }

end BtcLean.Impl.ISA.Core.WitnessLoader
