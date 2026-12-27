import BtcLean.Impl.ISA.RV64.Parse.BlockAt
import BtcLean.Impl.ISA.RV64.Parse.HeaderDecode
import BtcLean.Impl.ISA.RV64.Parse.MadeRows
import BtcLean.Impl.ISA.RV64.Parse.RefLayout

/-!
  # Finished blocks in Core's memory on RV64

  Checked claims:
  * `made_block`: the bytes of a header and a finished vector of transactions
    behind them are a finished block.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

/-- A block object without the fields for its checks. -/
def blockLayout : RowLayout BtcLean.Block where
  holds := BlockAt
  step := 104
  live _ := True
  mono := Tighter.block

variable {p : Permissions} {H : Heap (Data p)} {far : Word → Prop} {a : Word} {m : Memory}
  {bs : List UInt8} {x : BlockHeader} {txs : CountedList Tx}

/-- The header and the vector of transactions. -/
theorem made_block (found : Codec.decode bs = some (x, bs.drop 80)) (enough : 80 ≤ bs.length)
    (text : Spells a (bs.take 80) m)
    (made : Made H (vectorLayout refLayout) far (a + 80#64) txs.val m) :
    Made H blockLayout far a ⟨x, txs⟩ m := by
  obtain ⟨y, found', fields⟩ := header_some enough
  obtain rfl : x = y := congrArg Prod.fst (Option.some.inj (found.symm.trans found'))
  obtain ⟨_, parts, new, all⟩ := made
  refine ⟨trivial, parts, new, fun c out record moved keep => ?_⟩
  have record : Shown p.readable 8 (c, 104) := record
  have size : (bs.take 80).length = 80 := by rw [List.length_take]; omega
  have there : Spells c (bs.take 80) out := by
    have := moved.spells 0 (bytes := bs.take 80) (a := a) (by rw [size]; decide)
      (fun _ _ _ => trivial) (by rwa [show word 0 = 0#64 from rfl, BitVec.add_zero])
    rwa [show word 0 = 0#64 from rfl, BitVec.add_zero] at this
  obtain ⟨version, previous, root, time, bits, nonce⟩ := fields c out there
  have part : Part (c + 80#64, 24) (c, 104) := part_slice (o := 80) (by decide)
  refine ⟨⟨?_, version, previous, root, time, bits, nonce⟩, ?_⟩
  · refine shut_given
      ⟨?_, ⟨Nat.le_trans (Nat.add_le_add_left (by decide : 80 ≤ 104) _) record.read.1,
      fun i lt => record.read.2 i (Nat.lt_trans lt (by decide : 80 < 104))⟩⟩ fun y hit =>
        .inr (Nat.lt_trans hit (by decide : 80 < 104))
    have := record.aligned
    simp only at this ⊢
    omega
  · refine (vectorLayout refLayout).mono (shut_tighter ?_) (all (c + 80#64) out ?_ ?_ keep)
    · rintro y (own | hit)
      · exact .inl own
      · exact .inr (part y hit)
    · refine ⟨?_, (shown_slice (o := 80) record (by decide)).read⟩
      have := record.aligned
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this ⊢
      omega
    · intro i lt own
      have lt : i < 24 := lt
      have byte := moved (80 + i) (by change 80 + i < 104; omega) trivial
      rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at byte

end BtcLean.Impl.ISA.RV64.Parse
