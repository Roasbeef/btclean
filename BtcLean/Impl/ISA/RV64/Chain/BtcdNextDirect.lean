import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdNextFail
import BtcLean.Impl.ISA.RV64.Chain.Go.SliceStep
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Chain.NextDone

/-!
  # btcd's script tokenizer on RV64: short pushes

  Checked claims:
  * `leads_nextDirect`: the tokenizer moves behind the data, or there is not enough data.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go BlockRules
open Wide

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {d : Word}
  {cap off : Nat} {script tail : List UInt8} {op : UInt8}

set_option quotPrecheck false in
/-- A call of Next. -/
local notation "Done" => Returned G ⟨btcdRV64TokenNextBase, u, start⟩
  [(u 2 + 8#64, 8), (u 10, 88)] (2 * G.fee) (NextOut G start (u 10) d cap off script)

set_option maxRecDepth 65536 in
/-- A push of at most 75 bytes. -/
theorem leads_nextDirect (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdSigOpsRV64.image m)
    (state : NextState G S u start d cap script.length off m)
    (top : r 2 = u 2 + 18446744073709551512#64) (thread' : r 27 = G.thread)
    (at5 : r 5 = opcodeRecord op) (at6 : r 6 = BitVec.ofNat 64 off)
    (at7 : r 7 = BitVec.ofNat 64 script.length) (at9 : r 9 = BitVec.ofNat 64 off)
    (at10 : r 10 = u 10) (at18 : r 18 = d) (at19 : r 19 = BitVec.ofNat 64 (op.toNat + 1))
    (small : script.length < 2 ^ 31) (roomy : script.length ≤ cap) (big : cap < 2 ^ 63)
    (here : script.drop off = op :: tail) (some : 0 < op.toNat) (short : op.toNat ≤ 75) :
    Leads G.p G.lib ⟨0x2d8aee#64, r, m⟩ Done := by
  have barrier := rt.flag
  have own := table.own.part (opcodeRecord_part op)
  have shown : Shown G.p.readable 8 (opcodeRecord op, 32) := table.record op
  have fail := @leads_nextFail1
  have width := (table.width op).trans (width_direct short)
  have pos : (script.drop off).length = tail.length + 1 := by rw [here]; rfl
  rw [List.length_drop] at pos
  obtain ⟨now, frame, spill, cells, away, far, back, link, thread, ptr, len, space, off', err⟩ :=
    state
  have still := now.world.still
  have skirts := now.skirts
  go_run
  rw [ite_eq_right (by rw [toInt_small (by omega)]; omega)]
  go_run
  rw [cut_offset (by omega) big, gap_ge (by omega), toInt_small (by omega),
    toInt_small (by omega)]
  by_cases enough : op.toNat ≤ tail.length
  · rw [ite_eq_right (by omega), gap_ge (by omega)]
    go_run
    go_meet 0x2d8b36 [5 ↦ opcodeRecord op, 10 ↦ u 10, 18 ↦ d + BitVec.ofNat 64 off,
      20 ↦ BitVec.ofNat 64 (cap - off)] with w heap
    go_run
    rw [toNat_small (by omega), toNat_small (by omega), ite_eq_right (by omega)]
    go_run
    rw [toNat_small (by omega), ite_eq_right (by
      change ¬_ < (BitVec.ofNat 64 1).toNat
      rw [toNat_small (by omega)]
      omega)]
    go_run
    go_meet 0x2d8b76 [6 ↦ d + (BitVec.ofNat 64 off + 1#64), 10 ↦ u 10] with v heap
    go_run
    go_return
    have moved : BitVec.ofNat 64 off + BitVec.ofNat 64 (op.toNat + 1) =
        BitVec.ofNat 64 (off + (⟨op, tail.take op.toNat⟩ : Script.Token).byteSize) := by
      rw [Script.Token.byteSize, field_zero (.inl short), List.length_take, Nat.min_eq_left enough,
        ← BitVec.ofNat_add]
      congr 1
      omega
    next_token ((read_direct short).trans (ite_eq_left enough)) moved
    refine .front (k := off + 1) (c := cap - off - 1)
      (by simp only [readMemory]; rw [BitVec.ofNat_add]; bv_omega)
      (by simp only [readMemory]; bv_omega)
      (fun _ => by simp only [readMemory, BitVec.ofNat_add]) enough (by omega) (by omega)
      (by omega) ?_
    rw [← List.drop_drop, here]
    rfl
  · rw [ite_eq_left (by omega)]
    refine fail (op := op) rt lib table jumps code ⟨now.stores (by region), frame, spill, cells,
      away, far,
      by simp only [readMemory], link, thread, ?_, ?_, ?_, ?_, ?_⟩ (by tx_fact) (by tx_fact)
      (by tx_fact) (by simp only [readMemory]) (by rw [here]; simp) fun op' tail' at' => ?_
    iterate 5 simp only [readMemory]
    obtain ⟨rfl, rfl⟩ := List.cons.inj (here.symm.trans at')
    rw [read_direct short, ite_eq_right enough]

end BtcLean.Impl.ISA.RV64.Chain
