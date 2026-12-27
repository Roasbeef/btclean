import BtcLean.Impl.ISA.X86.Chain.BtcdNextFail
import BtcLean.Impl.ISA.X86.Chain.Go.SliceMask

/-!
  # btcd's script tokenizer on x86-64: short pushes

  Checked claims:
  * `leads_nextDirect`: the tokenizer moves behind the data, or there is not enough data.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now TokenizerAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {f f₀ : Flags}
  {d fs : Word} {cap off : Nat} {script tail : List UInt8} {op : UInt8}

set_option quotPrecheck false in
/-- A call of Next. -/
local notation "Done" => Returned G ⟨btcdAMD64TokenNextBase, u, f₀, start, fs⟩
  [(u 4 + 8#64, 8), (u 0, 88)] (2 * G.fee) (NextOut G start (u 0) d cap off script)

set_option maxRecDepth 65536 in
/-- A push of at most 75 bytes. -/
theorem leads_nextDirect (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (ready : Ready G S u start [(u 4 + 8#64, 8), (u 0, 88)] [] (G.deep + 120) (2 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 8))
    (cells : Owned (reads G.p) (writes G.p) 8 (u 0, 88))
    (state : NextState G S u start d cap script.length off r m)
    (at0 : r 0 = u 0) (at1 : r 1 = d) (at2 : r 2 = 0xfaeb20#64)
    (at3 : r 3 = BitVec.ofNat 64 (32 * op.toNat)) (at6 : r 6 = BitVec.ofNat 64 (op.toNat + 1))
    (at7 : r 7 = opcodeRecord op) (at8 : r 8 = BitVec.ofNat 64 cap)
    (at12 : r 12 = BitVec.ofNat 64 script.length) (at13 : r 13 = BitVec.ofNat 64 off)
    (at15 : r 15 = BitVec.ofNat 64 off) (self : readLE m (u 4 + 8#64) 8 = u 0)
    (small : script.length < 2 ^ 31) (roomy : script.length ≤ cap) (big : cap < 2 ^ 63)
    (here : script.drop off = op :: tail) (some : 0 < op.toNat) (short : op.toNat ≤ 75) :
    Leads G.p G.lib ⟨0x79fefb#64, r, f, m, fs⟩ Done := by
  have barrier := rt.flag
  have own := table.own.part (opcodeRecord_part op)
  have shown : Shown (reads G.p) 8 (opcodeRecord op, 32) := table.record op
  have width := (table.width op).trans (width_direct short)
  rw [opcodeRecord] at own shown
  simp only [opcodeRecord, BitVec.add_assoc, BitVec.reduceAdd] at width
  have fail := @leads_nextFail1
  have pos : (script.drop off).length = tail.length + 1 := by rw [here]; rfl
  rw [List.length_drop] at pos
  obtain ⟨now, code, mid, ptr, len, space, off', err⟩ := state
  xgo_resume 112
  xgo_run
  rw [gap_ge (by omega), gap_ge (by omega), mask_kept (by omega) (by omega),
    toInt_small (by omega), toInt_small (by omega)]
  by_cases enough : op.toNat ≤ tail.length
  · rw [ite_eq_right (by omega)]
    xgo_run
    xgo_meet 0x79ff32 [0 ↦ u 0, 1 ↦ d, 2 ↦ 0xfaeb20#64, 3 ↦ BitVec.ofNat 64 (32 * op.toNat),
      7 ↦ opcodeRecord op, 8 ↦ BitVec.ofNat 64 off, 9 ↦ BitVec.ofNat 64 (cap - off)]
      with w heap
    xgo_run
    rw [toNat_small (by omega), toNat_small (by omega), ite_eq_right (by omega)]
    xgo_run
    rw [toNat_small (by omega), ite_eq_right (by
      change ¬_ < (BitVec.ofNat 64 1).toNat
      rw [toNat_small (by omega)]
      omega)]
    xgo_run
    xgo_meet 0x79ff83 [0 ↦ u 0, 1 ↦ d + BitVec.ofNat 64 off + 1#64] with v heap
    xgo_run
    xgo_return
    have moved : (BitVec.ofNat 64 (op.toNat + 1)).setWidth 32 + (BitVec.ofNat 64 off).setWidth 32 =
        BitVec.ofNat 32 (off + (⟨op, tail.take op.toNat⟩ : Script.Token).byteSize) := by
      rw [Script.Token.byteSize, field_zero (.inl short), List.length_take, Nat.min_eq_left enough,
        narrow_ofNat, narrow_ofNat, ← BitVec.ofNat_add]
      congr 1
      omega
    xnext_token ((read_direct short).trans (ite_eq_left enough)) moved
    refine .front (k := off + 1) (c := cap - off - 1)
      (by simp only [readMemory]; rw [BitVec.ofNat_add]; bv_omega)
      (by simp only [readMemory]; bv_omega)
      (fun _ => by simp only [readMemory, BitVec.ofNat_add]) enough (by omega)
      (by omega) (by omega) ?_
    rw [← List.drop_drop, here]
    rfl
  · rw [ite_eq_left (by omega)]
    refine fail (op := op) rt lib table ready spill cells
      ⟨now, code, by xgo_midway, ptr, len, space, off', err⟩ (by xtx_fact) (by xtx_fact) self
      (by rw [here]; simp) fun op' tail' at' => ?_
    obtain ⟨rfl, rfl⟩ := List.cons.inj (here.symm.trans at')
    rw [read_direct short, ite_eq_right enough]

end BtcLean.Impl.ISA.X86.Chain
