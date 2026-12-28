import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdNextFail
import BtcLean.Impl.ISA.RV64.Chain.Go.SliceStep
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Chain.NextDone

/-!
  # btcd's script tokenizer on RV64: the data behind a length field

  Checked claims:
  * `leads_nextData`: with the value of the field in a register, the tokenizer moves behind the
    data, or there is not enough data.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go BlockRules
open Wide

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {d width : Word}
  {cap off k n : Nat} {script tail body : List UInt8} {op : UInt8}

set_option quotPrecheck false in
/-- A call of Next. -/
local notation "Done" => Returned G ⟨btcdRV64TokenNextBase, u, start⟩
  [(u 2 + 8#64, 8), (u 10, 88)] (2 * G.fee) (NextOut G start (u 10) d cap off script)

set_option maxRecDepth 65536 in
/-- The field has `k` bytes and the value `n`. -/
theorem leads_nextData (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdSigOpsRV64.image m)
    (state : NextState G S u start d cap script.length off m)
    (top : r 2 = u 2 + 18446744073709551512#64) (thread' : r 27 = G.thread)
    (at5 : r 5 = opcodeRecord op) (at6 : r 6 = BitVec.ofNat 64 off)
    (at7 : r 7 = BitVec.ofNat 64 (tail.length + 1)) (at10 : r 10 = u 10)
    (at18 : r 18 = BitVec.ofNat 64 tail.length) (at19 : r 19 = width)
    (negative : width = 0#64 - BitVec.ofNat 64 k)
    (at20 : r 20 = BitVec.ofNat 64 (cap - off)) (at21 : r 21 = BitVec.ofNat 64 n)
    (at22 : r 22 = BitVec.ofNat 64 k)
    (self : readLE m (u 2 + 8#64) 8 = u 10)
    (small : script.length < 2 ^ 31) (roomy : script.length ≤ cap) (big : cap < 2 ^ 63)
    (here : script.drop off = op :: tail) (few : k ≤ 4) (fits : n < 2 ^ 32)
    (rest : k + body.length = tail.length)
    (place : n ≠ 0 → n ≤ body.length → r 9 + (BitVec.ofNat 64 k &&&
      BitVec.sshiftRight (0#64 - BitVec.ofNat 64 (cap - off - 1 - k)) 63) =
        d + BitVec.ofNat 64 (off + 1 + k))
    (behind : tail.drop k = body)
    (field : Script.Token.lengthFieldSize op = k)
    (read : Script.Token.read op tail =
      if n ≤ body.length then some (⟨op, body.take n⟩, body.drop n) else none) :
    Leads G.p G.lib ⟨0x2e54f0#64, r, m⟩ Done := by
  subst negative
  have barrier := rt.flag
  have fail := @leads_nextFail2
  have pos : (script.drop off).length = tail.length + 1 := by rw [here]; rfl
  rw [List.length_drop] at pos
  have kept := state
  obtain ⟨now, frame, spill, cells, away, far, back, link, thread, ptr, len, space, off', err⟩ :=
    state
  have still := now.world.still
  have skirts := now.skirts
  go_run
  have left : BitVec.ofNat 64 (tail.length + 1) +
      (0#64 - BitVec.ofNat 64 k + 18446744073709551615#64) = BitVec.ofNat 64 body.length := by
    clear place
    rw [← rest]
    bv_omega
  have space' : 0#64 - BitVec.ofNat 64 k + (BitVec.ofNat 64 (cap - off) + 18446744073709551615#64) =
      BitVec.ofNat 64 (cap - off - 1 - k) := by
    clear place
    bv_omega
  rw [left, space', narrow_ofNat, signed_small (by omega), toInt_small (by omega)]
  generalize r 9 + _ = p at place ⊢
  by_cases large : n < 2 ^ 31
  · rw [narrow_ofNat, signed_small large, toInt_small (by omega)]
    by_cases enough : n ≤ body.length
    · rw [ite_eq_right (by omega)]
      go_run
      rw [toInt_small (by omega), ite_eq_left (by omega)]
      go_run
      go_meet 0x2db204 [5 ↦ opcodeRecord op, 9 ↦ p, 10 ↦ u 10,
        18 ↦ BitVec.ofNat 64 (cap - off - 1 - k), 21 ↦ BitVec.ofNat 64 n] with w heap
      go_run
      rw [narrow_ofNat, signed_small large, toNat_small (by omega), toNat_small (by omega),
        ite_eq_right (by omega)]
      go_run
      go_meet 0x2db234 [9 ↦ p, 10 ↦ u 10] with v heap
      go_run
      go_return
      have moved : BitVec.ofNat 64 off +
          (BitVec.ofNat 64 n - (0#64 - BitVec.ofNat 64 k) + 1#64) =
          BitVec.ofNat 64 (off + (⟨op, body.take n⟩ : Script.Token).byteSize) := by
        clear place
        rw [Script.Token.byteSize, field, List.length_take, Nat.min_eq_left enough]
        bv_omega
      next_token (read.trans (ite_eq_left enough)) moved
      refine .front (k := off + 1 + k) (c := cap - off - 1 - k) (by simp only [readMemory])
        (by simp only [readMemory]) (fun any => ?_) enough (by omega) (by omega) (by omega) ?_
      · simp only [readMemory]
        exact place any enough
      rw [← behind, ← List.drop_drop, ← List.drop_drop, here]
      rfl
    · rw [ite_eq_left (by omega)]
      refine fail (op := op) rt lib table jumps code kept (by tx_fact) (by tx_fact)
        (by tx_fact) self (by rw [here]; simp) ?_
      intro op' tail' at'
      obtain ⟨rfl, rfl⟩ := List.cons.inj (here.symm.trans at')
      rw [read, ite_eq_right enough]
  · have low : (((BitVec.ofNat 64 n).setWidth 32).signExtend 64 |>.toInt) < 0 := by
      rw [narrow_ofNat, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_eq_toNat_cond,
        toNat_small32 fits]
      split_ifs <;> omega
    rw [ite_eq_right (by omega)]
    go_run
    rw [ite_eq_right (by omega)]
    refine fail (op := op) rt lib table jumps code kept (by tx_fact) (by tx_fact) (by tx_fact)
      self (by rw [here]; simp) ?_
    intro op' tail' at'
    obtain ⟨rfl, rfl⟩ := List.cons.inj (here.symm.trans at')
    rw [read, ite_eq_right (by omega)]

end BtcLean.Impl.ISA.RV64.Chain
