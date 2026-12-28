import BtcLean.Impl.ISA.X86.Chain.BtcdNextFail
import BtcLean.Impl.ISA.X86.Chain.Go.SliceMask

/-!
  # btcd's script tokenizer on x86-64: the data behind a length field

  Checked claims:
  * `leads_nextData`: with the value of the field in a register, the tokenizer moves behind the
    data, or there is not enough data.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now TokenizerAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {f f₀ : Flags}
  {d fs : Word} {cap off k n : Nat} {script tail body : List UInt8} {op : UInt8}

set_option quotPrecheck false in
/-- A call of Next. -/
local notation "Done" => Returned G ⟨btcdAMD64TokenNextBase, u, f₀, start, fs⟩
  [(u 4 + 8#64, 8), (u 0, 88)] (2 * G.fee) (NextOut G start (u 0) d cap off script)

set_option maxRecDepth 65536 in
/-- The field has `k` bytes and the value `n`. -/
theorem leads_nextData (rt : Runtime G) (lib : TokenLibrary G) (table : OpcodeRecords G S)
    (ready : Ready G S u start [(u 4 + 8#64, 8), (u 0, 88)] [] (G.deep + 120) (2 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (u 4 + 8#64, 8))
    (cells : Owned (reads G.p) (writes G.p) 8 (u 0, 88))
    (state : NextState G S u start d cap script.length off r m)
    (at0 : r 0 = u 0) (at2 : r 2 = 0xfc3ce0#64) (at3 : r 3 = BitVec.ofNat 64 (32 * op.toNat))
    (at6 : r 6 = BitVec.ofNat 64 k) (at8 : r 8 = BitVec.ofNat 64 (cap - off))
    (at12 : r 12 = BitVec.ofNat 64 (tail.length + 1)) (at13 : r 13 = BitVec.ofNat 64 off)
    (at15 : r 15 = BitVec.ofNat 64 n) (self : readLE m (u 4 + 8#64) 8 = u 0)
    (record : readLE m (u 4 + 18446744073709551576#64) 8 = opcodeRecord op)
    (small : script.length < 2 ^ 31) (roomy : script.length ≤ cap) (big : cap < 2 ^ 63)
    (here : script.drop off = op :: tail) (few : k ≤ 4) (fits : n < 2 ^ 32)
    (rest : k + body.length = tail.length)
    (place : n ≠ 0 → n ≤ body.length → (BitVec.sshiftRight
      (-BitVec.ofNat 64 (cap - off - 1 - k)) 63 &&& BitVec.ofNat 64 k) + r 7 =
        d + BitVec.ofNat 64 (off + 1 + k))
    (behind : tail.drop k = body)
    (field : Script.Token.lengthFieldSize op = k)
    (read : Script.Token.read op tail =
      if n ≤ body.length then some (⟨op, body.take n⟩, body.drop n) else none) :
    Leads G.p G.lib ⟨0x7a30e9#64, r, f, m, fs⟩ Done := by
  have barrier := rt.flag
  have fail := @leads_nextFail2
  have pos : (script.drop off).length = tail.length + 1 := by rw [here]; rfl
  rw [List.length_drop] at pos
  obtain ⟨now, code, mid, ptr, len, space, off', err⟩ := state
  xgo_resume 112
  xgo_run
  have left : BitVec.ofNat 64 (tail.length + 1) - BitVec.ofNat 64 k + 18446744073709551615#64 =
      BitVec.ofNat 64 body.length := by
    clear place
    rw [← rest]
    bv_omega
  have space' : BitVec.ofNat 64 (cap - off) - BitVec.ofNat 64 k + 18446744073709551615#64 =
      BitVec.ofNat 64 (cap - off - 1 - k) := by
    clear place
    bv_omega
  rw [left, space', narrow_ofNat, narrow_ofNat, toInt_small32 (by omega)]
  generalize _ + r 7 = p at place ⊢
  have none (short : ¬n ≤ body.length) (op' : UInt8) (tail' : List UInt8)
      (at' : script.drop off = op' :: tail') : Script.Token.read op' tail' = none := by
    obtain ⟨rfl, rfl⟩ := List.cons.inj (here.symm.trans at')
    rw [read, ite_eq_right short]
  by_cases large : n < 2 ^ 31
  · rw [toInt_small32 large]
    by_cases enough : n ≤ body.length
    · rw [ite_eq_right (by omega)]
      xgo_run
      rw [narrow_ofNat, toInt_small32 large, ite_eq_left (by omega)]
      xgo_run
      xgo_meet 0x7a31da [0 ↦ u 0, 1 ↦ p, 3 ↦ opcodeRecord op,
        8 ↦ BitVec.ofNat 64 (cap - off - 1 - k), 15 ↦ BitVec.ofNat 64 n] with w heap
      xgo_run
      rw [narrow_ofNat, signed_small large, toNat_small (by omega), toNat_small (by omega),
        ite_eq_right (by omega)]
      xgo_run
      xgo_meet 0x7a320c [0 ↦ u 0, 1 ↦ p] with v heap
      xgo_run
      xgo_return
      have moved : ((((BitVec.ofNat 64 n + BitVec.ofNat 64 k).setWidth 32).setWidth 64 +
          BitVec.ofNat 64 off).setWidth 32 |>.setWidth 64 |> (· + 1#64)).setWidth 32 =
          BitVec.ofNat 32 (off + (⟨op, body.take n⟩ : Script.Token).byteSize) := by
        clear place
        rw [Script.Token.byteSize, field, List.length_take, Nat.min_eq_left enough]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      xnext_token (read.trans (ite_eq_left enough)) moved
      refine .front (k := off + 1 + k) (c := cap - off - 1 - k) (by simp only [readMemory])
        (by simp only [readMemory]) (fun any => ?_) enough (by omega) (by omega) (by omega) ?_
      · simp only [readMemory]
        exact place any enough
      rw [← behind, ← List.drop_drop, ← List.drop_drop, here]
      rfl
    · rw [ite_eq_left (by omega)]
      exact fail (op := op) rt lib table ready spill cells
        ⟨now, code, by xgo_midway, ptr, len, space, off', err⟩ (by xtx_fact) (by xtx_fact) self
        (by rw [here]; simp) (none enough)
  · have low : (BitVec.ofNat 32 n).toInt < 0 := by
      rw [BitVec.toInt_eq_toNat_cond, toNat_small32 fits]
      split_ifs <;> omega
    rw [ite_eq_right (by omega)]
    xgo_run
    rw [narrow_ofNat, ite_eq_right (by omega)]
    exact fail (op := op) rt lib table ready spill cells
      ⟨now, code, by xgo_midway, ptr, len, space, off', err⟩ (by xtx_fact) (by xtx_fact) self
      (by rw [here]; simp) (none (by omega))

end BtcLean.Impl.ISA.X86.Chain
