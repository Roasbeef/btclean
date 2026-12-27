import BtcLean.Impl.ISA.BlockRules.PushNumber
import BtcLean.Impl.ISA.X86.Chain.BtcdAddData
import BtcLean.Impl.ISA.X86.Chain.Go.Fewer
import BtcLean.Impl.ISA.X86.Chain.NumberState

/-!
  # btcd's ScriptBuilder.AddInt64 on x86-64

  The method writes an opcode for a small number. For another number it writes the bytes
  of the magnitude and the sign to a buffer and calls AddData. Here the script is empty and
  the number has 32 bits.

  Checked claims:
  * `leads_addInt`: the script is the push of the number.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Fresh BuilderAt Built)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {d : Word} {n : Nat}
  {bytes : List UInt8} {f g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- AddInt64 gives the bytes to AddData. -/
private theorem leads_giveNumber (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (state : NumberState G S r m d heap q) (length : bytes.length = n) (some : 1 ≤ n) (few : n ≤ 5)
    (plain : n = 1 → ∀ x ∈ bytes, 16 < x.toNat ∧ x.toNat ≠ 129)
    (at7 : q 7 = r 4 + 18446744073709551543#64) (at3 : q 3 = BitVec.ofNat 64 n)
    (value : Symbolic.Bytes heap (r 4 + 18446744073709551543#64) bytes) :
    Leads G.p G.lib ⟨0x797c5b#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64AddIntBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (r 0, 40), (d, 5)] (G.fee + 24) fun q heap => q 0 = r 0 ∧
          ∃ d', Built G.base m heap (r 0) (d, 5) d' (n + 1) (UInt8.ofNat n :: bytes)) := by
  obtain ⟨ready, args, cells, array, now, code, ⟨data, len, cap, fine⟩, mid, at0⟩ := state
  xgo_resume 144
  xgo_run
  have part : Covered [(r 4 + 18446744073709551543#64, n)]
      [(r 4 + 18446744073709551543#64, 9)] := fun s mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, .head _, fun x hit => lt_of_lt_of_le (b := n) hit (by omega)⟩
  rename' now => entry
  have now := entry
  have shown : Shown (reads G.p) 1 (r 4 + 18446744073709551543#64, 9) := by region
  xgo_call (fun ready : Ready G S _ _ _ [(r 4 + 18446744073709551543#64, 9)] _ _ =>
    leads_addData (d := d) rt msg types code length some few plain
      (ready.smaller part)) with q heap ⟨same, d', built⟩
  · exact shown_front shown (by omega)
  · exact Symbolic.Bytes.same value length (by region)
  · exact ⟨by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact⟩
  xgo_run
  xgo_return
  exact ⟨by xtx_fact, d', Built.start entry (by region) built⟩

/-- Show the state of the function again. -/
local macro "number_state" : tactic => `(tactic|
  exact ⟨by with_reducible assumption, by with_reducible assumption,
    by with_reducible assumption, by with_reducible assumption, by go_state,
    by with_reducible assumption, ⟨by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact⟩,
    by xgo_midway, by xtx_fact⟩)

private theorem add_front (a b c : Word) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

/-- Move a literal of an address to the end. -/
local macro "swap_literal" : tactic => `(tactic|
  (try rw [add_front]
   try simp only [addLiterals]))

/-- A store keeps the bytes in front of it. -/
local macro "front_same" : tactic => `(tactic| first
  | region
  | exact fun x hit => absurd hit (Nat.not_lt_zero _))

private theorem sign_bit (x : UInt8) :
    BitVec.setWidth 8 (BitVec.ofNat 64 x.toNat) &&& 128#8 = 0#8 ↔ x.toNat < 128 := by
  have all : ∀ i : Fin 256, BitVec.setWidth 8 (BitVec.ofNat 64 i) &&& 128#8 = 0#8 ↔
      (i : Nat) < 128 := by
    decide +kernel
  exact all ⟨x.toNat, x.toNat_lt⟩

private theorem or_sign {x : UInt8} (low : x.toNat < 128) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 x.toNat)) ||| 4294967168#32)))) =
        (x + 128).toBitVec := by
  have all : ∀ i : Fin 256, (i : Nat) < 128 →
      BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.setWidth 64
        (BitVec.setWidth 32 (BitVec.setWidth 8 (BitVec.ofNat 64 i)) ||| 4294967168#32)))) =
          BitVec.ofNat 8 i + 128#8 := by
    decide +kernel
  exact (all ⟨x.toNat, x.toNat_lt⟩ low).trans (by simp)

set_option maxRecDepth 65536 in
/-- AddInt64 writes the sign. The magnitude has the bytes `low` and `last`. -/
private theorem leads_numberSign (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (state : NumberState G S r m d heap q) {v : Int} {low : List UInt8} {last : UInt8} {i : Nat}
    (length : low.length = i) (few : i ≤ 3) (bound : -2 ^ 31 ≤ v) (bound' : v < 2 ^ 31)
    (small : ¬(v = -1 ∨ (1 ≤ v ∧ v ≤ 16))) (zero : v ≠ 0)
    (steps : ScriptNum.encode v = BlockRules.signed v low last)
    (at7 : q 7 = r 4 + 18446744073709551543#64) (at3 : q 3 = BitVec.ofNat 64 (i + 1))
    (at6 : q 6 = 9#64) (at8 : q 8 = BitVec.ofInt 64 v)
    (front : Symbolic.Bytes heap (r 4 + 18446744073709551543#64) low)
    (tail : readLE heap (r 4 + 18446744073709551543#64 + BitVec.ofNat 64 i) 1 =
      BitVec.ofNat 64 last.toNat) :
    Leads G.p G.lib ⟨0x797bed#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64AddIntBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (r 0, 40), (d, 5)] (G.fee + 24) fun q heap => q 0 = r 0 ∧
          ∃ d', Built G.base m heap (r 0) (d, 5) d' (pushInt64 v).length (pushInt64 v)) := by
  have five := encode_length_le_five bound bound'
  have pos := encode_length_pos zero
  have plain := encode_no_opcode small zero
  rw [pushInt64_large small zero five, List.length_cons]
  have give {q heap g} (state : NumberState G S r m d heap q) :=
    leads_giveNumber (f := f) (g := g) (fs := fs) rt msg types state (bytes := ScriptNum.encode v)
      rfl pos five plain
  rw [steps] at give ⊢
  have sign : (BitVec.ofInt 64 v).toInt = v := by
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
  obtain ⟨ready, args, cells, array, now, code, ⟨data, len, cap, fine⟩, mid, at0⟩ := id state
  xgo_resume 144
  interval_cases i
  all_goals
    simp only [BitVec.add_assoc, addLiterals, BitVec.add_zero] at tail
    xgo_run
    simp only [BlockRules.signed] at give ⊢
    by_cases yes : BitVec.setWidth 8 (BitVec.ofNat 64 last.toNat) &&& 128#8 = 0#8
    · have lt := (sign_bit last).mp yes
      simp only [ite_eq_left lt] at give ⊢
      rw [ite_eq_left yes]
      xgo_run
      rw [sign]
      by_cases up : 0 ≤ v
      · simp only [ite_eq_right (Int.not_lt.mpr up)] at give ⊢
        rw [ite_eq_left up]
        refine give (by number_state) (by xtx_fact)
          (by simp only [↓readPut, readKnown, List.length_append, length, List.length_cons,
            List.length_nil]) (Symbolic.Bytes.append front ?_)
        rw [length]
        simp only [BitVec.add_assoc, addLiterals, BitVec.add_zero]
        exact byte_loaded tail
      · simp only [ite_eq_left (Int.not_le.mp up)] at give ⊢
        rw [ite_eq_right up]
        xgo_run 763
        refine give (by number_state) (by xtx_fact)
          (by simp only [↓readPut, readKnown, List.length_append, length, List.length_cons,
            List.length_nil])
          (Symbolic.Bytes.append (Symbolic.Bytes.same front length (by front_same)) ?_)
        rw [length]
        simp only [BitVec.add_assoc, addLiterals, BitVec.add_zero]
        exact byte_stored (or_sign lt)
    · have ge := (sign_bit last).not.mp yes
      simp only [ite_eq_right ge] at give ⊢
      have two : ∀ x : UInt8, low ++ [last, x] = (low ++ [last]) ++ [x] := fun x => by simp
      rw [ite_eq_right yes]
      xgo_run
      rw [sign]
      by_cases up : 0 ≤ v
      all_goals
        first
        | (rw [ite_eq_left up]; simp only [ite_eq_right (Int.not_lt.mpr up)] at give ⊢)
        | (rw [ite_eq_right up]; simp only [ite_eq_left (Int.not_le.mp up)] at give ⊢)
        xgo_run 763
        refine give (by number_state) (by xtx_fact)
          (by simp only [↓readPut, readKnown, List.length_append, length, List.length_cons,
            List.length_nil]) ?_
        rw [two]
        refine Symbolic.Bytes.append (Symbolic.Bytes.append (Symbolic.Bytes.same front
          length (by front_same)) ?_) ?_
        all_goals simp only [length, BitVec.add_assoc, addLiterals, BitVec.add_zero,
          List.length_append, List.length_cons, List.length_nil]
        · exact Symbolic.Bytes.same (n := 1) (byte_loaded tail) rfl (by region)
        · exact byte_stored (by decide)

end BtcLean.Impl.ISA.X86.Chain
