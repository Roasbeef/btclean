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

set_option maxRecDepth 65536 in
/-- AddInt64 has written the bytes of the magnitude. -/
private theorem leads_numberEnd (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    {v : Int} (bound : -2 ^ 31 ≤ v) (bound' : v < 2 ^ 31)
    (small : ¬(v = -1 ∨ (1 ≤ v ∧ v ≤ 16))) (zero : v ≠ 0) {i : Nat} {done : List UInt8}
    (state : NumberState G S r m d heap q) (length : done.length = i) (most : i ≤ 4)
    (steps : ScriptNum.magnitudeBytes v.natAbs = done) (at2 : q 2 = 0#64)
    (at7 : q 7 = r 4 + 18446744073709551543#64) (at3 : q 3 = BitVec.ofNat 64 i)
    (at6 : q 6 = 9#64) (at8 : q 8 = BitVec.ofInt 64 v)
    (front : Symbolic.Bytes heap (r 4 + 18446744073709551543#64) done) :
    Leads G.p G.lib ⟨0x797b64#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64AddIntBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (r 0, 40), (d, 5)] (G.fee + 24) fun q heap => q 0 = r 0 ∧
          ∃ d', Built G.base m heap (r 0) (d, 5) d' (pushInt64 v).length (pushInt64 v)) := by
  obtain ⟨low, last, eq, -⟩ := ScriptNum.magnitudeBytes_eq_append (Int.natAbs_ne_zero.mpr zero)
  obtain rfl := steps.symm.trans eq
  rw [List.length_append, List.length_cons, List.length_nil] at length
  subst length
  have code := state.code
  xgo_run 653
  refine leads_numberSign rt msg types state rfl (by omega) bound bound' small zero
    (encode_steps eq) at7 at3 at6 at8 (fun i lt => ?_) ?_
  · have := front i (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left lt] at this
  · have := front low.length (by simp)
    rw [Btcd.RiscV.readByte, this, List.getElem_append_right le_rfl]
    apply BitVec.eq_of_toNat_eq
    have lt := last.toNat_lt
    simp

set_option maxRecDepth 65536 in
/-- AddInt64 writes the bytes of the magnitude. It has written `done`. -/
private theorem leads_numberLoop (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    {v : Int} (bound : -2 ^ 31 ≤ v) (bound' : v < 2 ^ 31)
    (small : ¬(v = -1 ∨ (1 ≤ v ∧ v ≤ 16))) (zero : v ≠ 0) {k : Nat} :
    ∀ {i rest : Nat} {done : List UInt8} {heap : Memory} {q : Nat → Word} {g : Flags}
      (_state : NumberState G S r m d heap q) (_length : done.length = i) (_left : i + k = 4)
      (_less : rest < 256 ^ k)
      (_steps : ScriptNum.magnitudeBytes v.natAbs = done ++ ScriptNum.magnitudeBytes rest)
      (_at2 : q 2 = BitVec.ofNat 64 rest)
      (_at7 : q 7 = r 4 + 18446744073709551543#64) (_at3 : q 3 = BitVec.ofNat 64 i)
      (_at6 : q 6 = 9#64) (_at8 : q 8 = BitVec.ofInt 64 v)
      (_front : Symbolic.Bytes heap (r 4 + 18446744073709551543#64) done),
    Leads G.p G.lib ⟨0x797b64#64, q, g, heap, fs⟩
      (Returned G ⟨btcdAMD64AddIntBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (r 0, 40), (d, 5)] (G.fee + 24) fun q heap => q 0 = r 0 ∧
          ∃ d', Built G.base m heap (r 0) (d, 5) d' (pushInt64 v).length (pushInt64 v)) := by
  induction k with
  | zero =>
    intro i rest done heap q g state length left less steps at2 at7 at3 at6 at8 front
    obtain rfl := Nat.lt_one_iff.mp less
    exact leads_numberEnd rt msg types bound bound' small zero state length (by omega)
      (by simpa using steps) at2 at7 at3 at6 at8 front
  | succ k ih =>
    intro i rest done heap q g state length left less steps at2 at7 at3 at6 at8 front
    have big : rest < 2 ^ 32 := less.trans_le (by
      calc 256 ^ (k + 1) ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ 32 := by decide)
    have value : (BitVec.ofNat 64 rest).toInt = rest := by
      rw [BitVec.toInt_eq_toNat_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
    rcases Nat.eq_zero_or_pos rest with rfl | more
    · exact leads_numberEnd rt msg types bound bound' small zero state length (by omega)
        (by simpa using steps) at2 at7 at3 at6 at8 front
    obtain ⟨ready, args, cells, array, now, code, ⟨data, len, cap, fine⟩, mid, at0⟩ := id state
    xgo_resume 144
    xgo_run
    rw [value, ite_eq_right (by omega)]
    rw [ScriptNum.magnitudeBytes_of_ne_zero (n := rest) (by omega), List.append_cons] at steps
    have quotient : rest / 256 < 256 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact less
    have fits : i ≤ 3 := by omega
    have longer : (done ++ [UInt8.ofNat (rest % 256)]).length = i + 1 := by
      rw [List.length_append, length, List.length_singleton]
    interval_cases i
    all_goals
      xgo_run 516
      refine ih (by number_state) longer (by omega) quotient
        steps (by simp only [↓readPut, next_byte_word (big.trans (by decide))])
        (by xtx_fact) (by simp only [↓readPut]) (by xtx_fact) (by xtx_fact)
        (Symbolic.Bytes.append (Symbolic.Bytes.same front length (by front_same)) ?_)
      simp only [length, BitVec.add_assoc, addLiterals, BitVec.add_zero]
      refine byte_stored ?_
      rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
      exact low_byte_word rest

private theorem is_minus_one {v : Int} (bound : -2 ^ 31 ≤ v) (bound' : v < 2 ^ 31) :
    BitVec.ofInt 64 v = 18446744073709551615#64 ↔ v = -1 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofInt]
  simp only [BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- AddInt64 gets the builder and a number of 32 bits. -/
theorem leads_addInt (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (code : Linked G.p BtcdBlockContextAMD64.image m)
    {v : Int} (bound : -2 ^ 31 ≤ v) (bound' : v < 2 ^ 31)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0, 40), (d, 5)] [] (G.deep + 112 + 88 + 152)
      (G.fee + 24))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16))
    (cells : Owned (reads G.p) (writes G.p) 8 (r 0, 40))
    (array : Owned (reads G.p) (writes G.p) 1 (d, 5)) (at3 : r 3 = BitVec.ofInt 64 v)
    (at_ : BuilderAt m (r 0) d 0 5) :
    Leads G.p G.lib ⟨btcdAMD64AddIntBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64AddIntBase, r, f, m, fs⟩
        [(r 4 + 8#64, 16), (r 0, 40), (d, 5)] (G.fee + 24) fun q heap => q 0 = r 0 ∧
          ∃ d', Built G.base m heap (r 0) (d, 5) d' (pushInt64 v).length (pushInt64 v)) := by
  obtain ⟨data, len, cap, fine⟩ := at_
  have sign : (BitVec.ofInt 64 v).toInt = v := by
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
  have none : BitVec.ofInt 64 v = 0#64 ↔ v = 0 := by
    rw [← BitVec.toInt_inj, sign]
    exact .rfl
  have whole := ready
  xgo_start 144
  have old : Fresh G.base m m [(d, 5)] (d, 1) := fun x hit => by
    have hit' : Hits (d, 5) x := lt_of_lt_of_le (b := 1) hit (Nat.le_add_left 1 4)
    have able := now.able (d, 5) (by simp) x hit'
    exact ⟨able.1, able.2.1, (now.held (d, 5) (by simp) x hit').live, fun _ => ⟨_, .head _, hit'⟩⟩
  xgo_run
  by_cases zero : BitVec.ofInt 64 v = 0#64
  · rw [ite_eq_left zero]
    obtain rfl := none.mp zero
    xgo_run
    xgo_return
    refine ⟨by xtx_fact, d, old.later ((now.stores (by region)).held (d, 5) (by simp)) fun x hit =>
      lt_of_lt_of_le (b := 1) hit (Nat.le_add_left 1 4), owned_first array, ?_, ?_, ?_, ?_⟩
    · simp only [readMemory]
    · simp only [readMemory]
      rfl
    · simp only [readMemory]
    · exact byte_stored (x := 0) rfl
  have some' := none.not.mp zero
  rw [ite_eq_right zero]
  xgo_run
  refine leads_shared 0x797a06#64 (fun u heap => Midway G 144 r m u heap ∧ u 1 = 5#64 ∧
    u 2 = 1#64 ∧ u 8 = d ∧ u 0 = r 0 ∧ u 3 = BitVec.ofInt 64 v ∧ (v = -1 ∨ (1 ≤ v ∧ v ≤ 16)))
    (fun u g ⟨mid, at1, at2, at8, at0, at3, small⟩ => ?_) fun few => ?_
  · obtain ⟨top_now, base_now, thread_now, low_now, high_now, forward_now, back, saved⟩ := mid
    simp only [subLiteral] at top_now base_now saved
    xgo_run
    xgo_return
    have eq : pushInt64 v = [UInt8.ofNat (v + 0x50).toNat] := ite_eq_left small
    rw [eq]
    refine ⟨by xtx_fact, d, old.later ((now.stores (by region)).held (d, 5) (by simp)) fun x hit =>
      lt_of_lt_of_le (b := 1) hit (Nat.le_add_left 1 4), owned_first array, ?_, ?_, ?_, ?_⟩
    · simp only [readMemory]
    · simp only [readMemory]
      rfl
    · simp only [readMemory]
    · refine byte_stored ?_
      rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
      exact opcode_byte small
  by_cases minus : BitVec.ofInt 64 v = 18446744073709551615#64
  · rw [ite_eq_left minus]
    exact few _ _ ⟨by xgo_midway, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact,
      .inl ((is_minus_one bound bound').mp minus)⟩
  rw [ite_eq_right minus]
  xgo_run
  by_cases small : (BitVec.ofInt 64 v + 18446744073709551615#64).toNat ≤ 15
  · rw [ite_eq_left small]
    exact few _ _ ⟨by xgo_midway, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact,
      .inr ((has_opcode bound bound').mp small)⟩
  have plain : ¬(v = -1 ∨ (1 ≤ v ∧ v ≤ 16)) := fun h =>
    h.elim ((is_minus_one bound bound').not.mp minus) ((has_opcode bound bound').not.mp small)
  have word := magnitude_word bound bound'
  have less : v.natAbs < 256 ^ 4 := by omega
  rw [ite_eq_right small]
  xgo_run 516
  have value : (if (BitVec.ofInt 64 v).toInt < 0 then -BitVec.ofInt 64 v
      else BitVec.ofInt 64 v) = BitVec.ofNat 64 v.natAbs := by
    rw [sign, ← word]
    by_cases up : 0 ≤ v
    · rw [ite_eq_right (Int.not_lt.mpr up), ite_eq_left up]
    · rw [ite_eq_left (Int.not_le.mp up), ite_eq_right up]
      exact (BitVec.zero_sub _).symm
  exact leads_numberLoop rt msg types bound bound' plain some' (i := 0) (done := [])
    (by number_state) rfl rfl less rfl (by simp only [↓readPut, value])
    (by xtx_fact) (by simp only [↓readPut]) (by xtx_fact) (by xtx_fact)
    fun _ lt => absurd lt (Nat.not_lt_zero _)

end BtcLean.Impl.ISA.X86.Chain
