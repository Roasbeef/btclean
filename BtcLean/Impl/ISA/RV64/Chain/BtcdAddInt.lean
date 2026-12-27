import BtcLean.Impl.ISA.BlockRules.PushNumber
import BtcLean.Impl.ISA.RV64.Chain.BtcdAddData
import BtcLean.Impl.ISA.RV64.Chain.Go.Fewer
import BtcLean.Impl.ISA.RV64.Chain.NumberState

/-!
  # btcd's ScriptBuilder.AddInt64 on RV64

  The method writes an opcode for a small number. For another number it writes the bytes
  of the magnitude and the sign to a buffer and calls AddData. Here the script is empty and
  the number has 32 bits.

  Checked claims:
  * `leads_addInt`: the script is the push of the number.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open Wide Go

variable {G : Program} {S : Given} {r q : Nat → Word} {m heap : Memory} {d : Word} {n : Nat}
  {bytes : List UInt8}

/-- The first bytes. -/
private theorem shown_front {read : Word → Prop} {a : Word} {c : Nat}
    (own : Shown read 1 (a, c)) (le : n ≤ c) : Shown read 1 (a, n) := by
  have near : ((0 : Word) - 0).toNat + n ≤ c := by
    change 0 + n ≤ c
    omega
  exact ⟨Nat.mod_one _, span_of .base .base near own.read⟩

/-- One stored byte. -/
private theorem byte_stored {a w : Word} {x : UInt8} (eq : w.setWidth 8 = x.toBitVec) :
    Symbolic.Bytes (Btcd.RiscV.storeLE 1 m a w) a [x] := by
  intro i lt
  obtain rfl : i = 0 := Nat.lt_one_iff.mp lt
  rw [BitVec.add_zero, Btcd.RiscV.storeLE, BitVec.sub_self]
  exact (ite_eq_left (by decide)).trans eq

/-- One loaded byte. -/
private theorem byte_loaded {a : Word} {x : UInt8} (eq : readLE m a 1 = BitVec.ofNat 64 x.toNat) :
    Symbolic.Bytes m a [x] := by
  intro i lt
  obtain rfl : i = 0 := Nat.lt_one_iff.mp lt
  rw [BitVec.add_zero]
  rw [Btcd.RiscV.readByte] at eq
  have := congrArg BitVec.toNat eq
  have small := (m a).isLt
  have small' := x.toNat_lt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  change (m a).toNat = x.toNat
  omega

set_option maxRecDepth 65536 in
/-- AddInt64 gives the bytes to AddData. -/
private theorem leads_giveNumber (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (state : NumberState G S r m d heap q) (length : bytes.length = n) (some : 1 ≤ n) (few : n ≤ 5)
    (plain : n = 1 → ∀ x ∈ bytes, 16 < x.toNat ∧ x.toNat ≠ 129)
    (at6 : q 6 = r 2 + 18446744073709551551#64) (at11 : q 11 = BitVec.ofNat 64 n)
    (value : Symbolic.Bytes heap (r 2 + 18446744073709551551#64) bytes) :
    Leads G.p G.lib ⟨0x2d254a#64, q, heap⟩ (Returned G ⟨btcdRV64AddIntBase, r, m⟩
      [(r 2 + 8#64, 16), (r 10, 40), (d, 5)] (G.fee + 24) fun q heap => q 10 = r 10 ∧
        ∃ d', Built G m heap (r 10) (d, 5) d' (n + 1) (UInt8.ofNat n :: bytes)) := by
  obtain ⟨now, jumps, code, frame, away, separate0, separate1, link, thread', args, cells, array,
    at_, back, top, thread, at10⟩ := state
  have still := now.world.still
  have skirts := now.skirts
  go_run
  have part : Covered [(r 2 + 18446744073709551551#64, n)]
      [(r 2 + 18446744073709551551#64, 9)] := fun s mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, .head _, fun x hit => lt_of_lt_of_le (b := n) hit (by omega)⟩
  rename' now => entry
  have now := entry
  have shown : Shown G.p.readable 1 (r 2 + 18446744073709551551#64, 9) := by region
  go_call (fun ready : Ready G S _ _ _ [(r 2 + 18446744073709551551#64, 9)] _ _ =>
    leads_addData (d := d) rt msg types jumps code length some few plain
      (ready.fewer part)) with q heap ⟨same, d', built⟩
  · exact shown_front shown (by omega)
  go_run
  go_return
  exact ⟨trivial, d', Built.start entry (by region) built⟩

/-- Show the state of the function again. -/
local macro "number_state" : tactic => `(tactic|
  (refine NumberState.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (BuilderAt.mk ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_
   <;> first
    | with_reducible assumption
    | go_state
    | (simp only [↓readPut, readMemory] <;> with_reducible assumption)))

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

private theorem or_byte {x : UInt8} (low : x.toNat < 128) :
    (BitVec.ofNat 64 x.toNat ||| 18446744073709551488#64).setWidth 8 = (x + 128).toBitVec := by
  have all : ∀ i : Fin 256, (i : Nat) < 128 →
      (BitVec.ofNat 64 i ||| 18446744073709551488#64).setWidth 8 = BitVec.ofNat 8 i + 128#8 := by
    decide +kernel
  exact (all ⟨x.toNat, x.toNat_lt⟩ low).trans (by simp)

private theorem high_bit (x : UInt8) : BitVec.ofNat 64 x.toNat &&& 128#64 = 0#64 ↔
    x.toNat < 128 := by
  have all : ∀ i : Fin 256, BitVec.ofNat 64 i &&& 128#64 = 0#64 ↔ (i : Nat) < 128 := by
    decide +kernel
  exact all ⟨x.toNat, x.toNat_lt⟩

set_option maxRecDepth 65536 in
/-- AddInt64 writes the sign. The magnitude has the bytes `low` and `last`. -/
private theorem leads_numberSign (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (state : NumberState G S r m d heap q) {v : Int} {low : List UInt8} {last : UInt8} {i : Nat}
    (length : low.length = i) (few : i ≤ 3) (bound : -2 ^ 31 ≤ v) (bound' : v < 2 ^ 31)
    (small : ¬(v = -1 ∨ (1 ≤ v ∧ v ≤ 16))) (zero : v ≠ 0)
    (steps : ScriptNum.encode v = signed v low last)
    (at6 : q 6 = r 2 + 18446744073709551551#64) (at8 : q 8 = BitVec.ofNat 64 (i + 1))
    (at9 : q 9 = 9#64) (at11 : q 11 = BitVec.ofInt 64 v)
    (front : Symbolic.Bytes heap (r 2 + 18446744073709551551#64) low)
    (tail : readLE heap (r 2 + 18446744073709551551#64 + BitVec.ofNat 64 i) 1 =
      BitVec.ofNat 64 last.toNat) :
    Leads G.p G.lib ⟨0x2d24e2#64, q, heap⟩ (Returned G ⟨btcdRV64AddIntBase, r, m⟩
      [(r 2 + 8#64, 16), (r 10, 40), (d, 5)] (G.fee + 24) fun q heap => q 10 = r 10 ∧
        ∃ d', Built G m heap (r 10) (d, 5) d' (pushInt64 v).length (pushInt64 v)) := by
  have five := encode_length_le_five bound bound'
  have pos := encode_length_pos zero
  have plain := encode_plain small zero
  rw [pushInt64_large small zero five, List.length_cons]
  have give {q heap} (state : NumberState G S r m d heap q) :=
    leads_giveNumber rt msg types state (bytes := ScriptNum.encode v) rfl pos five plain
  rw [steps] at give ⊢
  have sign : (BitVec.ofInt 64 v).toInt = v := by
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
  obtain ⟨now, jumps, code, frame, away, separate0, separate1, link, thread', args, cells, array,
    ⟨data, len, cap, fine⟩, back, top, thread, at10⟩ := id state
  have still := now.world.still
  have skirts := now.skirts
  interval_cases i
  all_goals
    simp only [BitVec.add_assoc, addLiterals, BitVec.add_zero] at tail
    go_run 588
    swap_literal
    go_run
    simp only [signed] at give ⊢
    refine leads_branch (fun yes => ?_) fun no => ?_
    · have lt := (high_bit last).mp yes
      simp only [ite_eq_left lt] at give ⊢
      go_run
      rw [sign]
      refine leads_branch (fun up => ?_) fun down => ?_
      · simp only [ite_eq_right (Int.not_lt.mpr up)] at give ⊢
        go_run 682
        refine give (by number_state) (by simp only [↓readPut])
          (by simp only [↓readPut, List.length_append, length, List.length_cons, List.length_nil])
          (Symbolic.Bytes.append front ?_)
        rw [length]
        simp only [BitVec.add_assoc, addLiterals, BitVec.add_zero]
        exact byte_loaded tail
      · simp only [ite_eq_left (Int.not_le.mp down)] at give ⊢
        go_run 682
        refine give (by number_state) (by simp only [↓readPut])
          (by simp only [↓readPut, List.length_append, length, List.length_cons, List.length_nil])
          (Symbolic.Bytes.append (Symbolic.Bytes.same front length (by front_same)) ?_)
        rw [length]
        simp only [BitVec.add_assoc, addLiterals, BitVec.add_zero]
        exact byte_stored (or_byte lt)
    · have ge := (high_bit last).not.mp no
      simp only [ite_eq_right ge] at give ⊢
      have two : ∀ x : UInt8, low ++ [last, x] = (low ++ [last]) ++ [x] := fun x => by simp
      go_run
      rw [sign]
      refine leads_branch (fun up => ?_) fun down => ?_
      · simp only [ite_eq_right (Int.not_lt.mpr up)] at give ⊢
        go_run 660
        swap_literal
        go_run 682
        refine give (by number_state) (by simp only [↓readPut])
          (by simp only [↓readPut, List.length_append, length, List.length_cons, List.length_nil])
          ?_
        rw [two]
        refine Symbolic.Bytes.append (Symbolic.Bytes.append (Symbolic.Bytes.same front
          length (by front_same)) ?_) ?_
        all_goals simp only [length, BitVec.add_assoc, addLiterals, BitVec.add_zero,
          List.length_append, List.length_cons, List.length_nil]
        · exact Symbolic.Bytes.same (n := 1) (byte_loaded tail) rfl (by region)
        · exact byte_stored (by decide)
      · simp only [ite_eq_left (Int.not_le.mp down)] at give ⊢
        go_run 660
        swap_literal
        go_run 682
        refine give (by number_state) (by simp only [↓readPut])
          (by simp only [↓readPut, List.length_append, length, List.length_cons, List.length_nil])
          ?_
        rw [two]
        refine Symbolic.Bytes.append (Symbolic.Bytes.append (Symbolic.Bytes.same front
          length (by front_same)) ?_) ?_
        all_goals simp only [length, BitVec.add_assoc, addLiterals, BitVec.add_zero,
          List.length_append, List.length_cons, List.length_nil]
        · exact Symbolic.Bytes.same (n := 1) (byte_loaded tail) rfl (by region)
        · exact byte_stored (by decide)

private theorem low_byte (x : Nat) :
    (BitVec.ofNat 64 x).setWidth 8 = (UInt8.ofNat (x % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  change _ = (UInt8.ofNat (x % 256)).toNat
  rw [UInt8.toNat_ofNat']
  omega

private theorem next_byte {x : Nat} (lt : x < 2 ^ 64) :
    BitVec.ofNat 64 x >>> 8 = BitVec.ofNat 64 (x / 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

set_option maxRecDepth 65536 in
/-- AddInt64 has written the bytes of the magnitude. -/
private theorem leads_numberEnd (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    {v : Int} (bound : -2 ^ 31 ≤ v) (bound' : v < 2 ^ 31)
    (small : ¬(v = -1 ∨ (1 ≤ v ∧ v ≤ 16))) (zero : v ≠ 0) {i : Nat} {done : List UInt8}
    (state : NumberState G S r m d heap q) (length : done.length = i) (most : i ≤ 4)
    (steps : ScriptNum.magnitudeBytes v.natAbs = done) (at5 : q 5 = 0#64)
    (at6 : q 6 = r 2 + 18446744073709551551#64) (at8 : q 8 = BitVec.ofNat 64 i)
    (at9 : q 9 = 9#64) (at11 : q 11 = BitVec.ofInt 64 v)
    (front : Symbolic.Bytes heap (r 2 + 18446744073709551551#64) done) :
    Leads G.p G.lib ⟨0x2d2476#64, q, heap⟩ (Returned G ⟨btcdRV64AddIntBase, r, m⟩
      [(r 2 + 8#64, 16), (r 10, 40), (d, 5)] (G.fee + 24) fun q heap => q 10 = r 10 ∧
        ∃ d', Built G m heap (r 10) (d, 5) d' (pushInt64 v).length (pushInt64 v)) := by
  obtain ⟨low, last, eq, -⟩ := ScriptNum.magnitudeBytes_eq_append (Int.natAbs_ne_zero.mpr zero)
  obtain rfl := steps.symm.trans eq
  rw [List.length_append, List.length_cons, List.length_nil] at length
  subst length
  have code := state.code
  go_run 578
  refine leads_numberSign rt msg types state rfl (by omega) bound bound' small zero
    (encode_steps eq) at6 at8 at9 at11 (fun i lt => ?_) ?_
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
    ∀ {i rest : Nat} {done : List UInt8} {heap : Memory} {q : Nat → Word}
      (_state : NumberState G S r m d heap q) (_length : done.length = i) (_left : i + k = 4)
      (_less : rest < 256 ^ k)
      (_steps : ScriptNum.magnitudeBytes v.natAbs = done ++ ScriptNum.magnitudeBytes rest)
      (_at5 : q 5 = BitVec.ofNat 64 rest)
      (_at6 : q 6 = r 2 + 18446744073709551551#64) (_at8 : q 8 = BitVec.ofNat 64 i)
      (_at9 : q 9 = 9#64) (_at11 : q 11 = BitVec.ofInt 64 v)
      (_front : Symbolic.Bytes heap (r 2 + 18446744073709551551#64) done),
    Leads G.p G.lib ⟨0x2d2476#64, q, heap⟩ (Returned G ⟨btcdRV64AddIntBase, r, m⟩
      [(r 2 + 8#64, 16), (r 10, 40), (d, 5)] (G.fee + 24) fun q heap => q 10 = r 10 ∧
        ∃ d', Built G m heap (r 10) (d, 5) d' (pushInt64 v).length (pushInt64 v)) := by
  induction k with
  | zero =>
    intro i rest done heap q state length left less steps at5 at6 at8 at9 at11 front
    obtain rfl := Nat.lt_one_iff.mp less
    exact leads_numberEnd rt msg types bound bound' small zero state length (by omega)
      (by simpa using steps) at5 at6 at8 at9 at11 front
  | succ k ih =>
    intro i rest done heap q state length left less steps at5 at6 at8 at9 at11 front
    obtain ⟨now, jumps, code, frame, away, separate0, separate1, link, thread', args, cells, array,
      ⟨data, len, cap, fine⟩, back, top, thread, at10⟩ := id state
    have still := now.world.still
    have skirts := now.skirts
    have big : rest < 2 ^ 32 := less.trans_le (by
      calc 256 ^ (k + 1) ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 ^ 32 := by decide)
    have value : (BitVec.ofNat 64 rest).toInt = rest := by
      rw [BitVec.toInt_eq_toNat_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
    rcases Nat.eq_zero_or_pos rest with rfl | more
    · exact leads_numberEnd rt msg types bound bound' small zero state length (by omega)
        (by simpa using steps) at5 at6 at8 at9 at11 front
    go_run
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
      go_run 460
      swap_literal
      go_run 470
      refine ih (by number_state) longer (by omega) quotient
        steps (by simp only [↓readPut, next_byte (big.trans (by decide))])
        (by simp only [↓readPut, at6]) (by simp only [↓readPut]) (by simp only [↓readPut, at9])
        (by simp only [↓readPut, at11])
        (Symbolic.Bytes.append (Symbolic.Bytes.same front length (by front_same)) ?_)
      simp only [length, BitVec.add_assoc, addLiterals, BitVec.add_zero]
      exact byte_stored (low_byte rest)

private theorem minus_one {v : Int} (bound : -2 ^ 31 ≤ v) (bound' : v < 2 ^ 31) :
    BitVec.ofInt 64 v + 1#64 = 0#64 ↔ v = -1 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofInt]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem has_opcode {v : Int} (bound : -2 ^ 31 ≤ v) (bound' : v < 2 ^ 31) :
    (BitVec.ofInt 64 v + 18446744073709551615#64).toNat ≤ 15 ↔ 1 ≤ v ∧ v ≤ 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem opcode_byte {v : Int} (small : v = -1 ∨ (1 ≤ v ∧ v ≤ 16)) :
    (BitVec.ofInt 64 v + 80#64).setWidth 8 = (UInt8.ofNat (v + 80).toNat).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt]
  change _ = (UInt8.ofNat _).toNat
  rw [UInt8.toNat_ofNat']
  simp only [BitVec.toNat_ofNat]
  omega

private theorem magnitude_word {v : Int} (bound : -2 ^ 31 ≤ v) (bound' : v < 2 ^ 31) :
    (if 0 ≤ v then BitVec.ofInt 64 v else 0#64 - BitVec.ofInt 64 v) =
      BitVec.ofNat 64 v.natAbs := by
  apply BitVec.eq_of_toNat_eq
  split
  · rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    simp only [BitVec.toNat_ofNat]
    omega

/-- The first byte of the array. -/
private theorem owned_first {read write : Word → Prop} {a : Word}
    (own : Owned read write 1 (a, 5)) : Owned read write 1 (a, 1) := by
  have near : ((0 : Word) - 0).toNat + 1 ≤ 5 := by decide
  exact ⟨⟨Nat.mod_one _, span_of .base .base near own.read⟩, span_of .base .base near own.write⟩

set_option maxRecDepth 65536 in
/-- AddInt64 gets the builder and a number of 32 bits. -/
theorem leads_addInt (rt : Runtime G) (msg : MessageLibrary G) (types : MerkleTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdBlockContextRV64.image m)
    {v : Int} (bound : -2 ^ 31 ≤ v) (bound' : v < 2 ^ 31)
    (ready : Ready G S r m [(r 2 + 8#64, 16), (r 10, 40), (d, 5)] [] (G.deep + 112 + 80 + 152)
      (G.fee + 24))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16))
    (cells : Owned G.p.readable G.p.writable 8 (r 10, 40))
    (array : Owned G.p.readable G.p.writable 1 (d, 5)) (at11 : r 11 = BitVec.ofInt 64 v)
    (at_ : BuilderAt m (r 10) d 0 5) :
    Leads G.p G.lib ⟨btcdRV64AddIntBase, r, m⟩ (Returned G ⟨btcdRV64AddIntBase, r, m⟩
      [(r 2 + 8#64, 16), (r 10, 40), (d, 5)] (G.fee + 24) fun q heap => q 10 = r 10 ∧
        ∃ d', Built G m heap (r 10) (d, 5) d' (pushInt64 v).length (pushInt64 v)) := by
  obtain ⟨data, len, cap, fine⟩ := at_
  have sign : (BitVec.ofInt 64 v).toInt = v := by
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
  have none : BitVec.ofInt 64 v = 0#64 ↔ v = 0 := by
    rw [← BitVec.toInt_inj, sign]
    exact .rfl
  go_start 152
  have old : Fresh G m m [(d, 5)] (d, 1) := fun x hit => by
    have hit' : Hits (d, 5) x := lt_of_lt_of_le (b := 1) hit (Nat.le_add_left 1 4)
    have able := now.able (d, 5) (by simp) x hit'
    exact ⟨able.1, able.2.1, (now.held (d, 5) (by simp) x hit').live, fun _ => ⟨_, .head _, hit'⟩⟩
  go_run
  refine leads_branch (fun zero => ?_) fun some => ?_
  · obtain rfl := none.mp zero
    go_run
    go_return
    refine ⟨trivial, d, old.later ((now.stores (by region)).held (d, 5) (by simp)) fun x hit =>
      lt_of_lt_of_le (b := 1) hit (Nat.le_add_left 1 4), owned_first array, ?_, ?_, ?_, ?_⟩
    · simp only [readMemory]
    · simp only [readMemory]
      rfl
    · simp only [readMemory]
    · exact byte_stored (x := 0) rfl
  have some' := none.not.mp some
  go_run
  refine leads_shared 0x2d233e#64 (fun u => u 2 = r 2 + 18446744073709551464#64 ∧
    u 27 = G.thread ∧ u 5 = 1#64 ∧ u 6 = d ∧ u 10 = r 10 ∧ u 11 = BitVec.ofInt 64 v ∧
    u 12 = 5#64 ∧ (v = -1 ∨ (1 ≤ v ∧ v ≤ 16))) ?_ fun few => ?_
  · intro u ⟨top, thread', at5, at6, at10, at11, at12, small⟩
    go_run
    go_return
    have eq : pushInt64 v = [UInt8.ofNat (v + 0x50).toNat] := ite_eq_left small
    rw [eq]
    refine ⟨trivial, d, old.later ((now.stores (by region)).held (d, 5) (by simp)) fun x hit =>
      lt_of_lt_of_le (b := 1) hit (Nat.le_add_left 1 4), owned_first array, ?_, ?_, ?_, ?_⟩
    · simp only [readMemory]
    · simp only [readMemory]
      rfl
    · simp only [readMemory]
    · exact byte_stored (opcode_byte small)
  refine leads_branch (fun minus => ?_) fun other => ?_
  · refine few _ ⟨by simp only [↓readPut], by simp only [↓readPut], by simp only [↓readPut],
      by simp only [↓readPut], by simp only [↓readPut], by simp only [↓readPut],
      by simp only [↓readPut], .inl ((minus_one bound bound').mp minus)⟩
  go_run
  refine leads_branch (fun small => ?_) fun large => ?_
  · refine few _ ⟨by simp only [↓readPut], by simp only [↓readPut], by simp only [↓readPut],
      by simp only [↓readPut], by simp only [↓readPut], by simp only [↓readPut],
      by simp only [↓readPut], .inr ((has_opcode bound bound').mp small)⟩
  have plain : ¬(v = -1 ∨ (1 ≤ v ∧ v ≤ 16)) := fun h =>
    h.elim ((minus_one bound bound').not.mp other) ((has_opcode bound bound').not.mp large)
  have word := magnitude_word bound bound'
  have less : v.natAbs < 256 ^ 4 := by omega
  go_run
  rw [sign]
  refine leads_branch (fun up => ?_) fun down => ?_
  · rw [ite_eq_left up] at word
    go_run 470
    exact leads_numberLoop rt msg types bound bound' plain some' (i := 0) (done := [])
      (by number_state) rfl rfl less rfl (by simp only [↓readPut, word])
      (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
      (by simp only [↓readPut]) fun _ lt => absurd lt (Nat.not_lt_zero _)
  · rw [ite_eq_right down] at word
    go_run 470
    exact leads_numberLoop rt msg types bound bound' plain some' (i := 0) (done := [])
      (by number_state) rfl rfl less rfl (by simp only [↓readPut, word])
      (by simp only [↓readPut]) (by simp only [↓readPut]) (by simp only [↓readPut])
      (by simp only [↓readPut]) fun _ lt => absurd lt (Nat.not_lt_zero _)

end BtcLean.Impl.ISA.RV64.Chain
