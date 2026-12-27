import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Flags
import BtcLean.Impl.ISA.RV64.Chain.ScriptPlace
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes

/-!
  # The search for the commitment in CheckWitnessMalleation of Core on RV64

  The last output of the first transaction whose script starts with six fixed bytes and has at
  least 38 bytes holds the commitment. A loop looks at all outputs.

  Checked claims:
  * `located`: the loop finds the index that `witnessCommitmentScan` defines.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE readByte)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {heap : Memory} {u : Nat → Word} {a : Word}
  {x : TxOut} {xs : List TxOut} {n i : Nat}

/-- The registers that the loop leaves alone. -/
abbrev scanKept : List Nat := [2, 3, 4, 6, 8, 9, 11, 12, 15, 17, 18, 23, 24, 25, 26, 27, 28]

/-- A byte in a register. -/
theorem byte_is {b : UInt8} {k : Nat} (small : k < 256) :
    b.toBitVec.setWidth 64 = BitVec.ofNat 64 k ↔ b = UInt8.ofNat k := by
  rw [← UInt8.toNat_inj, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    UInt8.toNat_ofNat', UInt8.toNat_toBitVec]
  have := b.toNat_lt
  omega

/-- The bytes that the test reads. -/
theorem first_bytes {s : List UInt8} {d : Word} (text : BytesAt p d s heap) (long : 38 ≤ s.length)
    (k : Nat) (lt : k < 6) :
    readLE heap (d + BitVec.ofNat 64 k) 1 = (s[k]'(by omega)).toBitVec.setWidth 64 := by
  rw [readByte]
  exact congrArg (BitVec.setWidth 64) (text.same k (by omega))

/-- The first six bytes of a list. -/
theorem six_bytes {s : List UInt8} (long : 38 ≤ s.length) {c0 c1 c2 c3 c4 c5 : UInt8} :
    (decide (38 ≤ s.length) && s[0]? == some c0 && s[1]? == some c1 && s[2]? == some c2 &&
      s[3]? == some c3 && s[4]? == some c4 && s[5]? == some c5) = true ↔
      s[0] = c0 ∧ s[1] = c1 ∧ s[2] = c2 ∧ s[3] = c3 ∧ s[4] = c4 ∧ s[5] = c5 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.getElem?_eq_getElem (show 0 < s.length by omega),
    List.getElem?_eq_getElem (show 1 < s.length by omega),
    List.getElem?_eq_getElem (show 2 < s.length by omega),
    List.getElem?_eq_getElem (show 3 < s.length by omega),
    List.getElem?_eq_getElem (show 4 < s.length by omega),
    List.getElem?_eq_getElem (show 5 < s.length by omega), Option.some.injEq]
  tauto

/-- The test for one script. -/
theorem commitment_iff (long : 38 ≤ x.scriptPubKey.code.val.length) :
    x.isCoreWitnessCommitment = true ↔
      x.scriptPubKey.code.val[0] = 0x6a ∧ x.scriptPubKey.code.val[1] = 0x24 ∧
      x.scriptPubKey.code.val[2] = 0xaa ∧ x.scriptPubKey.code.val[3] = 0x21 ∧
      x.scriptPubKey.code.val[4] = 0xa9 ∧ x.scriptPubKey.code.val[5] = 0xed :=
  six_bytes long

/-- The size field of a script tells whether there are at least 38 bytes. -/
theorem size_long {k : Nat} (small : k < 2 ^ 31) :
    ((BitVec.setWidth 32 (BitVec.ofNat 64 (k + 29))).signExtend 64).toNat ≤ 66 ↔ k ≤ 37 := by
  rcases Nat.lt_or_ge (k + 29) (2 ^ 31) with low | high
  · rw [sext_word low, toNat_small (by omega)]
    omega
  · have : 2 ^ 63 ≤ ((BitVec.setWidth 32 (BitVec.ofNat 64 (k + 29))).signExtend 64).toNat := by
      have low : (BitVec.setWidth 32 (BitVec.ofNat 64 (k + 29))).toNat = k + 29 := by
        rw [BitVec.toNat_setWidth, toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
      have sign : (BitVec.setWidth 32 (BitVec.ofNat 64 (k + 29))).msb = true := by
        rw [BitVec.msb_eq_decide, low]
        exact decide_eq_true high
      rw [BitVec.toNat_signExtend, sign, ite_eq_left rfl]
      omega
    omega

/-- The test of an output is over. Register 20 is `c`. -/
def Looked (c : Word) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.pc = coreRV64CheckWitnessMalleationBase + 104#64 ∧ t.mem = heap ∧
    Keeps (13 :: 14 :: scanKept) t.regs u ∧ t.regs 20 = c

set_option hygiene false in
/-- The comparison of one byte. The arguments are a name for the equation and the value. -/
local macro "byte_test " e:ident k:num : tactic => `(tactic|
  (rv_run code' 104
   refine leads_branch (fun $e => ?_) fun no => ?_
   swap
   · rw [ite_eq_right fun all => no ((byte_is (k := $k) (by decide)).mpr (by simp [test.mp all]))]
     refine .done ⟨rfl, rfl, ?_, rfl⟩
     clear * -
     rv_keeps))

set_option maxRecDepth 65536 in
/-- The test of one output. -/
theorem looked (code : Linked p CoreBlockRV64.image heap) (row : OutputAt p a x heap)
    (small : i < 2 ^ 31) (u14 : u 14 = a + 8#64) (u13 : u 13 = BitVec.ofNat 64 i)
    (u6 : u 6 = 0x6a#64) (u17 : u 17 = 66#64) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 114#64, u, heap⟩
      (Looked (if x.isCoreWitnessCommitment then BitVec.ofNat 64 i else u 20) u heap) := by
  obtain ⟨⟨shown, fixed⟩, _, script⟩ := row
  have fits := script.small
  obtain ⟨d, text, place⟩ := script.place
  have room := text.room
  have source := text.given.shown
  have code' := code .checkWitnessMalleation
  have skip (short : x.scriptPubKey.code.val.length ≤ 37) : x.isCoreWitnessCommitment = false := by
    unfold TxOut.isCoreWitnessCommitment
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inl (.inl (.inl (.inl (.inl (.inl (by omega))))))
  have first (v : Word) : Keeps (13 :: 14 :: scanKept) (Btcd.RiscV.put u 16 v) u := by
    clear * -
    rv_keeps
  rcases place with ⟨size, short, _⟩ | ⟨size, ptr⟩
  · simp only [BitVec.add_assoc, addLiterals] at size
    rv_run code' 104
    rw [sext_word (by omega), toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    rw [skip (by omega)]
    exact .done ⟨rfl, rfl, first _, rfl⟩
  · simp only [BitVec.add_assoc, addLiterals] at size
    rv_run code' 104
    refine leads_branch (fun short => ?_) fun long => ?_
    · rw [skip ((size_long fits).mp short)]
      exact .done ⟨rfl, rfl, first _, rfl⟩
    · replace long : 38 ≤ x.scriptPubKey.code.val.length := by
        have := mt (size_long fits).mpr long
        omega
      have test := commitment_iff long
      have b0 := first_bytes text long 0 (by decide)
      have b1 := first_bytes text long 1 (by decide)
      have b2 := first_bytes text long 2 (by decide)
      have b3 := first_bytes text long 3 (by decide)
      have b4 := first_bytes text long 4 (by decide)
      have b5 := first_bytes text long 5 (by decide)
      rw [BitVec.add_zero] at b0
      generalize x.scriptPubKey.code.val[0] = c0 at test b0
      generalize x.scriptPubKey.code.val[1] = c1 at test b1
      generalize x.scriptPubKey.code.val[2] = c2 at test b2
      generalize x.scriptPubKey.code.val[3] = c3 at test b3
      generalize x.scriptPubKey.code.val[4] = c4 at test b4
      generalize x.scriptPubKey.code.val[5] = c5 at test b5
      byte_test e0 0x6a
      byte_test e1 0x24
      byte_test e2 0xaa
      byte_test e3 0x21
      byte_test e4 0xa9
      byte_test e5 0xed
      rv_run code' 104
      rw [ite_eq_left (test.mpr ⟨(byte_is (by decide)).mp e0, (byte_is (by decide)).mp e1,
        (byte_is (by decide)).mp e2, (byte_is (by decide)).mp e3, (byte_is (by decide)).mp e4,
        (byte_is (by decide)).mp e5⟩)]
      refine .done ⟨rfl, rfl, ?_, ?_⟩
      · clear * -
        rv_keeps
      · exact sext_word small

/-- The loop over the outputs is over. Register 20 has the index. -/
def Located (c : Int) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.pc = coreRV64CheckWitnessMalleationBase + 368#64 ∧ t.mem = heap ∧
    Keeps scanKept t.regs u ∧ t.regs 20 = BitVec.ofInt 64 c

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem scanned (code : Linked p CoreBlockRV64.image heap) (row : OutputAt p a x heap) {c : Int}
    (small : n < 2 ^ 31) (lt : i < n) (u14 : u 14 = a + 8#64) (u13 : u 13 = BitVec.ofNat 64 i)
    (u12 : u 12 = BitVec.ofNat 64 n) (u6 : u 6 = 0x6a#64) (u17 : u 17 = 66#64)
    (u20 : u 20 = BitVec.ofInt 64 c) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 114#64, u, heap⟩ fun t =>
      t.pc = (if n = i + 1 then coreRV64CheckWitnessMalleationBase + 368#64
        else coreRV64CheckWitnessMalleationBase + 114#64) ∧ t.mem = heap ∧
      Keeps scanKept t.regs u ∧ t.regs 14 = a + 40#64 + 8#64 ∧
      t.regs 13 = BitVec.ofNat 64 (i + 1) ∧
      t.regs 20 = BitVec.ofInt 64 (if x.isCoreWitnessCommitment then (i : Int) else c) := by
  refine (looked code row (by omega) u14 u13 u6 u17).bind ?_
  rintro ⟨_, q, _⟩ ⟨pc, same, keeps, q20⟩
  dsimp only at pc same keeps q20
  subst pc same
  have q14 := keeps 14 (by simp)
  have q13 := keeps 13 (by simp)
  have q12 := keeps 12 (by simp)
  have kept : Keeps scanKept q u := fun j mem => keeps j (.tail _ (.tail _ mem))
  have code' := code .checkWitnessMalleation
  rv_run code' 114 368
  rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add ..).symm,
    toNat_small (by omega), toNat_small (by omega)]
  have value : q 20 = BitVec.ofInt 64 (if x.isCoreWitnessCommitment then (i : Int) else c) := by
    rw [q20]
    split
    · exact (BitVec.ofInt_natCast ..).symm
    · exact u20
  clear q20
  have still (v w : Word) :
      Keeps scanKept (Btcd.RiscV.put (Btcd.RiscV.put q 14 v) 13 w) u := by
    clear * - kept
    rv_keeps
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rw [ite_eq_left (by omega)]
    refine .done ⟨rfl, rfl, still _ _, ?_, rfl, value⟩
    rv_fact
  · rw [ite_eq_right (by omega)]
    refine .done ⟨rfl, rfl, still _ _, ?_, rfl, value⟩
    rv_fact

/-- The loop. -/
theorem located (code : Linked p CoreBlockRV64.image heap) {c : Int}
    (rows : Rows p (OutputAt p) 40 a (x :: xs) heap) (count : n = i + (xs.length + 1))
    (small : n < 2 ^ 31) (u14 : u 14 = a + 8#64) (u13 : u 13 = BitVec.ofNat 64 i)
    (u12 : u 12 = BitVec.ofNat 64 n) (u6 : u 6 = 0x6a#64) (u17 : u 17 = 66#64)
    (u20 : u 20 = BitVec.ofInt 64 c) :
    Leads p lib ⟨coreRV64CheckWitnessMalleationBase + 114#64, u, heap⟩
      (Located (witnessCommitmentScan c i (x :: xs)) u heap) := by
  induction xs generalizing x a i u c with
  | nil =>
    refine (scanned code rows.1 small (by omega) u14 u13 u12 u6 u17 u20).mono ?_
    rintro t ⟨pc, same, keeps, _, _, t20⟩
    rw [ite_eq_left (by simpa using count)] at pc
    exact ⟨pc, same, keeps, t20⟩
  | cons y ys ih =>
    refine (scanned code rows.1 small (by omega) u14 u13 u12 u6 u17 u20).bind ?_
    rintro ⟨_, q, _⟩ ⟨pc, same, keeps, q14, q13, q20⟩
    dsimp only at pc same keeps q14 q13 q20
    subst same
    rw [ite_eq_right (by rw [count, List.length_cons]; omega)] at pc
    subst pc
    refine (ih rows.2 (by rw [count, List.length_cons]; omega) q14 q13
      ((keeps 12 (by simp)).trans u12) ((keeps 6 (by simp)).trans u6)
      ((keeps 17 (by simp)).trans u17) q20).mono ?_
    rintro t ⟨pc, same, last, t20⟩
    exact ⟨pc, same, keeps_after last keeps, t20⟩

/-- The search gives the start value or the index of an output that passes the test. -/
theorem scan_place (c : Int) (i : Nat) (xs : List TxOut) :
    witnessCommitmentScan c i xs = c ∨ ∃ k, ∃ lt : k < xs.length,
      witnessCommitmentScan c i xs = (i + k : Nat) ∧ xs[k].isCoreWitnessCommitment = true := by
  induction xs generalizing c i with
  | nil => exact .inl rfl
  | cons x xs ih =>
    rw [witnessCommitmentScan]
    rcases ih (if x.isCoreWitnessCommitment then (i : Int) else c) (i + 1) with h | ⟨k, lt, h, good⟩
    · rw [h]
      split
      · rename_i good
        exact .inr ⟨0, by simp, rfl, good⟩
      · exact .inl rfl
    · exact .inr ⟨k + 1, by simpa using lt, h.trans (by congr 1; omega), good⟩

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
