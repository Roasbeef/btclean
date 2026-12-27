import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Outputs
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Frame
import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
  # The search for the commitment in CheckWitnessMalleation of Core on x86-64

  The last output of the first transaction whose script starts with six fixed bytes and has at
  least 38 bytes holds the commitment. A loop looks at all outputs.

  Checked claims:
  * `located`: the loop finds the index that `witnessCommitmentScan` defines.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (OutputAt Rows keeps_after)
open BtcLean.Impl.ISA.RV64.Chain.CheckWitness (commitment_iff first_bytes)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {heap : Memory} {u : Nat → Word} {a fs : Word}
  {x : TxOut} {xs : List TxOut} {n i : Nat} {g : Flags}

/-- The registers that the loop leaves alone. -/
abbrev scanKept : List Nat := [0, 3, 4, 5, 6, 7, 9, 48]

/-- The register R12 with the index `c`. -/
abbrev indexWord (c : Int) : Word := (BitVec.ofInt 32 c).setWidth 64

/-- The test of an output is over. R12 is `c`. -/
def Looked (c fs : Word) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.pc = coreAMD64CheckWitnessMalleationBase + 144#64 ∧ t.mem = heap ∧ t.fsBase = fs ∧
    Keeps (1 :: 2 :: scanKept) t.regs u ∧ t.regs 12 = c

/-- A byte is a number. -/
theorem eight_is {b : UInt8} {k : Nat} : b.toBitVec = BitVec.ofNat 8 k ↔ b = UInt8.ofNat k := by
  rw [← UInt8.toBitVec_inj]
  rfl

set_option hygiene false in
/-- The comparison of one byte. The arguments are a name for the equation and the value. -/
local macro "byte_test " e:ident k:num : tactic => `(tactic|
  (x_run code' 144
   refine leads_branch (fun $e => ?_) fun no => ?_
   swap
   · rw [ite_eq_right fun all => no (eight_is.mpr (by simp [test.mp all]))]
     refine .done ⟨rfl, rfl, rfl, ?_, by x_fact⟩
     clear * -
     x_keeps
   have $e := (eight_is (k := $k)).mp $e))

set_option maxRecDepth 65536 in
/-- The test of one output. -/
theorem looked (code : Linked p CoreBlockAMD64.image heap) (row : OutputAt (user p) a x heap)
    (u2 : u 2 = a + 8#64) (u1 : u 1 = BitVec.ofNat 64 i) {c : Int} (u12 : u 12 = indexWord c) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 161#64, u, g, heap, fs⟩
      (Looked (indexWord (if x.isCoreWitnessCommitment then (i : Int) else c)) fs u heap) := by
  obtain ⟨⟨shown, fixed⟩, _, script⟩ := row
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  have fits := script.small
  obtain ⟨d, text, place⟩ := script.place
  have room := text.room
  have source := text.given.shown
  change Shown (reads p) 1 _ at source
  have code' := code .checkWitnessMalleation
  have skip (short : x.scriptPubKey.code.val.length ≤ 37) : x.isCoreWitnessCommitment = false := by
    unfold TxOut.isCoreWitnessCommitment
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inl (.inl (.inl (.inl (.inl (.inl (by omega))))))
  rcases place with ⟨size, short, _⟩ | ⟨size, ptr⟩
  · simp only [BitVec.add_assoc, addLiterals] at size
    x_run code' 144
    rw [BitVec.toNat_setWidth, toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    rw [skip (by omega)]
    exact .done ⟨rfl, rfl, rfl, fun _ _ => rfl, u12⟩
  · simp only [BitVec.add_assoc, addLiterals] at size
    x_run code' 144
    rw [BitVec.toNat_setWidth, toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
    refine leads_branch (fun short => ?_) fun long => ?_
    · rw [skip (by omega)]
      exact .done ⟨rfl, rfl, rfl, fun _ _ => rfl, u12⟩
    · replace long : 38 ≤ x.scriptPubKey.code.val.length := by omega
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
      x_run code' 144
      refine .done ⟨rfl, rfl, rfl, ?_, ?_⟩
      · clear * -
        x_keeps
      · have same : x.isCoreWitnessCommitment = true ↔ c5.toBitVec = 237#8 :=
          test.trans ⟨fun all => eight_is.mpr all.2.2.2.2.2,
            fun e5 => ⟨e0, e1, e2, e3, e4, eight_is.mp e5⟩⟩
        x_fact
        simp only [same, indexWord]
        split
        · rw [BitVec.ofInt_natCast, BitVec.setWidth_ofNat_of_le (by decide)]
        · rfl

/-- The loop over the outputs is over. R12 has the index. -/
def Located (c : Int) (fs : Word) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.pc = coreAMD64CheckWitnessMalleationBase + 448#64 ∧ t.mem = heap ∧ t.fsBase = fs ∧
    Keeps scanKept t.regs u ∧ t.regs 12 = indexWord c

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem scanned (code : Linked p CoreBlockAMD64.image heap) (row : OutputAt (user p) a x heap)
    {c : Int} (small : n < 2 ^ 31) (lt : i < n) (u2 : u 2 = a + 8#64)
    (u1 : u 1 = BitVec.ofNat 64 i) (u7 : u 7 = BitVec.ofNat 64 n) (u12 : u 12 = indexWord c) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 161#64, u, g, heap, fs⟩ fun t =>
      t.pc = (if n = i + 1 then coreAMD64CheckWitnessMalleationBase + 448#64
        else coreAMD64CheckWitnessMalleationBase + 161#64) ∧ t.mem = heap ∧ t.fsBase = fs ∧
      Keeps scanKept t.regs u ∧ t.regs 2 = a + 40#64 + 8#64 ∧
      t.regs 1 = BitVec.ofNat 64 (i + 1) ∧
      t.regs 12 = indexWord (if x.isCoreWitnessCommitment then (i : Int) else c) := by
  refine (looked code row u2 u1 u12).bind ?_
  rintro ⟨_, q, g, _, _⟩ ⟨pc, same, tls, keeps, q12⟩
  dsimp only at pc same tls keeps q12
  subst pc same tls
  have q2 := keeps 2 (by simp)
  have q1 := keeps 1 (by simp)
  have q7 := keeps 7 (by simp)
  have kept : Keeps scanKept q u := fun j mem => keeps j (.tail _ (.tail _ mem))
  have code' := code .checkWitnessMalleation
  x_run code' 161 448
  rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add ..).symm,
    toNat_small (by omega), toNat_small (by omega)]
  have still (v w : Word) : Keeps scanKept (put (put q 2 v) 1 w) u := by
    clear * - kept
    x_keeps
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rw [ite_eq_left (by omega)]
    refine .done ⟨rfl, rfl, rfl, still _ _, ?_, rfl, q12⟩
    x_fact
  · rw [ite_eq_right (by omega)]
    refine .done ⟨rfl, rfl, rfl, still _ _, ?_, rfl, q12⟩
    x_fact

/-- The loop. -/
theorem located (code : Linked p CoreBlockAMD64.image heap) {c : Int}
    (rows : Rows (user p) (OutputAt (user p)) 40 a (x :: xs) heap)
    (count : n = i + (xs.length + 1)) (small : n < 2 ^ 31) (u2 : u 2 = a + 8#64)
    (u1 : u 1 = BitVec.ofNat 64 i) (u7 : u 7 = BitVec.ofNat 64 n) (u12 : u 12 = indexWord c) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 161#64, u, g, heap, fs⟩
      (Located (witnessCommitmentScan c i (x :: xs)) fs u heap) := by
  induction xs generalizing x a i u c g with
  | nil =>
    refine (scanned code rows.1 small (by omega) u2 u1 u7 u12).mono ?_
    rintro t ⟨pc, same, tls, keeps, _, _, t12⟩
    rw [ite_eq_left (by simpa using count)] at pc
    exact ⟨pc, same, tls, keeps, t12⟩
  | cons y ys ih =>
    refine (scanned code rows.1 small (by omega) u2 u1 u7 u12).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨pc, same, tls, keeps, q2, q1, q12⟩
    dsimp only at pc same tls keeps q2 q1 q12
    subst same tls
    rw [ite_eq_right (by rw [count, List.length_cons]; omega)] at pc
    subst pc
    refine (ih rows.2 (by rw [count, List.length_cons]; omega) q2 q1
      ((keeps 7 (by simp)).trans u7) q12).mono ?_
    rintro t ⟨pc, same, tls, last, t12⟩
    exact ⟨pc, same, tls, keeps_after last keeps, t12⟩

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
