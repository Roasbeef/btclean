import BtcLean.Impl.ISA.RV64.Chain.TransactionSize
import BtcLean.Impl.ISA.RV64.Chain.TxFrame

/-!
  # The size of a transaction in CheckTransaction of Core on RV64

  The compiler has placed the serialization with a counting stream into
  `CheckTransaction`. Two loops add up the sizes of the inputs and of the outputs in
  registers.

  Checked claims:
  * `txInputs`, `txOutputs`: the loops add the sizes of all records.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {b w : Word} {heap : Memory} {u : Nat → Word}

/-- The registers that both loops leave alone. -/
abbrev txLoopKept : List Nat := [2, 3, 4, 6, 8, 9, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- One round of the loop over the inputs. -/
def TxInputDone (b w last : Word) (x : TxIn) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.pc = (if last = b + 104#64 then coreRV64CheckTransactionBase + 192#64
    else coreRV64CheckTransactionBase + 146#64) ∧ t.mem = heap ∧ Keeps txLoopKept t.regs u ∧
  t.regs 14 = b + 104#64 ∧ t.regs 12 = w + BitVec.ofNat 64 (inputSize x)

set_option hygiene false in
/-- Read the result of a round off the registers. -/
local macro "input_done" : tactic => `(tactic|
  (refine .done ?_
   refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> dsimp only
   · rv_keeps
   · rv_fact
   · rv_fact
     try simp only [up_down (show x.scriptSig.code.val.length < 2 ^ 32 by omega),
       ← BitVec.ofNat_add]
     exact congrArg (fun n => w + BitVec.ofNat 64 n)
       (by unfold inputSize packedSize prefixSize; split_ifs <;> omega)))

set_option maxRecDepth 65536 in
/-- One input. -/
theorem txInput {x : TxIn} {last : Word}
    (code : Linked p CoreBlockRV64.image heap) (row : InputAt p b x heap)
    (u14 : u 14 = b) (u12 : u 12 = w) (u16 : u 16 = 28#64) (u6 : u 6 = 252#64)
    (u17 : u 17 = 65536#64) (u8 : u 8 = last) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 146#64, u, heap⟩
      (TxInputDone b w last x u heap) := by
  obtain ⟨⟨shown, fixed⟩, _, _, script, _⟩ := row
  obtain ⟨v, size, form⟩ := script.size
  have small := script.small
  have code' := code .checkTransaction
  rv_run code' 134 180
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have value : (v.setWidth 32).signExtend 64 = BitVec.ofNat 64 x.scriptSig.code.val.length := by
      rcases form with ⟨eq, _⟩ | ⟨lt, _⟩
      · exact eq
      · exact absurd yes (Nat.not_le.mpr lt)
    rw [value]
    rv_run code' 134 180
    refine leads_branch (fun zero => ?_) fun more => ?_
    · have none : x.scriptSig.code.val.length = 0 := ofNat_zero (by omega) zero
      rv_run code' 146 192
      input_done
    · rv_run code' 180
      rv_run code' 146 192
      input_done
  · rcases form with ⟨eq, short⟩ | ⟨_, value⟩
    · rw [eq, toNat_small (by omega)] at no
      exact absurd short no
    rv_run code' 134 180
    rw [value, toNat_small (by omega)]
    refine leads_branch (fun short => ?_) fun long => ?_
    · rv_run code' 134 180
      refine leads_branch (fun zero => ?_) fun more => ?_
      · have none : x.scriptSig.code.val.length = 0 := ofNat_zero (by omega) zero
        rv_run code' 146 192
        input_done
      · rv_run code' 180
        rv_run code' 146 192
        input_done
    · rv_run code' 178
      rw [toNat_small (by omega)]
      refine leads_branch (fun wide => ?_) fun narrow => ?_
      · rv_run code' 146 192
        input_done
      · rv_run code' 178
        rv_run code' 146 192
        input_done

/-- One round of the loop over the outputs. -/
def TxOutputDone (b w last : Word) (x : TxOut) (u : Nat → Word) (heap : Memory) (t : State) :
    Prop :=
  t.pc = (if last = b + 40#64 then coreRV64CheckTransactionBase + 270#64
    else coreRV64CheckTransactionBase + 236#64) ∧ t.mem = heap ∧
  Keeps (10 :: 12 :: txLoopKept) t.regs u ∧
  t.regs 14 = b + 40#64 ∧ t.regs 13 = w + BitVec.ofNat 64 (outputSize x)

set_option hygiene false in
/-- Read the result of a round off the registers. -/
local macro "output_done" : tactic => `(tactic|
  (refine .done ?_
   refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> dsimp only
   · rv_keeps
   · rv_fact
   · rv_fact
     try simp only [up_down (show x.scriptPubKey.code.val.length < 2 ^ 32 by omega),
       ← BitVec.ofNat_add]
     exact congrArg (fun n => w + BitVec.ofNat 64 n)
       (by unfold outputSize packedSize prefixSize; split_ifs <;> omega)))

set_option maxRecDepth 65536 in
/-- One output. -/
theorem txOutput {x : TxOut} {last : Word}
    (code : Linked p CoreBlockRV64.image heap) (row : OutputAt p b x heap)
    (u14 : u 14 = b) (u13 : u 13 = w) (u10 : u 10 = 28#64) (u17 : u 17 = 252#64)
    (u16 : u 16 = 65536#64) (u21 : u 21 = last) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 236#64, u, heap⟩
      (TxOutputDone b w last x u heap) := by
  obtain ⟨⟨shown, fixed⟩, _, script⟩ := row
  obtain ⟨v, size, form⟩ := script.size
  simp only [BitVec.add_assoc, addLiterals] at size
  have small := script.small
  clear script
  have code' := code .checkTransaction
  rv_run code' 262
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have value : (v.setWidth 32).signExtend 64 =
        BitVec.ofNat 64 x.scriptPubKey.code.val.length := by
      rcases form with ⟨eq, _⟩ | ⟨lt, _⟩
      · exact eq
      · exact absurd yes (Nat.not_le.mpr lt)
    rw [value]
    rv_run code' 262
    refine leads_branch (fun zero => ?_) fun more => ?_
    · have none : x.scriptPubKey.code.val.length = 0 := ofNat_zero (by omega) zero
      rv_run code' 236 270
      output_done
    · rv_run code' 262
      rv_run code' 236 270
      output_done
  · rcases form with ⟨eq, short⟩ | ⟨_, value⟩
    · rw [eq, toNat_small (by omega)] at no
      exact absurd short no
    rv_run code' 262
    rw [value, toNat_small (by omega)]
    refine leads_branch (fun long => ?_) fun short => ?_
    · rv_run code' 262
      rw [toNat_small (by omega)]
      refine leads_branch (fun wide => ?_) fun narrow => ?_
      · rv_run code' 262
        rv_run code' 236 270
        output_done
      · rv_run code' 262
        rv_run code' 236 270
        output_done
    · rv_run code' 262
      refine leads_branch (fun zero => ?_) fun more => ?_
      · have none : x.scriptPubKey.code.val.length = 0 := ofNat_zero (by omega) zero
        rv_run code' 236 270
        output_done
      · rv_run code' 262
        rv_run code' 236 270
        output_done

/-- The loop over the inputs. -/
theorem txInputs {x : TxIn} {xs : List TxIn} {last : Word}
    (code : Linked p CoreBlockRV64.image heap) (rows : Rows p (InputAt p) 104 b (x :: xs) heap)
    (room : b.toNat + 104 * (x :: xs).length < 2 ^ 63)
    (u14 : u 14 = b) (u12 : u 12 = w) (u16 : u 16 = 28#64) (u6 : u 6 = 252#64)
    (u17 : u 17 = 65536#64) (u8 : u 8 = last)
    (end_ : last = b + BitVec.ofNat 64 (104 * (x :: xs).length)) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 146#64, u, heap⟩ fun t =>
      t.pc = coreRV64CheckTransactionBase + 192#64 ∧ t.mem = heap ∧ Keeps txLoopKept t.regs u ∧
        t.regs 12 = w + BitVec.ofNat 64 (inputsSize (x :: xs)) := by
  induction xs generalizing x b w u with
  | nil =>
    refine (txInput code rows.1 u14 u12 u16 u6 u17 u8).mono ?_
    rintro t ⟨pc, same, keeps, _, q12⟩
    rw [ite_eq_left (show last = b + 104#64 from end_)] at pc
    exact ⟨pc, same, keeps, q12⟩
  | cons y xs ih =>
    refine (txInput code rows.1 u14 u12 u16 u6 u17 u8).bind ?_
    rintro ⟨_, q, _⟩ ⟨pc, same, keeps, q14, q12⟩
    dsimp only at pc same keeps q14 q12
    subst same
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at pc
    subst pc
    have total : w + BitVec.ofNat 64 (inputsSize (x :: y :: xs)) =
        w + BitVec.ofNat 64 (inputSize x) + BitVec.ofNat 64 (inputsSize (y :: xs)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [total]
    refine (ih rows.2 (next_room room) q14 q12 (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
      (end_.trans ?_)).mono ?_
    · rw [BitVec.add_assoc]
      exact next_rows
    · rintro t ⟨pc, same, kept, t12⟩
      exact ⟨pc, same, keeps_after kept keeps, t12⟩

/-- The loop over the outputs. -/
theorem txOutputs {x : TxOut} {xs : List TxOut} {last : Word}
    (code : Linked p CoreBlockRV64.image heap) (rows : Rows p (OutputAt p) 40 b (x :: xs) heap)
    (room : b.toNat + 40 * (x :: xs).length < 2 ^ 63)
    (u14 : u 14 = b) (u13 : u 13 = w) (u10 : u 10 = 28#64) (u17 : u 17 = 252#64)
    (u16 : u 16 = 65536#64) (u21 : u 21 = last)
    (end_ : last = b + BitVec.ofNat 64 (40 * (x :: xs).length)) :
    Leads p lib ⟨coreRV64CheckTransactionBase + 236#64, u, heap⟩ fun t =>
      t.pc = coreRV64CheckTransactionBase + 270#64 ∧ t.mem = heap ∧
        Keeps (10 :: 12 :: txLoopKept) t.regs u ∧
        t.regs 13 = w + BitVec.ofNat 64 (outputsSize (x :: xs)) := by
  induction xs generalizing x b w u with
  | nil =>
    refine (txOutput code rows.1 u14 u13 u10 u17 u16 u21).mono ?_
    rintro t ⟨pc, same, keeps, _, q13⟩
    rw [ite_eq_left (show last = b + 40#64 from end_)] at pc
    exact ⟨pc, same, keeps, q13⟩
  | cons y xs ih =>
    refine (txOutput code rows.1 u14 u13 u10 u17 u16 u21).bind ?_
    rintro ⟨_, q, _⟩ ⟨pc, same, keeps, q14, q13⟩
    dsimp only at pc same keeps q14 q13
    subst same
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at pc
    subst pc
    have total : w + BitVec.ofNat 64 (outputsSize (x :: y :: xs)) =
        w + BitVec.ofNat 64 (outputSize x) + BitVec.ofNat 64 (outputsSize (y :: xs)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [total]
    refine (ih rows.2 (next_room room) q14 q13 (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
      (end_.trans ?_)).mono ?_
    · rw [BitVec.add_assoc]
      exact next_rows
    · rintro t ⟨pc, same, kept, t13⟩
      exact ⟨pc, same, keeps_after kept keeps, t13⟩

end BtcLean.Impl.ISA.RV64.Chain
