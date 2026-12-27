import BtcLean.Impl.ISA.X86.Chain.TxFrame
import BtcLean.Impl.ISA.X86.Chain.TxLength.Inputs
import BtcLean.Impl.ISA.X86.Chain.TxLength.Outputs

/-!
  # The size of a transaction in CheckTransaction of Core on x86-64

  The compiler has placed the serialization with a counting stream into
  `CheckTransaction`. Two loops add up the sizes of the inputs and of the outputs in
  registers.

  Checked claims:
  * `txInputs`, `txOutputs`: the loops add the sizes of all records.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (InputAt OutputAt Rows inputSize inputsSize outputSize
  outputsSize more_rows next_room next_rows)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open TxLength (input_sum output_sum)
open Wide

variable {p : Permissions} {lib : Library} {b w fs : Word} {heap : Memory} {u : Nat → Word}
  {g : Flags}

/-- The registers that both loops leave alone. -/
abbrev txLoopKept : List Nat := [3, 4, 5, 12, 13, 14, 15, 48]

/-- One round of the loop over the inputs. -/
def TxInputDone (b w last fs : Word) (x : TxIn) (u : Nat → Word) (heap : Memory) (t : State) :
    Prop :=
  t.pc = (if last = b + 104#64 then coreAMD64CheckTransactionBase + 256#64
    else coreAMD64CheckTransactionBase + 199#64) ∧ t.mem = heap ∧ t.fsBase = fs ∧
  Keeps (7 :: txLoopKept) t.regs u ∧
  t.regs 1 = b + 104#64 ∧ t.regs 0 = w + BitVec.ofNat 64 (inputSize x)

set_option hygiene false in
/-- Read the result of a round off the registers. -/
local macro "size_done" fact:term : tactic => `(tactic|
  (refine .done ?_
   refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> dsimp only
   · x_fact
   · x_fact
   · x_fact
     try simp only [narrow_ofNat, value, wide]
     exact $fact))

set_option maxRecDepth 65536 in
/-- One input. -/
theorem txInput {x : TxIn} {last : Word} (code : Linked p CoreBlockAMD64.image heap)
    (row : InputAt (user p) b x heap) (u1 : u 1 = b) (u0 : u 0 = w) (u3 : u 3 = last) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 199#64, u, g, heap, fs⟩
      (TxInputDone b w last fs x u heap) := by
  obtain ⟨⟨shown, fixed⟩, _, _, script, _⟩ := row
  change Shown (reads p) 8 (b, 104) at shown
  obtain ⟨v, size, form⟩ := size_field script
  have small := script.small
  have code' := code .checkTransaction
  have wide := wide_small (a := x.scriptSig.code.val.length) (by omega)
  have value := toNat_small32 (a := x.scriptSig.code.val.length) (by omega)
  have zero : BitVec.ofNat 32 x.scriptSig.code.val.length = 0#32 ↔
      x.scriptSig.code.val.length = 0 := by
    rw [← BitVec.toNat_inj, value]
    rfl
  have ⟨one, two, three⟩ := input_sum x small w
  x_run code' 176 240
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rcases form with ⟨eq, _⟩ | ⟨lt, _⟩
    case inr => omega
    subst eq
    x_run code' 186 240
    simp only [wide, zero]
    refine leads_branch (fun none => ?_) fun more => ?_
    · x_run code' 199 256
      size_done (one none)
    · x_run code' 199 256
      size_done (two (by omega))
  · rcases form with ⟨eq, short⟩ | ⟨_, eq⟩
    · subst eq
      omega
    x_run code' 240 800
    simp only [eq, wide, value]
    refine leads_branch (fun short => ?_) fun long => ?_
    · x_run code' 186 240
      simp only [narrow_ofNat, zero]
      refine leads_branch (fun none => ?_) fun more => ?_
      · x_run code' 199 256
        size_done (one none)
      · x_run code' 199 256
        size_done (two short)
    · x_run code' 199 256
      size_done (three long)

/-- One round of the loop over the outputs. -/
def TxOutputDone (b w last fs : Word) (x : TxOut) (u : Nat → Word) (heap : Memory) (t : State) :
    Prop :=
  t.pc = (if last = b + 40#64 then coreAMD64CheckTransactionBase + 392#64
    else coreAMD64CheckTransactionBase + 340#64) ∧ t.mem = heap ∧ t.fsBase = fs ∧
  Keeps (6 :: txLoopKept) t.regs u ∧
  t.regs 1 = b + 40#64 ∧ t.regs 0 = w + BitVec.ofNat 64 (outputSize x)

set_option maxRecDepth 65536 in
/-- One output. -/
theorem txOutput {x : TxOut} {last : Word} (code : Linked p CoreBlockAMD64.image heap)
    (row : OutputAt (user p) b x heap) (u1 : u 1 = b) (u0 : u 0 = w) (u13 : u 13 = last) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 340#64, u, g, heap, fs⟩
      (TxOutputDone b w last fs x u heap) := by
  obtain ⟨⟨shown, fixed⟩, _, script⟩ := row
  change Shown (reads p) 8 (b, 40) at shown
  obtain ⟨v, size, form⟩ := size_field script
  have small := script.small
  clear script
  have code' := code .checkTransaction
  have wide := wide_small (a := x.scriptPubKey.code.val.length) (by omega)
  have value := toNat_small32 (a := x.scriptPubKey.code.val.length) (by omega)
  have zero : BitVec.ofNat 32 x.scriptPubKey.code.val.length = 0#32 ↔
      x.scriptPubKey.code.val.length = 0 := by
    rw [← BitVec.toNat_inj, value]
    rfl
  have ⟨one, two, three⟩ := output_sum x small w
  x_run code' 304 328
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rcases form with ⟨eq, short⟩ | ⟨_, eq⟩
    · subst eq
      omega
    x_run code' 328 368
    simp only [eq, wide, value]
    refine leads_branch (fun long => ?_) fun short => ?_
    · x_run code' 340 392
      size_done (three (by omega))
    · x_run code' 328 331
      simp only [narrow_ofNat, zero]
      refine leads_branch (fun none => ?_) fun more => ?_
      · x_run code' 340 392
        size_done (one none)
      · x_run code' 340 392
        size_done (two (by omega))
  · rcases form with ⟨eq, _⟩ | ⟨lt, _⟩
    case inr => omega
    subst eq
    x_run code' 328 331
    simp only [wide, zero]
    refine leads_branch (fun none => ?_) fun more => ?_
    · x_run code' 340 392
      size_done (one none)
    · x_run code' 340 392
      size_done (two (by omega))

/-- The loop over the inputs. -/
theorem txInputs {x : TxIn} {xs : List TxIn} {last : Word}
    (code : Linked p CoreBlockAMD64.image heap)
    (rows : Rows (user p) (InputAt (user p)) 104 b (x :: xs) heap)
    (room : b.toNat + 104 * (x :: xs).length < 2 ^ 63) (u1 : u 1 = b) (u0 : u 0 = w)
    (u3 : u 3 = last) (end_ : last = b + BitVec.ofNat 64 (104 * (x :: xs).length)) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 199#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckTransactionBase + 256#64) fs fun q out => out = heap ∧
        Keeps (7 :: txLoopKept) q u ∧ q 0 = w + BitVec.ofNat 64 (inputsSize (x :: xs))) := by
  induction xs generalizing x b w u g with
  | nil =>
    refine (txInput code rows.1 u1 u0 u3).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨pc, same, tls, more, q1, q0⟩
    dsimp only at pc same tls more q1 q0
    subst same tls
    rw [ite_eq_left (show last = b + 104#64 from end_)] at pc
    subst pc
    exact reached ⟨rfl, more, q0⟩
  | cons y xs ih =>
    refine (txInput code rows.1 u1 u0 u3).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨pc, same, tls, more, q1, q0⟩
    dsimp only at pc same tls more q1 q0
    subst same tls
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at pc
    subst pc
    have total : w + BitVec.ofNat 64 (inputsSize (x :: y :: xs)) =
        w + BitVec.ofNat 64 (inputSize x) + BitVec.ofNat 64 (inputsSize (y :: xs)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [total]
    refine from_there (ih rows.2 (next_room room) q1 q0 ((more 3 (by decide)).trans u3)
      (end_.trans ?_)) fun q' g out ⟨same, more', q0'⟩ =>
        reached ⟨same, fun i mem => (more' i mem).trans (more i mem), q0'⟩
    rw [BitVec.add_assoc]
    exact next_rows

/-- The loop over the outputs. -/
theorem txOutputs {x : TxOut} {xs : List TxOut} {last : Word}
    (code : Linked p CoreBlockAMD64.image heap)
    (rows : Rows (user p) (OutputAt (user p)) 40 b (x :: xs) heap)
    (room : b.toNat + 40 * (x :: xs).length < 2 ^ 63) (u1 : u 1 = b) (u0 : u 0 = w)
    (u13 : u 13 = last) (end_ : last = b + BitVec.ofNat 64 (40 * (x :: xs).length)) :
    Leads p lib ⟨coreAMD64CheckTransactionBase + 340#64, u, g, heap, fs⟩
      (Reached (coreAMD64CheckTransactionBase + 392#64) fs fun q out => out = heap ∧
        Keeps (6 :: txLoopKept) q u ∧ q 0 = w + BitVec.ofNat 64 (outputsSize (x :: xs))) := by
  induction xs generalizing x b w u g with
  | nil =>
    refine (txOutput code rows.1 u1 u0 u13).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨pc, same, tls, more, q1, q0⟩
    dsimp only at pc same tls more q1 q0
    subst same tls
    rw [ite_eq_left (show last = b + 40#64 from end_)] at pc
    subst pc
    exact reached ⟨rfl, more, q0⟩
  | cons y xs ih =>
    refine (txOutput code rows.1 u1 u0 u13).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨pc, same, tls, more, q1, q0⟩
    dsimp only at pc same tls more q1 q0
    subst same tls
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at pc
    subst pc
    have total : w + BitVec.ofNat 64 (outputsSize (x :: y :: xs)) =
        w + BitVec.ofNat 64 (outputSize x) + BitVec.ofNat 64 (outputsSize (y :: xs)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [total]
    refine from_there (ih rows.2 (next_room room) q1 q0 ((more 13 (by decide)).trans u13)
      (end_.trans ?_)) fun q' g out ⟨same, more', q0'⟩ =>
        reached ⟨same, fun i mem => (more' i mem).trans (more i mem), q0'⟩
    rw [BitVec.add_assoc]
    exact next_rows

end BtcLean.Impl.ISA.X86.Chain
