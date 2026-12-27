import BtcLean.Impl.ISA.RV64.Chain.LengthInputs
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.ScriptSize
import BtcLean.Impl.ISA.X86.Chain.TxLength.Measuring
import BtcLean.Impl.ISA.X86.Chain.TxLength.Site

/-!
  # The sizes of the inputs in Core on x86-64

  The loop over the inputs adds 40 bytes and the packed script for each input.
  It stores the sum when it ends.

  Checked claims:
  * `inputLoop`: the counter grows by the sizes of all inputs.
-/

namespace BtcLean.Impl.ISA.X86.Chain.TxLength

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (InputAt Rows inputSize inputsSize packedSize prefixSize more_rows
  next_room next_rows)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {counter fs a b w w' : Word} {m heap : Memory}
  {r u : Nat → Word} {g : Flags}

/-- One round of the loop over the inputs. -/
def InputDone (b w' last fs : Word) (x : TxIn) (u : Nat → Word) (heap : Memory)
    (t : State) : Prop :=
  t.pc = (if last = b + 104#64 then coreAMD64TransactionLengthBase + 208#64
    else coreAMD64TransactionLengthBase + 151#64) ∧ t.mem = heap ∧ t.fsBase = fs ∧
  Keeps [3, 4, 5, 12, 13, 14, 15, 48] t.regs u ∧
  t.regs 1 = b + 104#64 ∧ t.regs 0 = w' + BitVec.ofNat 64 (inputSize x)

/-- The three ways to add the size of an input. -/
private theorem input_sum (x : TxIn) (small : x.scriptSig.code.val.length < 2 ^ 31) (w : Word) :
    (x.scriptSig.code.val.length = 0 → w + 41#64 = w + BitVec.ofNat 64 (inputSize x)) ∧
    (x.scriptSig.code.val.length ≤ 252 →
      w + (37#64 + (BitVec.ofNat 64 x.scriptSig.code.val.length + 4#64)) =
        w + BitVec.ofNat 64 (inputSize x)) ∧
    (¬x.scriptSig.code.val.length ≤ 252 →
      (if x.scriptSig.code.val.length ≤ 65535 then w + 39#64 else w + 41#64) +
        (BitVec.ofNat 64 x.scriptSig.code.val.length + 4#64) =
          w + BitVec.ofNat 64 (inputSize x)) := by
  unfold inputSize packedSize prefixSize
  generalize x.scriptSig.code.val.length = n at small ⊢
  refine ⟨fun none => ?_, fun few => ?_, fun many => ?_⟩
  · subst none
    rfl
  · rw [ite_eq_left (by omega)]
    bv_omega
  · by_cases h : n ≤ 65535
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega)]
      bv_omega
    · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      bv_omega

set_option hygiene false in
/-- Read the result of a round off the registers. -/
local macro "input_done" fact:term : tactic => `(tactic|
  (refine .done ?_
   refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> dsimp only
   · x_fact
   · x_fact
   · x_fact
     try simp only [narrow_ofNat, value]
     exact $fact))

set_option maxRecDepth 65536 in
theorem inputStep {x : TxIn} {last : Word} (code : Linked p CoreBlockAMD64.image heap)
    (row : InputAt (user p) b x heap) (u1 : u 1 = b) (u0 : u 0 = w') (u14 : u 14 = last) :
    Leads p lib ⟨coreAMD64TransactionLengthBase + 151#64, u, g, heap, fs⟩
      (InputDone b w' last fs x u heap) := by
  obtain ⟨⟨shown, fixed⟩, _, _, script, _⟩ := row
  change Shown (reads p) 8 (b, 104) at shown
  obtain ⟨v, size, form⟩ := size_field script
  have small := script.small
  have code' := code .transactionLength
  have wide := wide_small (a := x.scriptSig.code.val.length) (by omega)
  have value := toNat_small32 (a := x.scriptSig.code.val.length) (by omega)
  have zero : BitVec.ofNat 32 x.scriptSig.code.val.length = 0#32 ↔
      x.scriptSig.code.val.length = 0 := by
    rw [← BitVec.toNat_inj, value]
    rfl
  have ⟨one, two, three⟩ := input_sum x small w'
  x_run code' 128 192
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rcases form with ⟨eq, _⟩ | ⟨lt, _⟩
    case inr => omega
    subst eq
    x_run code' 138 192
    simp only [wide, zero]
    refine leads_branch (fun none => ?_) fun more => ?_
    · x_run code' 151 208
      input_done (one none)
    · x_run code' 151 208
      input_done (two (by omega))
  · rcases form with ⟨eq, short⟩ | ⟨_, eq⟩
    · subst eq
      omega
    x_run code' 192 592
    simp only [eq, wide, value]
    refine leads_branch (fun short => ?_) fun long => ?_
    · x_run code' 138 192
      simp only [narrow_ofNat, zero]
      refine leads_branch (fun none => ?_) fun more => ?_
      · x_run code' 151 208
        input_done (one none)
      · x_run code' 151 208
        input_done (two short)
    · x_run code' 151 208
      input_done (three long)

set_option maxRecDepth 65536 in
/-- The loop over the inputs. It keeps the registers of the transaction. -/
theorem inputLoop (site : Site p counter r m) {x : TxIn} {xs : List TxIn} {last : Word}
    {v : Nat → Word} (frame : Measuring p counter fs r m w u heap)
    (keeps : Keeps [5, 12, 13, 14, 15] u v)
    (rows : Rows (user p) (InputAt (user p)) 104 b (x :: xs) heap)
    (room : b.toNat + 104 * (x :: xs).length < 2 ^ 63) (u1 : u 1 = b) (u0 : u 0 = w')
    (u14 : u 14 = last) (end_ : last = b + BitVec.ofNat 64 (104 * (x :: xs).length))
    (number : readLE heap (r 4 - 80#64) 8 = a) :
    Leads p lib ⟨coreAMD64TransactionLengthBase + 151#64, u, g, heap, fs⟩
      (Reached (coreAMD64TransactionLengthBase + 211#64) fs fun u heap =>
        Measuring p counter fs r m (w' + BitVec.ofNat 64 (inputsSize (x :: xs))) u heap ∧
          Keeps [5, 12, 13, 14, 15] u v ∧ readLE heap (r 4 - 80#64) 8 = a) := by
  induction xs generalizing x b w' u g with
  | nil =>
    refine (inputStep frame.code rows.1 u1 u0 u14).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨pc, same, tls, more, q1, q0⟩
    dsimp only at pc same tls more q1 q0
    subst same tls
    rw [ite_eq_left (show last = b + 104#64 from end_)] at pc
    subst pc
    obtain ⟨code, u4, u3, df, stream, s3, s5, s12, s13, s14, s15, sg, total, changes⟩ := frame
    obtain ⟨link, _, top, stack, streamShown, target, countOwned, one, two, three⟩ := site
    have code' := code .transactionLength
    rw [show inputsSize [x] = inputSize x from rfl]
    x_run code' 211
    refine reached ⟨?_, ?_, ?_⟩
    · constructor <;> x_fact
    all_goals x_fact
  | cons y xs ih =>
    refine (inputStep frame.code rows.1 u1 u0 u14).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨pc, same, tls, more, q1, q0⟩
    dsimp only at pc same tls more q1 q0
    subst same tls
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at pc
    subst pc
    have total : w' + BitVec.ofNat 64 (inputsSize (x :: y :: xs)) =
        w' + BitVec.ofNat 64 (inputSize x) + BitVec.ofNat 64 (inputsSize (y :: xs)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [total]
    refine ih ?_ ?_ rows.2 (next_room room) q1 q0
      ((more 14 (by decide)).trans u14) (end_.trans ?_)
    · obtain ⟨code, u4, u3, df, stream, s3, s5, s12, s13, s14, s15, sg, total, changes⟩ := frame
      constructor <;> x_fact
    · x_fact
    · rw [BitVec.add_assoc]
      exact next_rows

end BtcLean.Impl.ISA.X86.Chain.TxLength
