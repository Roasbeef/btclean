import BtcLean.Impl.ISA.RV64.Chain.LengthFrame

/-!
  # The sizes of the inputs in Core on RV64

  The loop over the inputs adds 40 bytes and the packed script for each input.
  It stores the sum when it ends.

  Checked claims:
  * `inputLoop`: the counter grows by the sizes of all inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core (Storage)
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {cell counter a b w w' : Word} {m heap : Memory}
  {r u : Nat → Word} {bytes : List UInt8}

/-- The size of an input without its witness. -/
def inputSize (x : TxIn) : Nat := 40 + packedSize x.scriptSig.code.val.length

/-- The sizes of all inputs. -/
def inputsSize (xs : List TxIn) : Nat := (xs.map inputSize).sum

/-- One round of the loop over the inputs. -/
def InputDone (b w' last : Word) (x : TxIn) (u : Nat → Word) (heap : Memory)
    (t : State) : Prop :=
  t.pc = (if last = b + 104#64 then coreRV64TransactionLengthBase + 200#64
    else coreRV64TransactionLengthBase + 154#64) ∧ t.mem = heap ∧
  Keeps [2, 3, 4, 9, 10, 16, 17, 18, 19, 20, 21, 23, 25, 27] t.regs u ∧
  t.regs 14 = b + 104#64 ∧ t.regs 12 = w' + BitVec.ofNat 64 (inputSize x)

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
     exact congrArg (fun n => w' + BitVec.ofNat 64 n)
       (by unfold inputSize packedSize prefixSize; split_ifs <;> omega)))

set_option maxRecDepth 65536 in
theorem inputStep {x : TxIn} {last : Word}
    (code : Linked p CoreBlockRV64.image heap) (row : InputAt p b x heap)
    (u14 : u 14 = b) (u12 : u 12 = w') (u16 : u 16 = 28#64) (u17 : u 17 = 252#64)
    (u10 : u 10 = 65536#64) (u18 : u 18 = last) :
    Leads p lib ⟨coreRV64TransactionLengthBase + 154#64, u, heap⟩
      (InputDone b w' last x u heap) := by
  obtain ⟨⟨shown, fixed⟩, _, _, script, _⟩ := row
  obtain ⟨v, size, form⟩ := script.size
  have small := script.small
  have code' := code .transactionLength
  rv_run code' 142 188
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have value : (v.setWidth 32).signExtend 64 = BitVec.ofNat 64 x.scriptSig.code.val.length := by
      rcases form with ⟨eq, _⟩ | ⟨lt, _⟩
      · exact eq
      · exact absurd yes (Nat.not_le.mpr lt)
    rw [value]
    rv_run code' 142 188
    refine leads_branch (fun zero => ?_) fun more => ?_
    · have none : x.scriptSig.code.val.length = 0 := ofNat_zero (by omega) zero
      rv_run code' 142 188
      input_done
    · rv_run code' 142 188
      rv_run code' 142
      input_done
  · rcases form with ⟨eq, short⟩ | ⟨_, value⟩
    · rw [eq, toNat_small (by omega)] at no
      exact absurd short no
    rv_run code' 142 188
    rw [value, toNat_small (by omega)]
    refine leads_branch (fun short => ?_) fun long => ?_
    · rv_run code' 142 188
      refine leads_branch (fun zero => ?_) fun more => ?_
      · have none : x.scriptSig.code.val.length = 0 := ofNat_zero (by omega) zero
        rv_run code' 142 188
        input_done
      · rv_run code' 142 188
        rv_run code' 142
        input_done
    · rv_run code' 142 188
      rw [toNat_small (by omega)]
      refine leads_branch (fun wide => ?_) fun narrow => ?_
      · rv_run code' 142 188
        rv_run code' 142
        input_done
      · rv_run code' 142 188
        rv_run code' 142
        input_done

set_option maxRecDepth 65536 in
theorem inputLoop (site : Site p counter r m) {x : TxIn} {xs : List TxIn}
    {flag last tx first count : Word} (frame : Measuring p lib cell counter r m w u heap)
    (fields : Fields flag last tx first count u) (rows : Rows p (InputAt p) 104 b (x :: xs) heap)
    (room : b.toNat + 104 * (x :: xs).length < 2 ^ 63)
    (u14 : u 14 = b) (u12 : u 12 = w') (u16 : u 16 = 28#64) (u17 : u 17 = 252#64)
    (u10 : u 10 = 65536#64) (end_ : last = b + BitVec.ofNat 64 (104 * (x :: xs).length)) :
    Leads p lib ⟨coreRV64TransactionLengthBase + 154#64, u, heap⟩
      (Reached (coreRV64TransactionLengthBase + 204#64) fun u heap =>
        Measuring p lib cell counter r m (w' + BitVec.ofNat 64 (inputsSize (x :: xs))) u heap ∧
          Fields flag last tx first count u) := by
  induction xs generalizing x b w' u with
  | nil =>
    refine (inputStep frame.code rows.1 u14 u12 u16 u17 u10 fields.u18).bind ?_
    rintro ⟨_, q, _⟩ ⟨pc, same, keeps, q14, q12⟩
    dsimp only at pc same keeps q14 q12
    subst same
    rw [ite_eq_left (show last = b + 104#64 from end_)] at pc
    subst pc
    obtain ⟨host, code, inverses, u2, u20, u25, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22,
      s23, s24, s25, s26, s27, sg, total, changes⟩ := frame
    obtain ⟨u9, u18, u19, u21, u23⟩ := fields
    obtain ⟨link, stack, stream, target, countOwned, one, two, three⟩ := site
    have host' := host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
    have code' := code .transactionLength
    rw [show inputsSize [x] = inputSize x from rfl]
    rv_run code' 204
    refine reached ⟨?_, ?_⟩
    · constructor <;> rv_fact
    · constructor <;> rv_fact
  | cons y xs ih =>
    refine (inputStep frame.code rows.1 u14 u12 u16 u17 u10 fields.u18).bind ?_
    rintro ⟨_, q, _⟩ ⟨pc, same, keeps, q14, q12⟩
    dsimp only at pc same keeps q14 q12
    subst same
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at pc
    subst pc
    have total : w' + BitVec.ofNat 64 (inputsSize (x :: y :: xs)) =
        w' + BitVec.ofNat 64 (inputSize x) + BitVec.ofNat 64 (inputsSize (y :: xs)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [total]
    refine ih ?_ ?_ rows.2 (next_room room) q14 q12 ?_ ?_ ?_ (end_.trans ?_)
    · obtain ⟨host, code, inverses, u2, u20, u25, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22,
        s23, s24, s25, s26, s27, sg, total, changes⟩ := frame
      constructor <;> rv_fact
    · obtain ⟨u9, u18, u19, u21, u23⟩ := fields
      constructor <;> rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rw [BitVec.add_assoc]
      exact next_rows

end BtcLean.Impl.ISA.RV64.Chain
