import BtcLean.Impl.ISA.RV64.Chain.LengthFrame

/-!
  # The sizes of the outputs in Core on RV64

  The loop over the outputs adds 8 bytes and the packed script for each output.

  Checked claims:
  * `outputLoop`: the counter grows by the sizes of all outputs.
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

/-- The size of an output. -/
def outputSize (x : TxOut) : Nat := 8 + packedSize x.scriptPubKey.code.val.length

/-- The sizes of all outputs. -/
def outputsSize (xs : List TxOut) : Nat := (xs.map outputSize).sum

/-- One round of the loop over the outputs. -/
def OutputDone (p : Permissions) (lib : Library) (cell counter : Word) (r : Nat → Word)
    (m : Memory) (w b last : Word) (x : TxOut) (u : Nat → Word) (t : State) : Prop :=
  t.pc = (if last = b + 40#64 then coreRV64TransactionLengthBase + 324#64
    else coreRV64TransactionLengthBase + 282#64) ∧
  Measuring p lib cell counter r m (w + BitVec.ofNat 64 (outputSize x)) t.regs t.mem ∧
  Keeps [9, 10, 11, 16, 18, 19, 21, 23] t.regs u ∧ t.regs 8 = b + 40#64

set_option hygiene false in
/-- Read the result of a round off the registers and the counter. -/
local macro "output_done" : tactic => `(tactic|
  (refine .done ?_
   refine ⟨rfl, ?_, ?_, ?_⟩ <;> dsimp only
   · constructor
     case total =>
       rv_fact
       try simp only [up_down (show x.scriptPubKey.code.val.length < 2 ^ 32 by omega),
         ← BitVec.ofNat_add]
       exact congrArg (fun n => w + BitVec.ofNat 64 n)
         (by unfold outputSize packedSize prefixSize; split_ifs <;> omega)
     all_goals rv_fact
   · rv_keeps
   · rv_fact))

set_option maxRecDepth 65536 in
theorem outputStep (site : Site p counter r m) {x : TxOut} {last : Word}
    (frame : Measuring p lib cell counter r m w u heap) (row : OutputAt p b x heap)
    (u8 : u 8 = b) (u11 : u 11 = 28#64) (u16 : u 16 = 252#64) (u10 : u 10 = 65536#64)
    (u19 : u 19 = last) :
    Leads p lib ⟨coreRV64TransactionLengthBase + 282#64, u, heap⟩
      (OutputDone p lib cell counter r m w b last x u) := by
  obtain ⟨host, code, inverses, u2, u20, u25, u27, kept, s1, s8, s9, s18, s19, s20, s21, s22,
    s23, s24, s25, s26, s27, sg, total, changes⟩ := frame
  obtain ⟨link, stack, stream, target, countOwned, one, two, three⟩ := site
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  obtain ⟨⟨shown, fixed⟩, _, script⟩ := row
  obtain ⟨v, size, form⟩ := script.size
  simp only [BitVec.add_assoc, addLiterals, readMemory] at size
  have small := script.small
  clear script
  have code' := code .transactionLength
  rv_run code' 282 324
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have value : (v.setWidth 32).signExtend 64 =
        BitVec.ofNat 64 x.scriptPubKey.code.val.length := by
      rcases form with ⟨eq, _⟩ | ⟨lt, _⟩
      · exact eq
      · exact absurd yes (Nat.not_le.mpr lt)
    rw [value]
    rv_run code' 282 324
    refine leads_branch (fun zero => ?_) fun more => ?_
    · have none : x.scriptPubKey.code.val.length = 0 := ofNat_zero (by omega) zero
      rv_run code' 282 324
      output_done
    · rv_run code' 282 324
      output_done
  · rcases form with ⟨eq, short⟩ | ⟨_, value⟩
    · rw [eq, toNat_small (by omega)] at no
      exact absurd short no
    rv_run code' 282 324
    rw [value, toNat_small (by omega)]
    refine leads_branch (fun long => ?_) fun short => ?_
    · rv_run code' 282 324
      rw [toNat_small (by omega)]
      refine leads_branch (fun wide => ?_) fun narrow => ?_
      · rv_run code' 282 324
        output_done
      · rv_run code' 282 324
        output_done
    · rv_run code' 282 324
      refine leads_branch (fun zero => ?_) fun more => ?_
      · have none : x.scriptPubKey.code.val.length = 0 := ofNat_zero (by omega) zero
        rv_run code' 282 324
        output_done
      · rv_run code' 282 324
        output_done

set_option maxRecDepth 65536 in
theorem outputLoop (site : Site p counter r m) {x : TxOut} {xs : List TxOut}
    {flag tail first count last : Word} (frame : Measuring p lib cell counter r m w u heap)
    (rows : Rows p (OutputAt p) 40 b (x :: xs) heap)
    (room : b.toNat + 40 * (x :: xs).length < 2 ^ 63)
    (u8 : u 8 = b) (u11 : u 11 = 28#64) (u16 : u 16 = 252#64) (u10 : u 10 = 65536#64)
    (u19 : u 19 = last) (end_ : last = b + BitVec.ofNat 64 (40 * (x :: xs).length))
    (u9 : u 9 = flag) (u18 : u 18 = tail) (u21 : u 21 = first) (u23 : u 23 = count) :
    Leads p lib ⟨coreRV64TransactionLengthBase + 282#64, u, heap⟩
      (Reached (coreRV64TransactionLengthBase + 324#64) fun u heap =>
        Measuring p lib cell counter r m (w + BitVec.ofNat 64 (outputsSize (x :: xs))) u heap ∧
          u 9 = flag ∧ u 18 = tail ∧ u 21 = first ∧ u 23 = count) := by
  induction xs generalizing x b w u heap with
  | nil =>
    refine (outputStep site frame rows.1 u8 u11 u16 u10 u19).bind ?_
    rintro ⟨_, q, _⟩ ⟨pc, frame, keeps, _⟩
    dsimp only at pc frame keeps
    rw [ite_eq_left (show last = b + 40#64 from end_)] at pc
    subst pc
    rw [show outputsSize [x] = outputSize x from rfl]
    exact reached ⟨frame, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
  | cons y xs ih =>
    refine ((outputStep site frame rows.1 u8 u11 u16 u10 u19).frozen frame.host.keep).bind ?_
    rintro ⟨_, q, _⟩ ⟨⟨pc, frame, keeps, q8⟩, frozen⟩
    dsimp only at pc frame keeps q8 frozen
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at pc
    subst pc
    have total : w + BitVec.ofNat 64 (outputsSize (x :: y :: xs)) =
        w + BitVec.ofNat 64 (outputSize x) + BitVec.ofNat 64 (outputsSize (y :: xs)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [total]
    refine ih frame (rows.2.frozen frozen) (next_room room) q8 ?_ ?_ ?_ ?_ (end_.trans ?_)
      ?_ ?_ ?_ ?_
    case refine_5 =>
      rw [BitVec.add_assoc]
      exact next_rows
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
