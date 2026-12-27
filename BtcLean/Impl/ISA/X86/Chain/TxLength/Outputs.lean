import BtcLean.Impl.ISA.RV64.Chain.LengthOutputs
import BtcLean.Impl.ISA.X86.Chain.Reached
import BtcLean.Impl.ISA.X86.Chain.ScriptSize
import BtcLean.Impl.ISA.X86.Chain.TxLength.Measuring
import BtcLean.Impl.ISA.X86.Chain.TxLength.Site

/-!
  # The sizes of the outputs in Core on x86-64

  The loop over the outputs adds 8 bytes and the packed script for each output.
  It stores the counter in every round.

  Checked claims:
  * `outputLoop`: the counter grows by the sizes of all outputs.
-/

namespace BtcLean.Impl.ISA.X86.Chain.TxLength

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (OutputAt Rows outputSize outputsSize packedSize prefixSize
  more_rows next_room next_rows)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {counter fs a b w : Word} {m heap : Memory}
  {r u : Nat → Word} {g : Flags}

/-- One round of the loop over the outputs. -/
def OutputDone (p : Permissions) (counter fs : Word) (r : Nat → Word) (m : Memory)
    (w b last a : Word) (x : TxOut) (u : Nat → Word) (t : State) : Prop :=
  t.pc = (if last = b + 40#64 then coreAMD64TransactionLengthBase + 362#64
    else coreAMD64TransactionLengthBase + 316#64) ∧ t.fsBase = fs ∧
  Measuring p counter fs r m (w + BitVec.ofNat 64 (outputSize x)) t.regs t.mem ∧
  Keeps [5, 8, 12, 13, 14, 15] t.regs u ∧ t.regs 1 = b + 40#64 ∧
  readLE t.mem (r 4 - 80#64) 8 = a

/-- The three ways to add the size of an output. -/
private theorem output_sum (x : TxOut) (small : x.scriptPubKey.code.val.length < 2 ^ 31)
    (w : Word) :
    (x.scriptPubKey.code.val.length = 0 → w + 9#64 = w + BitVec.ofNat 64 (outputSize x)) ∧
    (x.scriptPubKey.code.val.length ≤ 252 →
      w + (9#64 + BitVec.ofNat 64 x.scriptPubKey.code.val.length) =
        w + BitVec.ofNat 64 (outputSize x)) ∧
    (¬x.scriptPubKey.code.val.length ≤ 252 →
      (if x.scriptPubKey.code.val.length ≤ 65535 then w + 11#64 else w + 13#64) +
        BitVec.ofNat 64 x.scriptPubKey.code.val.length = w + BitVec.ofNat 64 (outputSize x)) := by
  unfold outputSize packedSize prefixSize
  generalize x.scriptPubKey.code.val.length = n at small ⊢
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
/-- Read the result of a round off the registers and the counter. -/
local macro "output_done" fact:term : tactic => `(tactic|
  (refine .done ?_
   refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only
   · constructor
     case total =>
       x_fact
       try simp only [narrow_ofNat, value]
       exact $fact
     all_goals x_fact
   all_goals x_fact))

set_option maxRecDepth 65536 in
theorem outputStep (site : Site p counter r m) {x : TxOut} {last : Word}
    (frame : Measuring p counter fs r m w u heap) (row : OutputAt (user p) b x heap)
    (u1 : u 1 = b) (u8 : u 8 = last) (number : readLE heap (r 4 - 80#64) 8 = a) :
    Leads p lib ⟨coreAMD64TransactionLengthBase + 316#64, u, g, heap, fs⟩
      (OutputDone p counter fs r m w b last a x u) := by
  obtain ⟨code, u4, u3, df, stream, s3, s5, s12, s13, s14, s15, sg, total, changes⟩ := frame
  obtain ⟨link, _, top, stack, streamShown, target, countOwned, one', two', three'⟩ := site
  obtain ⟨⟨shown, fixed⟩, _, script⟩ := row
  change Shown (reads p) 8 (b, 40) at shown
  obtain ⟨v, size, form⟩ := size_field script
  have small := script.small
  clear script
  have code' := code .transactionLength
  have wide := wide_small (a := x.scriptPubKey.code.val.length) (by omega)
  have value := toNat_small32 (a := x.scriptPubKey.code.val.length) (by omega)
  have zero : BitVec.ofNat 32 x.scriptPubKey.code.val.length = 0#32 ↔
      x.scriptPubKey.code.val.length = 0 := by
    rw [← BitVec.toNat_inj, value]
    rfl
  have ⟨one, two, three⟩ := output_sum x small w
  x_run code' 288 343
  refine leads_branch (fun yes => ?_) fun no => ?_
  · rcases form with ⟨eq, _⟩ | ⟨lt, _⟩
    case inr => omega
    subst eq
    x_run code' 301 307
    simp only [wide, zero]
    refine leads_branch (fun none => ?_) fun more => ?_
    · x_run code' 316 362
      output_done (one none)
    · x_run code' 316 362
      output_done (two (by omega))
  · rcases form with ⟨eq, short⟩ | ⟨_, eq⟩
    · subst eq
      omega
    x_run code' 342 560
    simp only [eq, wide, value]
    refine leads_branch (fun long => ?_) fun short => ?_
    · x_run code' 316 362
      output_done (three (by omega))
    · x_run code' 301 353
      simp only [narrow_ofNat, zero]
      refine leads_branch (fun none => ?_) fun more => ?_
      · x_run code' 316 362
        output_done (one none)
      · x_run code' 316 362
        output_done (two (by omega))

set_option maxRecDepth 65536 in
/-- The loop over the outputs. It keeps the registers of the transaction. -/
theorem outputLoop (site : Site p counter r m)
    (safe : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem) {x : TxOut}
    {xs : List TxOut} {last : Word} {v : Nat → Word} (frame : Measuring p counter fs r m w u heap)
    (keeps : Keeps [5, 12, 13, 14, 15] u v)
    (rows : Rows (user p) (OutputAt (user p)) 40 b (x :: xs) heap)
    (room : b.toNat + 40 * (x :: xs).length < 2 ^ 63) (u1 : u 1 = b) (u8 : u 8 = last)
    (end_ : last = b + BitVec.ofNat 64 (40 * (x :: xs).length))
    (number : readLE heap (r 4 - 80#64) 8 = a) :
    Leads p lib ⟨coreAMD64TransactionLengthBase + 316#64, u, g, heap, fs⟩
      (Reached (coreAMD64TransactionLengthBase + 362#64) fs fun u heap =>
        Measuring p counter fs r m (w + BitVec.ofNat 64 (outputsSize (x :: xs))) u heap ∧
          Keeps [5, 12, 13, 14, 15] u v ∧ readLE heap (r 4 - 80#64) 8 = a) := by
  induction xs generalizing x b w u g heap with
  | nil =>
    refine (outputStep site frame rows.1 u1 u8 number).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨pc, tls, frame, more, _, number⟩
    dsimp only at pc tls frame more number
    subst tls
    rw [ite_eq_left (show last = b + 40#64 from end_)] at pc
    subst pc
    rw [show outputsSize [x] = outputSize x from rfl]
    exact reached ⟨frame, by x_fact, number⟩
  | cons y xs ih =>
    refine ((outputStep site frame rows.1 u1 u8 number).frozen safe).bind ?_
    rintro ⟨_, q, g, _, _⟩ ⟨⟨pc, tls, frame, more, q1, number⟩, frozen⟩
    dsimp only at pc tls frame more q1 number frozen
    subst tls
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at pc
    subst pc
    have total : w + BitVec.ofNat 64 (outputsSize (x :: y :: xs)) =
        w + BitVec.ofNat 64 (outputSize x) + BitVec.ofNat 64 (outputsSize (y :: xs)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [total]
    refine ih frame ?_ (rows.2.frozen frozen) (next_room room) q1
      ((more 8 (by decide)).trans u8) (end_.trans ?_) number
    · x_fact
    · rw [BitVec.add_assoc]
      exact next_rows

end BtcLean.Impl.ISA.X86.Chain.TxLength
