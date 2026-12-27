import BtcLean.Impl.ISA.RV64.Chain.SigOps
import BtcLean.Script.SigOps.Transaction

/-!
  # The legacy signature-operation count of a transaction in Core on RV64

  `GetLegacySigOpCount` adds the inaccurate counts of all input and output
  scripts in 32 bits.

  Checked claims:
  * `leads_legacySigOpCount`: the function returns the low 32 bits of the
    specified count.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {cell b : Word} {m : Memory} {r : Nat → Word}
  {acc : Nat}

/-- The inaccurate counts of the output scripts. -/
def outputCount (xs : List TxOut) : Nat :=
  (xs.map fun x => sigOpCount false x.scriptPubKey.code.val).sum

/-- The inaccurate counts of the input scripts. -/
def inputCount (xs : List TxIn) : Nat :=
  (xs.map fun x => sigOpCount false x.scriptSig.code.val).sum

/-- A sum of 32 bits. -/
theorem sx_sum (n k : Nat) : sx (sx (word n) + sx (word k)) = sx (word (n + k)) := by
  unfold sx word
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 n = x
  generalize BitVec.ofNat 64 k = y
  have back (z : BitVec 32) : (z.signExtend 64).setWidth 32 = z := by
    ext i lt
    rw [BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_signExtend,
      dite_eq_left lt]
  simp only [BitVec.truncate_eq_setWidth]
  rw [BitVec.setWidth_add _ _ (by decide), back, back, BitVec.setWidth_add _ _ (by decide)]

/-- The frame of the function while it counts. The registers `u` and the
memory `heap` are the current ones, and `r` and `m` those of the entry. -/
private structure Counting (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m : Memory) (acc : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  host : Host p lib cell heap
  code : Linked p CoreBlockRV64.image heap
  u2 : u 2 = r 2 - 64#64
  u9 : u 9 = sx (word acc)
  u20 : u 20 = cell
  kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  sg : readLE heap (r 2 - 56#64) 8 = readLE heap cell 8
  changes : Changes [(r 2 - 304#64, 304)] m heap

/-- The function has returned the low half of `n`. -/
private abbrev Counted (r : Nat → Word) (m : Memory) (n : Nat) : State → Prop :=
  Returned ⟨coreRV64LegacySigOpCountBase, r, m⟩ [(r 2 - 304#64, 304)] fun q _ =>
    q 10 = sx (word n)

set_option maxRecDepth 65536 in
private theorem finish (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 304#64, 304)) {u : Nat → Word} {heap : Memory}
    (frame : Counting p lib cell r m acc u heap) :
    Leads p lib ⟨coreRV64LegacySigOpCountBase + 104#64, u, heap⟩ (Counted r m acc) := by
  obtain ⟨host, code, u2, u9, u20, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  have code' := code .legacySigOpCount
  rv_run code'
  rv_run code'
  rv_return

set_option maxRecDepth 65536 in
private theorem outputLoop (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 304#64, 304)) {x : TxOut} {xs : List TxOut}
    {u : Nat → Word} {heap : Memory} (frame : Counting p lib cell r m acc u heap)
    (rows : Rows p (OutputAt p) 40 b (x :: xs) heap)
    (room : b.toNat + 40 * (x :: xs).length < 2 ^ 63)
    (u8 : u 8 = b) (u18 : u 18 = b + BitVec.ofNat 64 (40 * (x :: xs).length)) :
    Leads p lib ⟨coreRV64LegacySigOpCountBase + 80#64, u, heap⟩
      (Counted r m (acc + outputCount (x :: xs))) := by
  induction xs generalizing b x acc u heap with
  | nil =>
    obtain ⟨host, code, u2, u9, u20, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
    obtain ⟨⟨record, _, script⟩, _⟩ := rows
    have host' := host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
    have code' := code .legacySigOpCount
    rv_run code'
    rv_call leads_looseCount with q heap changes result
    rv_run code' 104
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    have total : acc + outputCount [x] = acc + sigOpCount false x.scriptPubKey.code.val := by
      simp only [outputCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero]
    rw [total]
    refine finish (cell := cell) link stack ?_
    constructor
    case u9 => exact sx_sum _ _
    all_goals rv_fact
  | cons y xs ih =>
    obtain ⟨host, code, u2, u9, u20, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
    obtain ⟨⟨record, _, script⟩, rows⟩ := rows
    have host' := host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
    have code' := code .legacySigOpCount
    rv_run code'
    rv_call leads_looseCount with q heap changes result
    rv_run code' 104
    refine leads_branch (fun yes => absurd yes (more_rows (by decide) room)) fun _ => ?_
    have total : acc + outputCount (x :: y :: xs) =
        acc + sigOpCount false x.scriptPubKey.code.val + outputCount (y :: xs) := by
      simp only [outputCount, List.map_cons, List.sum_cons, Nat.add_assoc]
    rw [total]
    refine ih ?_ rows (next_room room) ?_ ?_
    · constructor
      case u9 => exact sx_sum _ _
      all_goals rv_fact
    · rv_fact
    · rv_fact
      exact next_rows

set_option maxRecDepth 65536 in
/-- The second half of the function, with S3 at the transaction. -/
private theorem outputs (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 304#64, 304)) {xs : List TxOut}
    {u : Nat → Word} {heap : Memory} (frame : Counting p lib cell r m acc u heap)
    (vector : VectorAt p (OutputAt p) 40 (b + 24#64) xs heap) (u19 : u 19 = b) :
    Leads p lib ⟨coreRV64LegacySigOpCountBase + 68#64, u, heap⟩
      (Counted r m (acc + outputCount xs)) := by
  obtain ⟨host, code, u2, u9, u20, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := vector
  simp only [BitVec.add_assoc, addLiterals, readMemory] at first last
  have code' := code .legacySigOpCount
  rv_run code' 80 104
  cases xs with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _) no
    rw [show acc + outputCount [] = acc from rfl]
    refine finish (cell := cell) link stack ?_
    constructor <;> rv_fact
  | cons x xs =>
    refine leads_branch (fun yes => absurd yes (some_rows (by decide) room)) fun _ => ?_
    refine outputLoop (cell := cell) (b := start) link stack ?_ rows room ?_ ?_
    · constructor <;> rv_fact
    all_goals rv_fact

set_option maxRecDepth 65536 in
private theorem inputLoop (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 304#64, 304)) {x : TxIn} {xs : List TxIn}
    {ys : List TxOut} {a : Word} {u : Nat → Word} {heap : Memory}
    (frame : Counting p lib cell r m acc u heap)
    (vector : VectorAt p (OutputAt p) 40 (a + 24#64) ys heap) (u19 : u 19 = a)
    (rows : Rows p (InputAt p) 104 b (x :: xs) heap)
    (room : b.toNat + 104 * (x :: xs).length < 2 ^ 63)
    (u8 : u 8 = b) (u18 : u 18 = b + BitVec.ofNat 64 (104 * (x :: xs).length)) :
    Leads p lib ⟨coreRV64LegacySigOpCountBase + 44#64, u, heap⟩
      (Counted r m (acc + inputCount (x :: xs) + outputCount ys)) := by
  induction xs generalizing b x acc u heap with
  | nil =>
    obtain ⟨host, code, u2, u9, u20, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
    obtain ⟨⟨record, _, _, script, _⟩, _⟩ := rows
    have host' := host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
    have code' := code .legacySigOpCount
    rv_run code'
    rv_call leads_looseCount with q heap changes result
    rv_run code' 68
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    have total : acc + inputCount [x] = acc + sigOpCount false x.scriptSig.code.val := by
      simp only [inputCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero]
    rw [total]
    refine outputs (cell := cell) (b := a) link stack ?_ vector ?_
    · constructor
      case u9 => exact sx_sum _ _
      all_goals rv_fact
    · rv_fact
  | cons y xs ih =>
    obtain ⟨host, code, u2, u9, u20, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
    obtain ⟨⟨record, _, _, script, _⟩, rows⟩ := rows
    have host' := host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
    have code' := code .legacySigOpCount
    rv_run code'
    rv_call leads_looseCount with q heap changes result
    rv_run code' 68
    refine leads_branch (fun yes => absurd yes (more_rows (by decide) room)) fun _ => ?_
    have total : acc + inputCount (x :: y :: xs) =
        acc + sigOpCount false x.scriptSig.code.val + inputCount (y :: xs) := by
      simp only [inputCount, List.map_cons, List.sum_cons, Nat.add_assoc]
    rw [total]
    refine ih ?_ vector ?_ rows (next_room room) ?_ ?_
    · constructor
      case u9 => exact sx_sum _ _
      all_goals rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
      exact next_rows

set_option maxRecDepth 65536 in
/-- `GetLegacySigOpCount` returns the low half of the count of the
transaction at A0. -/
theorem leads_legacySigOpCount {tx : Tx} (host : Host p lib cell m)
    (code : Linked p CoreBlockRV64.image m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 304#64, 304)) (object : TxAt p (r 10) tx m) :
    Leads p lib ⟨coreRV64LegacySigOpCountBase, r, m⟩
      (Returned ⟨coreRV64LegacySigOpCountBase, r, m⟩ [(r 2 - 304#64, 304)] fun q _ =>
        q 10 = sx (word tx.legacySigOpCount)) := by
  have inputs := object.inputs
  have vector := object.outputs
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := inputs
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  have code' := code .legacySigOpCount
  rw [show tx.legacySigOpCount = 0 + inputCount tx.body.inputs.val +
    outputCount tx.body.outputs.val by rw [Nat.zero_add]; rfl]
  clear object
  generalize tx.body.inputs.val = xs at last room rows ⊢
  rv_run code' 44 68
  cases xs with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _) no
    refine outputs (cell := cell) (b := r 10) link stack ?_ vector ?_
    · constructor
      case u9 =>
        rv_fact
        decide
      all_goals rv_fact
    · rv_fact
  | cons x xs =>
    refine leads_branch (fun yes => absurd yes (some_rows (by decide) room)) fun _ => ?_
    refine inputLoop (cell := cell) (b := start) (a := r 10) link stack ?_ vector ?_ rows room ?_ ?_
    · constructor
      case u9 =>
        rv_fact
        decide
      all_goals rv_fact
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
