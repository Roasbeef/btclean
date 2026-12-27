import BtcLean.Impl.ISA.RV64.Chain.LegacySigOps
import BtcLean.Impl.ISA.X86.Chain.SigOps

/-!
  # The legacy signature-operation count of a transaction in Core on x86-64

  `GetLegacySigOpCount` adds the inaccurate counts of all input and output
  scripts in 32 bits.

  Checked claims:
  * `leads_legacySigOpCount`: the function returns the low 32 bits of the
    specified count.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (InputAt OutputAt Rows TxAt VectorAt inputCount outputCount
  more_rows next_room next_rows some_rows)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (zx)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {fs a b : Word} {m heap : Memory} {r u : Nat → Word}
  {f g : Flags} {acc : Nat}

/-- The frame of the function while it counts. The registers `u` and the
memory `heap` are the current ones, and `r` and `m` those of the entry. -/
private structure Counting (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory) (acc : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  code : Linked p CoreBlockAMD64.image heap
  u4 : u 4 = r 4 - 56#64
  u5 : u 5 = zx (word acc)
  kept : Keeps [14, 15] u r
  df : Forward u
  s13 : readLE heap (r 4 - 8#64) 8 = r 13
  s12 : readLE heap (r 4 - 16#64) 8 = r 12
  s5 : readLE heap (r 4 - 24#64) 8 = r 5
  s3 : readLE heap (r 4 - 32#64) 8 = r 3
  sg : readLE heap (r 4 - 48#64) 8 = readLE m (fs + 40#64) 8
  changes : Changes [(r 4 - 232#64, 232)] m heap

/-- What the caller provides. -/
private structure Called (p : Permissions) (r : Nat → Word) (m : Memory) : Prop where
  link : Canonical (readLE m (r 4) 8)
  stack : Owned (reads p) (writes p) 16 (r 4 - 232#64, 232)
  top : Shown (reads p) 8 (r 4, 8)

/-- The function has returned the low half of `n`. -/
private abbrev Counted (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (n : Nat) :
    State → Prop :=
  Returned saved ⟨coreAMD64LegacySigOpCountBase, r, f, m, fs⟩ [(r 4 - 232#64, 232)] fun q _ =>
    q 0 = zx (word n)

/-- A sum of 32 bits. -/
theorem zx_sum (n k : Nat) :
    ((word n).setWidth 32 + (word k).setWidth 32).setWidth 64 = zx (word (n + k)) := by
  unfold zx word
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
private theorem finish (host : Host p lib fs) (site : Called p r m)
    (frame : Counting p fs r m acc u heap) :
    Leads p lib ⟨coreAMD64LegacySigOpCountBase + 110#64, u, g, heap, fs⟩
      (Counted r f m fs acc) := by
  obtain ⟨code, u4, u5, kept, df, s13, s12, s5, s3, sg, changes⟩ := frame
  obtain ⟨link, stack, top⟩ := site
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .legacySigOpCount
  x_run code'
  x_run code'
  x_return

set_option maxRecDepth 65536 in
private theorem outputLoop (host : Host p lib fs) (site : Called p r m) {x : TxOut}
    {xs : List TxOut} {acc : Nat} {b : Word} {u : Nat → Word} {g : Flags} {heap : Memory}
    (frame : Counting p fs r m acc u heap)
    (rows : Rows (user p) (OutputAt (user p)) 40 b (x :: xs) heap)
    (room : b.toNat + 40 * (x :: xs).length < 2 ^ 63) (u3 : u 3 = b)
    (u12 : u 12 = b + BitVec.ofNat 64 (40 * (x :: xs).length)) :
    Leads p lib ⟨coreAMD64LegacySigOpCountBase + 88#64, u, g, heap, fs⟩
      (Counted r f m fs (acc + outputCount (x :: xs))) := by
  obtain ⟨code, u4, u5, kept, df, s13, s12, s5, s3, sg, changes⟩ := frame
  have ⟨link, stack, top⟩ := site
  obtain ⟨⟨record, _, script⟩, rows⟩ := rows
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .legacySigOpCount
  x_run code'
  x_call leads_looseCount host code with q heap changes result
  x_run code' 88 110
  cases xs with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    have total : acc + outputCount [x] = acc + sigOpCount false x.scriptPubKey.code.val := by
      simp only [outputCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero]
    rw [total]
    refine finish host site ?_
    constructor
    case u5 =>
      x_fact
      exact zx_sum _ _
    all_goals x_fact
  | cons y xs =>
    refine leads_branch (fun yes => absurd yes (more_rows (by decide) room)) fun _ => ?_
    have total : acc + outputCount (x :: y :: xs) =
        acc + sigOpCount false x.scriptPubKey.code.val + outputCount (y :: xs) := by
      simp only [outputCount, List.map_cons, List.sum_cons, Nat.add_assoc]
    rw [total]
    refine outputLoop host site ?_ rows (next_room room) ?_ ?_
    · constructor
      case u5 =>
        x_fact
        exact zx_sum _ _
      all_goals x_fact
    · x_fact
    · x_fact
      exact next_rows
termination_by xs.length

set_option maxRecDepth 65536 in
/-- The second half of the function, with R12 at the transaction. -/
private theorem outputs (host : Host p lib fs) (site : Called p r m) {xs : List TxOut}
    (frame : Counting p fs r m acc u heap)
    (vector : VectorAt (user p) (OutputAt (user p)) 40 (b + 24#64) xs heap) (u12 : u 12 = b) :
    Leads p lib ⟨coreAMD64LegacySigOpCountBase + 70#64, u, g, heap, fs⟩
      (Counted r f m fs (acc + outputCount xs)) := by
  obtain ⟨code, u4, u5, kept, df, s13, s12, s5, s3, sg, changes⟩ := frame
  have ⟨link, stack, top⟩ := site
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := vector
  change Shown (reads p) 8 (b + 24#64, 24) at shown
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .legacySigOpCount
  x_run code' 88 110
  cases xs with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _) no
    rw [show acc + outputCount [] = acc from rfl]
    refine finish host site ?_
    constructor <;> x_fact
  | cons x xs =>
    refine leads_branch (fun yes => absurd yes (some_rows (by decide) room)) fun _ => ?_
    x_run code' 88
    refine outputLoop (b := start) host site ?_ rows room ?_ ?_
    · constructor <;> x_fact
    all_goals x_fact

set_option maxRecDepth 65536 in
private theorem inputLoop (host : Host p lib fs) (site : Called p r m) {x : TxIn}
    {xs : List TxIn} {ys : List TxOut} {acc : Nat} {b : Word} {u : Nat → Word} {g : Flags}
    {heap : Memory} (frame : Counting p fs r m acc u heap)
    (vector : VectorAt (user p) (OutputAt (user p)) 40 (a + 24#64) ys heap) (u12 : u 12 = a)
    (rows : Rows (user p) (InputAt (user p)) 104 b (x :: xs) heap)
    (room : b.toNat + 104 * (x :: xs).length < 2 ^ 63) (u3 : u 3 = b)
    (u13 : u 13 = b + BitVec.ofNat 64 (104 * (x :: xs).length)) :
    Leads p lib ⟨coreAMD64LegacySigOpCountBase + 48#64, u, g, heap, fs⟩
      (Counted r f m fs (acc + inputCount (x :: xs) + outputCount ys)) := by
  obtain ⟨code, u4, u5, kept, df, s13, s12, s5, s3, sg, changes⟩ := frame
  have ⟨link, stack, top⟩ := site
  obtain ⟨⟨record, _, _, script, _⟩, rows⟩ := rows
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .legacySigOpCount
  x_run code'
  x_call leads_looseCount host code with q heap changes result
  x_run code' 48 70
  cases xs with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    have total : acc + inputCount [x] = acc + sigOpCount false x.scriptSig.code.val := by
      simp only [inputCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero]
    rw [total]
    refine outputs host site ?_ vector ?_
    · constructor
      case u5 =>
        x_fact
        exact zx_sum _ _
      all_goals x_fact
    · x_fact
  | cons y xs =>
    refine leads_branch (fun yes => absurd yes (more_rows (by decide) room)) fun _ => ?_
    have total : acc + inputCount (x :: y :: xs) =
        acc + sigOpCount false x.scriptSig.code.val + inputCount (y :: xs) := by
      simp only [inputCount, List.map_cons, List.sum_cons, Nat.add_assoc]
    rw [total]
    refine inputLoop host site ?_ vector ?_ rows (next_room room) ?_ ?_
    · constructor
      case u5 =>
        x_fact
        exact zx_sum _ _
      all_goals x_fact
    · x_fact
    · x_fact
    · x_fact
      exact next_rows
termination_by xs.length

set_option maxRecDepth 65536 in
/-- `GetLegacySigOpCount` returns the low half of the count of the
transaction at RDI. -/
theorem leads_legacySigOpCount {tx : Tx} (host : Host p lib fs)
    (code : Linked p CoreBlockAMD64.image m) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 232#64, 232)) (top : Shown (reads p) 8 (r 4, 8))
    (object : TxAt (user p) (r 7) tx m) :
    Leads p lib ⟨coreAMD64LegacySigOpCountBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64LegacySigOpCountBase, r, f, m, fs⟩ [(r 4 - 232#64, 232)]
        fun q _ => q 0 = zx (word tx.legacySigOpCount)) := by
  have inputs := object.inputs
  have vector := object.outputs
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := inputs
  change Shown (reads p) 8 (r 7, 24) at shown
  change Fixed (writes p) (r 7, 24) at fixed
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .legacySigOpCount
  rw [show tx.legacySigOpCount = 0 + inputCount tx.body.inputs.val +
    outputCount tx.body.outputs.val by rw [Nat.zero_add]; rfl]
  clear object
  generalize tx.body.inputs.val = xs at last room rows ⊢
  x_run code' 48 70
  cases xs with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _) no
    refine outputs (b := r 7) host ⟨link, stack, top⟩ ?_ vector ?_
    · constructor
      case u5 =>
        x_fact
        rfl
      all_goals x_fact
    · x_fact
  | cons x xs =>
    refine leads_branch (fun yes => absurd yes (some_rows (by decide) room)) fun _ => ?_
    x_run code' 48
    refine inputLoop (b := start) (a := r 7) host ⟨link, stack, top⟩ ?_ vector ?_ rows room ?_ ?_
    · constructor
      case u5 =>
        x_fact
        rfl
      all_goals x_fact
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
