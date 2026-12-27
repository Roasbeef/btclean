import BtcLean.Impl.ISA.BlockImages.CoreConnectAMD64
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.ValueOut
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
# The total output value of a transaction in Core on x86-64

`CTransaction::GetValueOut` adds the amounts of the outputs. It throws an exception if an
amount or a partial sum is above the maximum. A transaction that has passed
`CheckTransaction` has no such amounts.

Checked claims:

* `leads_valueOut`: if the total is in range, the function returns it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (OutputAt Rows TxAt more_rows next_room next_rows outputSum
  some_rows)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs b : Word} {m heap : Memory} {r u : Nat → Word}
  {f g : Flags} {acc : Nat}

/-- The function has returned the sum `n`. -/
private abbrev Summed (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (n : Nat) :
    State → Prop :=
  Returned saved ⟨coreAMD64GetValueOutBase, r, f, m, fs⟩ [(r 4 - 136#64, 136)] fun q _ =>
    q 0 = BitVec.ofNat 64 n

/-- The frame of the function while it adds. -/
private structure Adding (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory)
    (acc : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  code : Linked p CoreConnectAMD64.image heap
  u4 : u 4 = r 4 - 136#64
  u2 : u 2 = BitVec.ofNat 64 acc
  kept : Keeps [14, 15] u r
  df : Forward u
  s13 : readLE heap (r 4 - 8#64) 8 = r 13
  s12 : readLE heap (r 4 - 16#64) 8 = r 12
  s5 : readLE heap (r 4 - 24#64) 8 = r 5
  s3 : readLE heap (r 4 - 32#64) 8 = r 3
  sg : readLE heap (r 4 - 48#64) 8 = readLE heap (fs + 40#64) 8
  changes : Changes [(r 4 - 136#64, 136)] m heap

set_option maxRecDepth 65536 in
private theorem finish (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 136#64, 136)) (top : Shown (reads p) 8 (r 4, 8))
    (frame : Adding p fs r m acc u heap) :
    Leads p lib ⟨coreAMD64GetValueOutBase + 89#64, u, g, heap, fs⟩ (Summed r f m fs acc) := by
  obtain ⟨code, u4, u2, kept, df, s13, s12, s5, s3, sg, changes⟩ := frame
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getValueOut
  x_run code'
  x_run code'
  x_return

set_option maxRecDepth 65536 in
private theorem loop (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 136#64, 136)) (top : Shown (reads p) 8 (r 4, 8))
    {x : TxOut} {xs : List TxOut} {acc : Nat} {b : Word} {u : Nat → Word} {g : Flags}
    (frame : Adding p fs r m acc u heap)
    (rows : Rows (user p) (OutputAt (user p)) 40 b (x :: xs) heap)
    (room : b.toNat + 40 * (x :: xs).length < 2 ^ 63)
    (range : acc + outputSum (x :: xs) ≤ Consensus.maxMoney) (u0 : u 0 = b)
    (u7 : u 7 = b + BitVec.ofNat 64 (40 * (x :: xs).length)) (u6 : u 6 = 2100000000000000#64) :
    Leads p lib ⟨coreAMD64GetValueOutBase + 56#64, u, g, heap, fs⟩
      (Summed r f m fs (acc + outputSum (x :: xs))) := by
  have max : Consensus.maxMoney = 2100000000000000 := by decide
  have total : acc + outputSum (x :: xs) = acc + x.value.toNat + outputSum xs := by
    simp only [outputSum, List.map_cons, List.sum_cons, Nat.add_assoc]
  rw [total] at range ⊢
  obtain ⟨code, u4, u2, kept, df, s13, s12, s5, s3, sg, changes⟩ := frame
  obtain ⟨⟨record, value, _⟩, rows⟩ := rows
  obtain ⟨shown, fixed⟩ := record.user
  have amount : x.value.toBitVec = BitVec.ofNat 64 x.value.toNat := by simp
  rw [amount] at value
  replace changes := fun _ : Unit => changes
  have code' := code .getValueOut
  x_run code'
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · rw [toNat_small (by omega)] at yes
    omega
  x_run code'
  rw [← BitVec.ofNat_add]
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · rw [toInt_small (by omega)] at yes
    omega
  x_run code' 56 89
  cases xs with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    rw [show outputSum [] = 0 from rfl, Nat.add_zero]
    refine finish host link stack top ?_
    constructor
    case changes => exact changes ()
    all_goals x_fact
  | cons y xs =>
    refine leads_branch (fun yes => absurd yes (more_rows (by decide) room)) fun _ => ?_
    refine loop host link stack top ?_ rows (next_room room) range ?_ ?_ ?_
    · constructor
      case changes => exact changes ()
      all_goals x_fact
    · x_fact
    · x_fact
      exact next_rows
    · x_fact
termination_by xs.length

set_option maxRecDepth 65536 in
/-- `GetValueOut` returns the total amount of the outputs of the transaction at RDI if it is
at most the maximum. -/
theorem leads_valueOut {tx : Tx} (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 136#64, 136)) (top : Shown (reads p) 8 (r 4, 8))
    (object : TxAt (user p) (r 7) tx m) (range : tx.valueOut ≤ Consensus.maxMoney) :
    Leads p lib ⟨coreAMD64GetValueOutBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64GetValueOutBase, r, f, m, fs⟩ [(r 4 - 136#64, 136)] fun q _ =>
        q 0 = BitVec.ofNat 64 tx.valueOut) := by
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := object.outputs
  change Shown (reads p) 8 (r 7 + 24#64, 24) at shown
  change Fixed (writes p) (r 7 + 24#64, 24) at fixed
  simp only [BitVec.add_assoc, addLiterals] at last
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .getValueOut
  rw [show tx.valueOut = 0 + outputSum tx.body.outputs.val by rw [Nat.zero_add]; rfl] at range ⊢
  clear object
  generalize tx.body.outputs.val = xs at last room rows range ⊢
  x_run code' 89 56
  cases xs with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _).symm no
    rw [show 0 + outputSum [] = 0 from rfl]
    refine finish host link stack top ?_
    constructor <;> x_fact
  | cons x xs =>
    refine leads_branch (fun yes => absurd yes.symm (some_rows (by decide) room)) fun _ => ?_
    x_run code' 56
    refine loop (b := start) host link stack top ?_ rows room range ?_ ?_ ?_
    · constructor <;> x_fact
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
