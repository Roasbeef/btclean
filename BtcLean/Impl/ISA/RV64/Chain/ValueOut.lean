import BtcLean.Consensus.BlockReward
import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64
import BtcLean.Impl.ISA.RV64.Chain.Constant

/-!
  # The total output value of a transaction in Core on RV64

  `CTransaction::GetValueOut` adds the amounts of the outputs. It throws an
  exception if an amount or a partial sum is above the maximum. A transaction
  that has passed `CheckTransaction` has no such amounts.

  Checked claims:
  * `leads_valueOut`: if the total is in range, the function returns it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {cell b : Word} {m : Memory} {r : Nat → Word}
  {acc : Nat}

/-- The sum of the amounts of the outputs. -/
def outputSum (xs : List TxOut) : Nat := (xs.map fun x => x.value.toNat).sum

/-- The constant with the maximum amount. -/
abbrev MoneyLimit (p : Permissions) (m : Memory) : Prop :=
  Constant p coreRV64MaxMoneyBase coreRV64MaxMoney m

/-- The maximum amount in the read-only data. -/
theorem MoneyLimit.read (h : MoneyLimit p m) :
    Shown p.readable 8 (9417800#64, 8) ∧ Fixed p.writable (9417800#64, 8) ∧
      readLE m 9417800#64 8 = BitVec.ofNat 64 Consensus.maxMoney :=
  Constant.word (code := coreRV64MaxMoney) h (by decide) (by decide)

/-- The limit survives changes of writable bytes. -/
theorem MoneyLimit.frozen {heap : Memory} (h : MoneyLimit p m) (keep : Frozen p m heap) :
    MoneyLimit p heap :=
  Constant.frozen h keep

/-- The function has returned the sum `n`. -/
private abbrev Summed (r : Nat → Word) (m : Memory) (n : Nat) : State → Prop :=
  Returned ⟨coreRV64GetValueOutBase, r, m⟩ [(r 2 - 128#64, 128)] fun q _ =>
    q 10 = BitVec.ofNat 64 n

/-- The frame of the function while it adds. -/
private structure Adding (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m : Memory) (acc : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  host : Host p lib cell heap
  code : Linked p CoreConnectRV64.image heap
  u2 : u 2 = r 2 - 128#64
  u10 : u 10 = BitVec.ofNat 64 acc
  u11 : u 11 = cell
  kept : Keeps [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  sg : readLE heap (r 2 - 56#64) 8 = readLE heap cell 8
  changes : Changes [(r 2 - 128#64, 128)] m heap

set_option maxRecDepth 65536 in
private theorem finish (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 128#64, 128)) {u : Nat → Word} {heap : Memory}
    (frame : Adding p lib cell r m acc u heap) :
    Leads p lib ⟨coreRV64GetValueOutBase + 66#64, u, heap⟩ (Summed r m acc) := by
  obtain ⟨host, code, u2, u10, u11, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  have code' := code .getValueOut
  rv_run code'
  rv_run code'
  rv_return

set_option maxRecDepth 65536 in
private theorem loop (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 128#64, 128)) {x : TxOut} {xs : List TxOut}
    {u : Nat → Word} {heap : Memory} (frame : Adding p lib cell r m acc u heap)
    (rows : Rows p (OutputAt p) 40 b (x :: xs) m)
    (room : b.toNat + 40 * (x :: xs).length < 2 ^ 63)
    (range : acc + outputSum (x :: xs) ≤ Consensus.maxMoney)
    (u15 : u 15 = b) (u12 : u 12 = b + BitVec.ofNat 64 (40 * (x :: xs).length))
    (u13 : u 13 = BitVec.ofNat 64 Consensus.maxMoney) :
    Leads p lib ⟨coreRV64GetValueOutBase + 46#64, u, heap⟩
      (Summed r m (acc + outputSum (x :: xs))) := by
  have max : Consensus.maxMoney = 2100000000000000 := by decide
  induction xs generalizing b x acc u heap with
  | nil =>
    have total : acc + outputSum [x] = acc + x.value.toNat + outputSum [] := by
      simp only [outputSum, List.map_cons, List.sum_cons, Nat.add_assoc]
    rw [total] at range ⊢
    obtain ⟨host, code, u2, u10, u11, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
    obtain ⟨⟨⟨shown, fixed⟩, value, _⟩, rows⟩ := rows
    have host' := host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
    have amount : x.value.toBitVec = BitVec.ofNat 64 x.value.toNat := by simp
    rw [amount] at value
    have code' := code .getValueOut
    rv_run code'
    refine leads_branch (fun yes => ?_) fun _ => ?_
    · rw [toNat_small (by omega), toNat_small (by omega)] at yes
      omega
    rv_run code'
    rw [← BitVec.ofNat_add]
    refine leads_branch (fun yes => ?_) fun _ => ?_
    · rw [toInt_small (by omega), toInt_small (by omega)] at yes
      omega
    rv_run code' 46 66
    refine leads_branch (fun _ => ?_) fun no => absurd rfl no
    rw [show outputSum [] = 0 from rfl, Nat.add_zero]
    refine finish (cell := cell) link stack ?_
    constructor <;> rv_fact
  | cons y xs ih =>
    have total : acc + outputSum (x :: y :: xs) = acc + x.value.toNat + outputSum (y :: xs) := by
      simp only [outputSum, List.map_cons, List.sum_cons, Nat.add_assoc]
    rw [total] at range ⊢
    obtain ⟨host, code, u2, u10, u11, kept, s1, s8, s9, s18, s19, s20, sg, changes⟩ := frame
    obtain ⟨⟨⟨shown, fixed⟩, value, _⟩, rows⟩ := rows
    have host' := host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
    have amount : x.value.toBitVec = BitVec.ofNat 64 x.value.toNat := by simp
    rw [amount] at value
    have code' := code .getValueOut
    rv_run code'
    refine leads_branch (fun yes => ?_) fun _ => ?_
    · rw [toNat_small (by omega), toNat_small (by omega)] at yes
      omega
    rv_run code'
    rw [← BitVec.ofNat_add]
    refine leads_branch (fun yes => ?_) fun _ => ?_
    · rw [toInt_small (by omega), toInt_small (by omega)] at yes
      omega
    rv_run code' 46 66
    refine leads_branch (fun yes => absurd yes (more_rows (by decide) room)) fun _ => ?_
    refine ih ?_ rows (next_room room) range ?_ ?_ ?_
    · constructor <;> rv_fact
    · rv_fact
    · rv_fact
      exact next_rows
    · rv_fact

set_option maxRecDepth 65536 in
/-- `GetValueOut` returns the total amount of the outputs of the transaction
at A0 if it is at most the maximum. -/
theorem leads_valueOut {tx : Tx} (host : Host p lib cell m)
    (code : Linked p CoreConnectRV64.image m) (limit : MoneyLimit p m)
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 8 (r 2 - 128#64, 128))
    (object : TxAt p (r 10) tx m) (range : tx.valueOut ≤ Consensus.maxMoney) :
    Leads p lib ⟨coreRV64GetValueOutBase, r, m⟩
      (Returned ⟨coreRV64GetValueOutBase, r, m⟩ [(r 2 - 128#64, 128)] fun q _ =>
        q 10 = BitVec.ofNat 64 tx.valueOut) := by
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := object.outputs
  obtain ⟨moneyShown, moneyFixed, money⟩ := limit.read
  simp only [BitVec.add_assoc, addLiterals] at last
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  have code' := code .getValueOut
  rw [show tx.valueOut = 0 + outputSum tx.body.outputs.val by rw [Nat.zero_add]; rfl] at range ⊢
  clear object
  generalize tx.body.outputs.val = xs at last room rows range ⊢
  have rows' := fun _ : Unit => rows
  rv_run code' 46 66
  cases xs with
  | nil =>
    refine leads_branch (fun _ => ?_) fun no => absurd (BitVec.add_zero _).symm no
    rw [show 0 + outputSum [] = 0 from rfl]
    refine finish (cell := cell) link stack ?_
    constructor <;> rv_fact
  | cons x xs =>
    refine leads_branch (fun yes => absurd yes.symm (some_rows (by decide) room)) fun _ => ?_
    rv_run code' 46
    refine loop (cell := cell) (b := start) link stack ?_ (rows' ()) room range ?_ ?_ ?_
    · constructor <;> rv_fact
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
