import BtcLean.Impl.ISA.RV64.Chain.Objects
import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Consensus.CoinbaseStateless

/-!
  # The coinbase test of Core on RV64

  `CTransaction::IsCoinBase` asks for one input that spends the null outpoint.
  The code looks for the first nonzero byte of the hash.

  Checked claims:
  * `leads_isCoinBase`: the function decides `Tx.Coinbase`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE readByte)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {cell b : Word} {m : Memory} {r : Nat → Word}

/-- The function has returned `v`. -/
private abbrev Told (r : Nat → Word) (m : Memory) (v : Word) : State → Prop :=
  Returned ⟨coreRV64IsCoinBaseBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ => q 10 = v

/-- The frame of the function. -/
private structure Frame (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  host : Host p lib cell heap
  code : Linked p CoreBlockRV64.image heap
  u2 : u 2 = r 2 - 32#64
  u12 : u 12 = cell
  kept : Keeps [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  sg : readLE heap (r 2 - 24#64) 8 = readLE heap cell 8
  changes : Changes [(r 2 - 32#64, 32)] m heap

set_option maxRecDepth 65536 in
private theorem finish (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 32#64, 32)) {u : Nat → Word} {heap : Memory}
    (frame : Frame p lib cell r m u heap) {v : Word} (u10 : u 10 = v) :
    Leads p lib ⟨coreRV64IsCoinBaseBase + 32#64, u, heap⟩ (Told r m v) := by
  obtain ⟨host, code, u2, u12, kept, s1, sg, changes⟩ := frame
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host
  have code' := code .isCoinBase
  rv_run code'
  rv_run code'
  rv_return

/-- All 32 bytes are zero and the number behind them has all bits set. -/
def NullAt (m : Memory) (b : Word) : Prop :=
  (∀ i < 32, readLE m (b + BitVec.ofNat 64 i) 1 = 0#64) ∧ readLE m (b + 32#64) 4 = 4294967295#64

open Classical in
/-- The last instructions compare the number behind the hash. -/
private theorem flag (zeros : ∀ i < 32, readLE m (b + BitVec.ofNat 64 i) 1 = 0#64) :
    (if (((readLE m (b + 32#64) 4).setWidth 32).signExtend 64 + 1#64).toNat < 1 then 1#64
      else 0#64) = if NullAt m b then 1#64 else 0#64 := by
  have clip := clip_four m (b + 32#64)
  have same : (((readLE m (b + 32#64) 4).setWidth 32).signExtend 64 + 1#64).toNat < 1 ↔
      NullAt m b := by
    rw [NullAt, and_iff_right zeros]
    generalize readLE m (b + 32#64) 4 = v at clip ⊢
    rw [Nat.lt_one_iff, show (0 : Nat) = (0#64).toNat from rfl, BitVec.toNat_inj]
    constructor <;> intro eq <;> bv_decide
  simp only [same]

open Classical in
set_option maxRecDepth 65536 in
/-- A byte `n` of the hash is not zero. -/
private theorem leave (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 32#64, 32)) {u : Nat → Word} {heap : Memory}
    (frame : Frame p lib cell r m u heap) (u13 : u 13 = b + 32#64) {n : Nat} (small : n < 32)
    (u15 : u 15 = b + BitVec.ofNat 64 n) (other : readLE m (b + BitVec.ofNat 64 n) 1 ≠ 0#64) :
    Leads p lib ⟨coreRV64IsCoinBaseBase + 86#64, u, heap⟩
      (Told r m (if NullAt m b then 1#64 else 0#64)) := by
  obtain ⟨host, code, u2, u12, kept, s1, sg, changes⟩ := frame
  have code' := code .isCoinBase
  rw [ite_eq_right fun null => other (null.1 n small)]
  rv_run code' 32
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · exact absurd yes (by bv_omega)
  · refine finish (cell := cell) link stack ?_ ?_
    · constructor <;> rv_fact
    · rv_fact

open Classical in
set_option maxRecDepth 65536 in
private theorem loop (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 32#64, 32)) (shown : Shown p.readable 8 (b, 104))
    (fixed : Fixed p.writable (b, 104)) {i k : Nat} (count : i + k = 7) {u : Nat → Word}
    {heap : Memory} (frame : Frame p lib cell r m u heap) (u11 : u 11 = b)
    (u13 : u 13 = b + 32#64) (u15 : u 15 = b + BitVec.ofNat 64 (4 * i))
    (zeros : ∀ j < 4 * i, readLE m (b + BitVec.ofNat 64 j) 1 = 0#64) :
    Leads p lib ⟨coreRV64IsCoinBaseBase + 80#64, u, heap⟩
      (Told r m (if NullAt m b then 1#64 else 0#64)) := by
  have at_ (j : Nat) : b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      b + BitVec.ofNat 64 (4 * i + j) := by rw [← BitVec.ofNat_add]
  obtain ⟨host, code, u2, u12, kept, s1, sg, changes⟩ := frame
  have code' := code .isCoinBase
  rv_run code' 86
  refine leads_branch (fun zero => ?_) fun other => ?_
  · rv_run code' 86
    refine leads_branch (fun one => ?_) fun other => ?_
    · rv_run code' 86
      refine leads_branch (fun two => ?_) fun other => ?_
      · rv_run code' 86
        refine leads_branch (fun three => ?_) fun other => ?_
        · have zeros : ∀ j < 4 * i + 4, readLE m (b + BitVec.ofNat 64 j) 1 = 0#64 := by
            intro j lt
            have : j < 4 * i ∨ j = 4 * i ∨ j = 4 * i + 1 ∨ j = 4 * i + 2 ∨ j = 4 * i + 3 := by omega
            rcases this with low | rfl | rfl | rfl | rfl
            · exact zeros j low
            · exact zero
            · rwa [← at_]
            · rwa [← at_]
            · rwa [← at_]
          rv_run code' 80
          refine leads_branch (fun yes => ?_) fun no => ?_
          · obtain rfl : i = 7 := by bv_omega
            rv_run code' 32
            refine finish (cell := cell) link stack ?_ ?_
            · constructor <;> rv_fact
            · rv_fact
              exact flag zeros
          · have : i ≠ 7 := by rintro rfl; exact no rfl
            refine loop (i := i + 1) (k := k - 1) link stack shown fixed (by omega) ?_ ?_ ?_ ?_
              zeros
            · constructor <;> rv_fact
            · rv_fact
            · rv_fact
            · rv_fact
        · rv_run code' 86
          refine leave (cell := cell) link stack ?_ ?_ (n := 4 * i + 3) (by omega) ?_ ?_
          · constructor <;> rv_fact
          · rv_fact
          · rv_fact
            exact at_ 3
          · rwa [← at_]
      · rv_run code' 86
        refine leave (cell := cell) link stack ?_ ?_ (n := 4 * i + 2) (by omega) ?_ ?_
        · constructor <;> rv_fact
        · rv_fact
        · rv_fact
          exact at_ 2
        · rwa [← at_]
    · rv_run code' 86
      refine leave (cell := cell) link stack ?_ ?_ (n := 4 * i + 1) (by omega) ?_ ?_
      · constructor <;> rv_fact
      · rv_fact
      · rv_fact
        exact at_ 1
      · rwa [← at_]
  · refine leave (cell := cell) link stack ?_ ?_ (n := 4 * i) (by omega) ?_ other
    · constructor <;> rv_fact
    all_goals rv_fact
termination_by k

private theorem zero_bytes : (0 : Hash256).bytes = List.replicate 32 0 := by decide

/-- The record spends the null outpoint exactly when its bytes are those of `NullAt`. -/
theorem null_iff {x : TxIn} (h : InputAt p b x m) :
    NullAt m b ↔ x.prevout = OutPoint.null := by
  have size := x.prevout.txid.length_val
  have byte (i : Nat) (lt : i < x.prevout.txid.1.length) :
      readLE m (b + BitVec.ofNat 64 i) 1 = x.prevout.txid.1[i].toBitVec.setWidth 64 := by
    rw [readByte]
    exact congrArg (BitVec.setWidth 64) (h.txid i lt)
  have hash : (∀ i < 32, readLE m (b + BitVec.ofNat 64 i) 1 = 0#64) ↔ x.prevout.txid = 0 := by
    rw [← Subtype.val_inj, show (0 : Hash256).1 = List.replicate 32 0 from zero_bytes,
      List.eq_replicate_iff, and_iff_right size]
    constructor
    · intro all y mem
      obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
      have eq := (byte i lt).symm.trans (all i (size ▸ lt))
      rw [← UInt8.toBitVec_inj]
      generalize x.prevout.txid.1[i] = y at eq ⊢
      revert eq
      generalize y.toBitVec = z
      intro eq
      change z = 0#8
      bv_decide
    · intro all i lt
      rw [byte i (lt_of_lt_of_eq lt size.symm), all _ (List.getElem_mem _)]
      rfl
  have number : readLE m (b + 32#64) 4 = 4294967295#64 ↔ x.prevout.vout = 0xffffffff := by
    rw [h.vout, ← UInt32.toBitVec_inj]
    generalize x.prevout.vout.toBitVec = z
    change _ ↔ z = 4294967295#32
    constructor <;> intro eq <;> bv_decide
  rw [NullAt, hash, number, OutPoint.null]
  constructor
  · rintro ⟨one, two⟩
    rw [← one, ← two]
  · intro eq
    rw [eq]
    exact ⟨rfl, rfl⟩

/-- The end is one record behind the start only if there is one record. -/
theorem one_row {n : Nat} (room : b.toNat + 104 * n < 2 ^ 63)
    (eq : b + (BitVec.ofNat 64 (104 * n) + 18446744073709551512#64) = b) : n = 1 := by
  have eq : BitVec.ofNat 64 (104 * n) = 104#64 := by
    generalize BitVec.ofNat 64 (104 * n) = x at eq
    bv_decide
  have eq := congrArg BitVec.toNat eq
  rw [toNat_small (by omega), toNat_small (by decide)] at eq
  omega

open Classical in
set_option maxRecDepth 65536 in
/-- `CTransaction::IsCoinBase` decides whether the transaction at A0 is a
coinbase. -/
theorem leads_isCoinBase {tx : Tx} (host : Host p lib cell m)
    (code : Linked p CoreBlockRV64.image m) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 32#64, 32)) (object : TxAt p (r 10) tx m) :
    Leads p lib ⟨coreRV64IsCoinBaseBase, r, m⟩
      (Returned ⟨coreRV64IsCoinBaseBase, r, m⟩ [(r 2 - 32#64, 32)] fun q _ =>
        q 10 = if tx.Coinbase then 1#64 else 0#64) := by
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := object.inputs
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  have code' := code .isCoinBase
  have coinbase : tx.Coinbase ↔ ∃ x, tx.body.inputs.val = [x] ∧ x.prevout = OutPoint.null := by
    unfold Tx.Coinbase
    split
    · rename_i x eq
      simp [eq]
    · rename_i no
      simp only [false_iff, not_exists, not_and]
      exact fun x eq => absurd eq (no x)
  have value : (if tx.Coinbase then 1#64 else 0#64) = if ∃ x, tx.body.inputs.val = [x] ∧
      x.prevout = OutPoint.null then 1#64 else 0#64 := ite_congr (propext coinbase) (fun _ => rfl)
        fun _ => rfl
  rw [value]
  clear value object coinbase
  generalize tx.body.inputs.val = xs at last room rows ⊢
  have nulls : ∀ x, xs = [x] → (NullAt m start ↔ x.prevout = OutPoint.null) := by
    rintro x rfl
    exact null_iff rows.1
  rv_run code' 32
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have one : xs.length = 1 := one_row room yes
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp one
    obtain ⟨row, _⟩ := rows
    obtain ⟨shown', fixed'⟩ := row.record
    have claim : (if ∃ y, [x] = [y] ∧ y.prevout = OutPoint.null then 1#64 else 0#64) =
        if NullAt m start then 1#64 else 0#64 :=
      ite_congr (propext (by simp only [List.cons.injEq, and_true, exists_eq_left', nulls x rfl]))
        (fun _ => rfl) fun _ => rfl
    rw [claim]
    rv_run code' 80
    refine loop (cell := cell) (i := 0) (k := 7) link stack shown' fixed' rfl ?_ ?_ ?_ ?_
      fun j no => absurd no (Nat.not_lt_zero j)
    · constructor <;> rv_fact
    all_goals rv_fact
  · rw [ite_eq_right (by rintro ⟨x, rfl, _⟩; exact no (by simp))]
    refine finish (cell := cell) link stack ?_ ?_
    · constructor <;> rv_fact
    · rv_fact

end BtcLean.Impl.ISA.RV64.Chain
