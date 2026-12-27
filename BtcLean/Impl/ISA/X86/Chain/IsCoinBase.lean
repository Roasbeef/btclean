import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.RV64.Chain.IsCoinBase
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The coinbase test of Core on x86-64

  `CTransaction::IsCoinBase` asks for one input that spends the null outpoint.
  The code looks for the first nonzero byte of the hash.

  Checked claims:
  * `leads_isCoinBase`: the function decides `Tx.Coinbase`.
  * `byte_zero`, `ones_four`: the tests of the code speak of the stored numbers.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (NullPoint ZeroHash TxAt null_iff coinbase_iff)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs b : Word} {m heap : Memory} {r u : Nat → Word}
  {f g : Flags}

/-- The function has returned `v`. -/
private abbrev Told (r : Nat → Word) (f : Flags) (m : Memory) (fs v : Word) : State → Prop :=
  Returned saved ⟨coreAMD64IsCoinBaseBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ => q 0 = v

/-- The frame of the function. -/
private structure Frame (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop where
  code : Linked p CoreBlockAMD64.image heap
  u4 : u 4 = r 4 - 24#64
  kept : Keeps [3, 5, 12, 13, 14, 15, 48] u r
  sg : readLE heap (r 4 - 16#64) 8 = readLE m (fs + 40#64) 8
  changes : Changes [(r 4 - 24#64, 24)] m heap

/-- The test of a byte. -/
theorem byte_zero (a : Word) : (readLE m a 1).setWidth 8 = 0#8 ↔ readLE m a 1 = 0#64 := by
  rw [readByte]
  generalize m a = x
  constructor <;> intro eq <;> bv_omega

/-- The test of the number behind the hash. -/
theorem ones_four (a : Word) :
    (readLE m a 4).setWidth 32 = 4294967295#32 ↔ readLE m a 4 = 4294967295#64 := by
  have clip := clip_four m a
  constructor
  · intro eq
    rw [← clip, eq]
    rfl
  · intro eq
    rw [eq]
    rfl

set_option maxRecDepth 65536 in
private theorem finish (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (frame : Frame p fs r m u heap) {P : Prop} [Decidable P]
    (u6 : (u 6).setWidth 32 = if P then 1#32 else 0#32) :
    Leads p lib ⟨coreAMD64IsCoinBaseBase + 42#64, u, g, heap, fs⟩
      (Told r f m fs (if P then 1#64 else 0#64)) := by
  obtain ⟨code, u4, kept, sg, changes⟩ := frame
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .isCoinBase
  x_run code'
  x_run code'
  x_return
  rw [u6]
  split <;> rfl

open Classical in
set_option maxRecDepth 65536 in
/-- A byte `n` of the hash is not zero. -/
private theorem leave (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (frame : Frame p fs r m u heap) (u2 : u 2 = b + 32#64) {n : Nat} (small : n < 32)
    (u0 : u 0 = b + BitVec.ofNat 64 n) (other : readLE m (b + BitVec.ofNat 64 n) 1 ≠ 0#64) :
    Leads p lib ⟨coreAMD64IsCoinBaseBase + 120#64, u, g, heap, fs⟩
      (Told r f m fs (if NullPoint m b then 1#64 else 0#64)) := by
  obtain ⟨code, u4, kept, sg, changes⟩ := frame
  have code' := code .isCoinBase
  x_run code' 42
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · exact absurd yes (by bv_omega)
  · refine finish host link df stack top ?_ ?_
    · constructor <;> x_fact
    · rw [ite_eq_right fun null => other (null.1 n small)]
      x_fact
      rfl

open Classical in
set_option maxRecDepth 65536 in
private theorem loop (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (shown : Shown (reads p) 8 (b, 104)) (apart : Apart (r 4 - 24#64, 24) (b, 104)) {i k : Nat}
    (count : i + k = 7) {u : Nat → Word} {g : Flags} (frame : Frame p fs r m u heap) (u1 : u 1 = b)
    (u2 : u 2 = b + 32#64)
    (u6 : u 6 = 0#64) (u0 : u 0 = b + BitVec.ofNat 64 (4 * i))
    (zeros : ∀ j < 4 * i, readLE m (b + BitVec.ofNat 64 j) 1 = 0#64) :
    Leads p lib ⟨coreAMD64IsCoinBaseBase + 115#64, u, g, heap, fs⟩
      (Told r f m fs (if NullPoint m b then 1#64 else 0#64)) := by
  have at_ (j : Nat) : b + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      b + BitVec.ofNat 64 (4 * i + j) := by rw [← BitVec.ofNat_add]
  obtain ⟨code, u4, kept, sg, changes⟩ := frame
  have code' := code .isCoinBase
  x_run code' 120
  simp only [byte_zero]
  refine leads_branch (fun zero => ?_) fun other => ?_
  · x_run code' 120
    simp only [byte_zero]
    refine leads_branch (fun one => ?_) fun other => ?_
    · x_run code' 120
      simp only [byte_zero]
      refine leads_branch (fun two => ?_) fun other => ?_
      · x_run code' 120
        simp only [byte_zero]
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
          x_run code' 115
          refine leads_branch (fun yes => ?_) fun no => ?_
          · obtain rfl : i = 7 := by bv_omega
            x_run code' 42
            refine finish host link df stack top ?_ ?_
            · constructor <;> x_fact
            · x_fact
              simp only [ones_four, NullPoint, and_iff_right (show ZeroHash m b from zeros)]
              split <;> rfl
          · have : i ≠ 7 := by rintro rfl; exact no rfl
            refine loop (i := i + 1) (k := k - 1) host link df stack top shown apart (by omega)
              ?_ ?_ ?_ ?_ ?_ zeros
            · constructor <;> x_fact
            · x_fact
            · x_fact
            · x_fact
            · x_fact
        · x_run code' 120
          refine leave host link df stack top ?_ ?_ (n := 4 * i + 3) (by omega) ?_ ?_
          · constructor <;> x_fact
          · x_fact
          · x_fact
            exact at_ 3
          · rwa [← at_]
      · x_run code' 120
        refine leave host link df stack top ?_ ?_ (n := 4 * i + 2) (by omega) ?_ ?_
        · constructor <;> x_fact
        · x_fact
        · x_fact
          exact at_ 2
        · rwa [← at_]
    · x_run code' 120
      refine leave host link df stack top ?_ ?_ (n := 4 * i + 1) (by omega) ?_ ?_
      · constructor <;> x_fact
      · x_fact
      · x_fact
        exact at_ 1
      · rwa [← at_]
  · refine leave host link df stack top ?_ ?_ (n := 4 * i) (by omega) ?_ other
    · constructor <;> x_fact
    all_goals x_fact
termination_by k

/-- The range has 104 bytes only if there is one record. -/
theorem one_record {n : Nat} (room : b.toNat + 104 * n < 2 ^ 63)
    (eq : b + BitVec.ofNat 64 (104 * n) - b = 104#64) : n = 1 := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel] at eq
  have eq := congrArg BitVec.toNat eq
  rw [toNat_small (by omega), toNat_small (by decide)] at eq
  omega

open Classical in
set_option maxRecDepth 65536 in
/-- `CTransaction::IsCoinBase` decides whether the transaction at RDI is a
coinbase. -/
theorem leads_isCoinBase {tx : Tx} (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (object : TxAt (user p) (r 7) tx m) :
    Leads p lib ⟨coreAMD64IsCoinBaseBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64IsCoinBaseBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        q 0 = if tx.Coinbase then 1#64 else 0#64) := by
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := object.inputs
  change Shown (reads p) 8 (r 7, 24) at shown
  change Fixed (writes p) (r 7, 24) at fixed
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .isCoinBase
  have coinbase := coinbase_iff tx
  have value : (if tx.Coinbase then 1#64 else 0#64) = if ∃ x, tx.body.inputs.val = [x] ∧
      x.prevout = OutPoint.null then 1#64 else 0#64 := ite_congr (propext coinbase) (fun _ => rfl)
        fun _ => rfl
  rw [value]
  clear value object coinbase
  generalize tx.body.inputs.val = xs at last room rows ⊢
  have nulls : ∀ x, xs = [x] → (NullPoint m start ↔ x.prevout = OutPoint.null) := by
    rintro x rfl
    exact null_iff rows.1
  x_run code' 42
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have one : xs.length = 1 := one_record room yes
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp one
    obtain ⟨row, _⟩ := rows
    obtain ⟨shown', fixed'⟩ := row.record
    change Shown (reads p) 8 (start, 104) at shown'
    change Fixed (writes p) (start, 104) at fixed'
    have claim : (if ∃ y, [x] = [y] ∧ y.prevout = OutPoint.null then 1#64 else 0#64) =
        if NullPoint m start then 1#64 else 0#64 :=
      ite_congr (propext (by simp only [List.cons.injEq, and_true, exists_eq_left', nulls x rfl]))
        (fun _ => rfl) fun _ => rfl
    rw [claim]
    x_run code' 115
    refine loop (i := 0) (k := 7) host link df stack top shown' (by region) rfl ?_ ?_ ?_ ?_ ?_
      fun j no => absurd no (Nat.not_lt_zero j)
    · constructor <;> x_fact
    all_goals x_fact
  · refine finish host link df stack top ?_ ?_
    · constructor <;> x_fact
    · rw [ite_eq_right (by rintro ⟨x, rfl, _⟩; exact no (by simp))]
      x_fact
      rfl

end BtcLean.Impl.ISA.X86.Chain
