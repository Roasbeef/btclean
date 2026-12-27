import BtcLean.Impl.ISA.GoDigest
import BtcLean.Impl.ISA.RV64.GoSha256.Program
import BtcLean.Impl.ISA.RV64.GoSha256.WriteCall
import BtcLean.Impl.ISA.RV64.WideCounts

/-!
  # The states of the Write method of btcd's SHA-256 digest on RV64

  Checked claims:
  * the state between two steps does not depend on the scratch registers
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice slice_congr slice_changes slice_length slice_add
  chaining_changes)
open BtcLean.Impl.ISA.GoDigest (Held)
open Wide

/-- The state after `k` of the new bytes. -/
structure WriteStage (p : Permissions) (m : Memory) (r : Nat → Word) (n : Nat) (msg : List UInt8)
    (k : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer after the entry. -/
  top : u 2 = r 2 - 88#64
  /-- The goroutine. -/
  routine : u 27 = r 27
  /-- The saved return address. -/
  link : readLE heap (r 2 - 88#64) 8 = r 1
  /-- The saved digest. -/
  ptr : readLE heap (r 2 + 8#64) 8 = r 10
  /-- The saved number of bytes. -/
  size : readLE heap (r 2 + 24#64) 8 = BitVec.ofNat 64 n
  /-- The memory that differs. -/
  changes : Changes (writes r) m heap
  /-- The digest covers these bytes. -/
  held : Held heap (r 10) (msg ++ slice m (r 11) k)
  /-- The count of the bytes in the buffer. -/
  used : readLE heap (r 10 + 96#64) 8 = BitVec.ofNat 64 ((msg.length + k) % 64)
  /-- The count of all bytes is final. -/
  total : readLE heap (r 10 + 104#64) 8 = BitVec.ofNat 64 (msg.length + n)
  /-- The digest is one of SHA-256. -/
  variant : readLE heap (r 10 + 112#64) 1 = 0

/-- The state after the return. -/
abbrev Wrote (m : Memory) (r : Nat → Word) (n : Nat) (msg : List UInt8) : State → Prop :=
  GoReturned ⟨4139960#64, r, m⟩ (writes r) fun q heap =>
    q 10 = BitVec.ofNat 64 n ∧ q 11 = 0 ∧ q 12 = 0 ∧
      ShaStream.At heap (r 10) (msg ++ slice m (r 11) n)

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u v : Nat → Word}
  {n c k : Nat} {msg : List UInt8}

/-- The state after changes of the scratch registers. -/
theorem WriteStage.regs (stage : WriteStage p m r n msg k u heap) (top : v 2 = u 2)
    (routine : v 27 = u 27) : WriteStage p m r n msg k v heap :=
  { stage with
    top := top.trans stage.top
    routine := routine.trans stage.routine }

set_option maxRecDepth 65536

/-- The end of the function. -/
theorem closing (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg n u heap)
    (u8 : u 8 = BitVec.ofNat 64 n) :
    Leads p lib ⟨4140236#64, u, heap⟩ (Wrote m r n msg) := by
  obtain ⟨link, stack, args, guard, room, digest, src, count, cap, fits, small, stream, total,
    apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, size, changes, held, used, sum, variant⟩ := stage
  have code := prog.methods .sha256Write
  rv_run code
  rv_go_return
  refine ⟨trivial, rfl, rfl, held.stream ?_ ?_ ?_ variant⟩ <;>
    rw [List.length_append, slice_length]
  · omega
  · exact used
  · exact sum

/-- The bytes after the last full block go to the buffer. -/
theorem keeping (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u8 : u 8 = BitVec.ofNat 64 n) (u10 : u 10 = r 10)
    (u11 : k < n → u 11 = r 11 + BitVec.ofNat 64 k) (u12 : u 12 = BitVec.ofNat 64 (n - k))
    (u6 : u 6 = 64#64) (le : k ≤ n) (few : n - k < 64)
    (whole : k = n ∨ (msg.length + k) % 64 = 0) :
    Leads p lib ⟨4140200#64, u, heap⟩ (Wrote m r n msg) := by
  have fin {u heap} := closing (lib := lib) (u := u) (heap := heap) call
  obtain ⟨link, stack, args, guard, room, digest, src, count, cap, fits, small, stream, total,
    apart, spare⟩ := call
  have now := stage
  obtain ⟨prog, u2, u27, ra, ptr, size, changes, held, used, sum, variant⟩ := stage
  have code := prog.methods .sha256Write
  rv_run code
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left] at u12 few ⊢
  refine leads_branch (fun h => ?_) fun h => ?_
  · obtain rfl : j = 0 := by bv_omega
    exact fin now u8
  · have some : 0 < j := by bv_omega
    replace u11 := u11 (by omega)
    rv_run code
    refine leads_branch (fun _ => ?_) fun no => absurd ?_ no
    · rv_run code
      refine leads_branch (fun same => ?_) fun _ => ?_
      · exact absurd same (apart_ne (i := j) (j := j) (by region) some some)
      · have dst : Owned p.readable p.writable 1 (r 10 + 32#64, j) :=
          ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
        have src' : Shown p.readable 1 (r 11 + BitVec.ofNat 64 k, j) :=
          ⟨Nat.mod_one _, by dsimp only; region⟩
        have low : j < 2 ^ 63 := by omega
        rv_run code
        rv_go_call leads_copy (n := j) (small := low) with q heap' moved bytes
        have input : slice heap' (r 10 + 32#64) j = slice m (r 11 + BitVec.ofNat 64 k) j :=
          (slice_congr bytes).trans (slice_changes (qs := writes r) (by region) (by region))
        rv_run code 276
        have whole := whole.resolve_left (by omega)
        refine fin ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
        all_goals try rv_fact
        · rw [slice_add, ← List.append_assoc]
          have len : (msg ++ slice m (r 11) k).length % 64 = 0 := by
            rw [List.length_append, slice_length]
            exact whole
          refine held.short ?_ (chaining_changes (qs := [(r 10 + 32#64, 88), (r 2 - 160#64, 160)])
            ?_ ?_) ?_ ?_
          · rw [len, slice_length]
            omega
          · region
          · region
          · rw [len]
            rfl
          · rw [len, slice_length, BitVec.add_zero]
            exact (slice_changes (qs := [(r 10 + 96#64, 8)]) (by region) (by region)).trans input
        · congr 1
          omega
    · rw [toInt_small (by omega)]
      omega

end BtcLean.Impl.ISA.RV64.GoSha256
