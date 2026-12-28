import BtcLean.Impl.ISA.RV64.GoRipemd160.WriteFill

/-!
  # The Write method of btcd's RIPEMD-160 digest on RV64

  The method first fills the buffer if it has some bytes. Then it compresses
  the full blocks of the input and keeps the rest in the buffer.

  Checked claims:
  * `leads_write`: afterwards the digest covers the old message and the new
    bytes, and the method returns their number and no error. It changes only
    the digest, 144 bytes below the stack pointer and the slots of the
    arguments.
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice slice_congr slice_changes slice_length slice_add)
open BtcLean.Impl.ISA.Core.ShortHash (chaining_changes)
open BtcLean.Impl.ISA.GoShortDigest (Held)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word}
  {n c k : Nat} {msg : List UInt8}

set_option maxRecDepth 65536

/-- The slice moves on after the bytes that filled the buffer. -/
theorem advance (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u5 : u 5 = BitVec.ofNat 64 k) (u10 : u 10 = r 10) (u11 : u 11 = r 11)
    (u12 : u 12 = BitVec.ofNat 64 n) (u13 : u 13 = BitVec.ofNat 64 c)
    (le : k ≤ n) (whole : k = n ∨ (msg.length + k) % 64 = 0) :
    Leads p lib ⟨2842314#64, u, heap⟩ (Wrote m r n msg) := by
  have small := call.small
  have fits := call.fits
  have code := stage.prog.methods .ripemd160Write
  have ⟨_, _, _, _, _, _, _, _, _, _⟩ := stage
  rv_run code
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun h => absurd h (by omega)) fun _ => ?_
  rv_run code 86
  have rest {a : Nat} (le : k ≤ a) : BitVec.ofNat 64 a - BitVec.ofNat 64 k =
      BitVec.ofNat 64 (a - k) := by
    have := count_sub (k := 0) (a := k) (b := a) (by omega)
    rwa [Nat.sub_zero, Nat.zero_add] at this
  rw [count_mask (by omega) small, rest le, rest (by omega)]
  refine resting keep call ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ‹_›, ‹_›, ?_, ?_⟩ ?_ ?_ ?_ ?_ le whole
  all_goals try rv_fact
  intro more
  rw [ite_eq_left (by omega), BitVec.and_allOnes]

/-- The buffer has the new bytes. -/
theorem filled (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : WriteCall p m r n c msg) (now : FillStage p m r n c msg k k u heap)
    (some : 0 < msg.length % 64)
    (size : msg.length % 64 + k = 64 ∧ k ≤ n ∨ msg.length % 64 + k < 64 ∧ k = n) :
    Leads p lib ⟨2842262#64, u, heap⟩ (Wrote m r n msg) := by
  have next {u heap} := advance (k := k) (u := u) (heap := heap) keep call
  obtain ⟨link, stack, args, guard, room, digest, src, count, cap, fits, small, stream, total,
    apart, spare⟩ := call
  obtain ⟨⟨prog, u2, u27, ra, ptr, size', changes, held, used, sum⟩, u5, u6, u10, u11, u12, u13,
    bytes⟩ := now
  have code := prog.methods .ripemd160Write
  have low : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [Nat.add_zero] at used
  replace held : Held .ripemd160 heap (r 10) msg := by
    rwa [slice_none, List.append_nil] at held
  rv_run code
  refine leads_branch (fun h => ?_) fun h => ?_
  · have whole : msg.length % 64 + k = 64 ∧ k ≤ n := by bv_omega
    have chunk : Shown p.readable 1 (r 10 + 20#64, 64) :=
      ⟨Nat.mod_one _, by dsimp only; region⟩
    have block := prog.block
    rv_run code
    rv_go_call leads_block (n := 64) (c := 64) block ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide,
      by decide, ?_, ?_, ?_, ?_⟩ with q heap' moved ⟨q10, state⟩
    rv_run code 282
    have full : Held .ripemd160 heap' (r 10) (msg ++ slice m (r 11) k) := by
      refine held.full ?_ (state.trans ?_)
      · rw [slice_length]
        omega
      · rw [chaining_changes (m := heap) (qs := [(r 2 - 144#64, 144), (r 2 + 8#64, 32),
          (r 10 + 88#64, 8)]) (by region) (by region), slice_changes (m := heap)
          (qs := [(r 2 - 144#64, 144), (r 2 + 8#64, 32), (r 10 + 88#64, 8)]) (by region)
          (by region), ← bytes, show 64 * (64 / 64) = msg.length % 64 + k by omega, slice_add]
    refine next ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)
    all_goals try rv_fact
    · exact full.changes (qs := [(r 10 + 88#64, 8)]) (by region) (by region)
    · rw [show (msg.length + k) % 64 = 0 by omega]
  · have short : msg.length % 64 + k < 64 ∧ k = n := by bv_omega
    refine next ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)
    all_goals try rv_fact
    · have same : Changes [(r 10 + 88#64, 8)] heap (Btcd.RiscV.storeLE 8 heap (r 10 + 88#64)
          (BitVec.ofNat 64 (msg.length % 64) + BitVec.ofNat 64 k)) := by region
      refine held.short ?_ (chaining_changes same (by region)) (slice_changes same (by region)) ?_
      · rw [slice_length]
        exact short.1
      · rw [slice_length, slice_changes same (by region)]
        exact bytes
    · rw [← BitVec.ofNat_add, show (msg.length + k) % 64 = msg.length % 64 + k by omega]

set_option maxHeartbeats 1000000 in
-- Three paths meet, and each has many facts about ranges.
/-- The Write method adds the bytes of a slice to the digest. -/
theorem leads_write (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : WriteCall p m r n c msg) :
    Leads p lib ⟨2842032#64, r, m⟩ (Wrote m r n msg) := by
  have first {u heap} := resting (k := 0) (u := u) (heap := heap) keep call
  have fill {k u heap} (some : 0 < msg.length % 64) (size : msg.length % 64 + k = 64 ∧ k ≤ n ∨
      msg.length % 64 + k < 64 ∧ k = n) := leads_fill (lib := lib) call (by omega) (by omega)
      (fun _ _ now => filled keep call now some size) k 0 u heap (Nat.zero_add _)
  obtain ⟨link, stack, args, guard, room, digest, src, count, cap, fits, big, stream, total,
    apart, spare⟩ := call
  have code := prog.methods .ripemd160Write
  have small : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  have used : readLE m (r 10 + 88#64) 8 = BitVec.ofNat 64 (msg.length % 64) := stream.used
  have sum : readLE m (r 10 + 96#64) 8 = BitVec.ofNat 64 msg.length := stream.total
  have held : Held .ripemd160 m (r 10) (msg ++ slice m (r 11) 0) := by
    rw [slice_none, List.append_nil]
    exact stream.held
  rv_run code
  refine leads_branch (fun _ => ?_) fun no => absurd (room.small (by decide)) no
  rv_run code
  rw [toInt_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have whole : msg.length % 64 = 0 := by omega
    refine first ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ (by omega) (.inr whole)
    all_goals try rv_fact
    · exact held.changes (qs := [(r 2 - 144#64, 144), (r 2 + 8#64, 32), (r 10 + 96#64, 8)])
        (by region) (by region)
    · rw [Nat.add_zero]
    · exact (BitVec.ofNat_add ..).symm
    · exact fun _ => trivial
    · rw [Nat.sub_zero]
    · rw [Nat.sub_zero]
  · have some : 0 < msg.length % 64 := by omega
    rv_run code
    have gap : 0#64 - (BitVec.ofNat 64 (msg.length % 64) + 18446744073709551552#64) =
        BitVec.ofNat 64 (64 - msg.length % 64) := by
      clear * - small
      bv_omega
    rw [gap, toInt_small (by omega), toInt_small (by omega)]
    refine leads_branch (fun h => ?_) fun h => ?_
    · rv_run code 204
      refine fill (k := 64 - msg.length % 64) some (by omega) ⟨⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      all_goals try rv_fact
      · exact held.changes (qs := [(r 2 - 144#64, 144), (r 2 + 8#64, 32), (r 10 + 96#64, 8)])
          (by region) (by region)
      · rw [Nat.add_zero]
      · exact (BitVec.ofNat_add ..).symm
    · rv_run code 204
      refine fill (k := n) some (by omega) ⟨⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
        ?_, ?_, ?_, rfl⟩
      all_goals try rv_fact
      · exact held.changes (qs := [(r 2 - 144#64, 144), (r 2 + 8#64, 32), (r 10 + 96#64, 8)])
          (by region) (by region)
      · rw [Nat.add_zero]
      · exact (BitVec.ofNat_add ..).symm

end BtcLean.Impl.ISA.RV64.GoRipemd160
