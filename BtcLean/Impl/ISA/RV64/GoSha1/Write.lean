import BtcLean.Impl.ISA.RV64.GoSha1.WriteStage

/-!
  # The Write method of btcd's SHA-1 digest on RV64

  The method first fills the buffer if it has some bytes. Then it compresses
  the full blocks of the input and keeps the rest in the buffer.

  Checked claims:
  * `leads_write`: afterwards the digest covers the old message and the new
    bytes, and the method returns their number and no error. It changes only
    the digest, 160 bytes below the stack pointer and the slots of the
    arguments.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice slice_congr slice_changes slice_length slice_add
  )
open BtcLean.Impl.ISA.Core.ShortHash (chaining_changes)
open BtcLean.Impl.ISA.GoShortDigest (Held)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word}
  {n c k : Nat} {msg : List UInt8}

set_option maxRecDepth 65536

/-- The method after the first bytes. -/
theorem continuing (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u8 : u 8 = BitVec.ofNat 64 n) (u10 : u 10 = r 10)
    (u11 : k < n → u 11 = r 11 + BitVec.ofNat 64 k) (u12 : u 12 = BitVec.ofNat 64 (n - k))
    (u13 : u 13 = BitVec.ofNat 64 (c - k)) (u7 : u 7 = 64#64) (le : k ≤ n)
    (whole : k = n ∨ (msg.length + k) % 64 = 0) :
    Leads p lib ⟨1360314#64, u, heap⟩ (Wrote m r n msg) := by
  have small := call.small
  have fits := call.fits
  have code := stage.prog.methods .sha1Write
  rv_run code
  rw [toInt_small (by omega)]
  refine leads_branch (fun few => ?_) fun more => ?_
  · exact keeping keep call (stage.regs (by rv_fact) (by rv_fact)) u8 u10 u11 u12 u7 le (by omega)
      whole
  · have few := Nat.mod_lt (n - k) (show 0 < 64 by decide)
    have split := Nat.div_add_mod (n - k) 64
    have full := full_blocks (a := n - k) (by omega)
    generalize (n - k) / 64 = b at split full
    generalize (n - k) % 64 = j at split few
    have some : 0 < b := by omega
    replace u11 := u11 (by omega)
    replace whole := whole.resolve_left (by omega)
    have fin {k u heap} := keeping (k := k) (u := u) (heap := heap) keep call
    obtain ⟨link, stack, args, guard, room, digest, src, count, cap, fits, big, stream, total,
      apart, spare⟩ := call
    obtain ⟨prog, u2, u27, ra, ptr, size, changes, held, used, sum⟩ := stage
    have sign := count_mask (a := 64 * b) (b := c - k) (by omega) (by omega)
    have next : (BitVec.ofNat 64 (n - k) &&&
        ((BitVec.ofNat 64 (n - k) &&& 18446744073709551552#64) -
          BitVec.ofNat 64 (c - k)).sshiftRight 63 &&& 18446744073709551552#64) =
            if 64 * b < c - k then BitVec.ofNat 64 (64 * b) else 0#64 := by
      rw [full, sign]
      split
      · rw [BitVec.and_allOnes, full]
      · rw [BitVec.and_zero, BitVec.zero_and]
    have chunk : Shown p.readable 1 (r 11 + BitVec.ofNat 64 k, 64 * b) :=
      ⟨Nat.mod_one _, by dsimp only; region⟩
    have block := prog.block
    rv_run code
    rv_go_call leads_block (n := b) (c := c - k) block ⟨?_, ?_, ?_, ?_, ?_, full, ?_, by omega,
      by omega, ?_, ?_, ?_, ?_⟩ with q heap' moved state
    rv_run code 334
    simp only [full]
    have done : Held .sha1 heap' (r 10) (msg ++ slice m (r 11) (k + 64 * b)) := by
      rw [slice_add, ← List.append_assoc]
      have len : (msg ++ slice m (r 11) k).length % 64 = 0 := by
        rw [List.length_append, slice_length]
        exact whole
      refine held.full ?_ (state.trans ?_)
      · rw [List.length_append, slice_length, slice_length]
        omega
      · rw [len, chaining_changes (m := heap) (qs := [(r 2 - 160#64, 160)]) (by region)
          (by region), slice_changes (m := m) (qs := writes r) (by region) (by region)]
        rfl
    refine fin (k := k + 64 * b) ⟨prog, ?_, ?_, ?_, ?_, ?_, ?_, done, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_
      (by omega) (by omega) (by omega)
    all_goals try rv_fact
    · rw [show (msg.length + (k + 64 * b)) % 64 = (msg.length + k) % 64 by omega]
    · intro rest
      rw [full] at next
      rw [next, ite_eq_left (by omega), ← BitVec.ofNat_add]
    · exact count_sub (by omega)

/-- The slice moves on after the bytes that filled the buffer. -/
theorem advance (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u8 : u 8 = BitVec.ofNat 64 n) (u10 : u 10 = r 10) (u9 : u 9 = r 11)
    (u6 : u 6 = BitVec.ofNat 64 k) (u7 : u 7 = 64#64)
    (s13 : readLE heap (r 2 + 32#64) 8 = BitVec.ofNat 64 c)
    (le : k ≤ n) (whole : k = n ∨ (msg.length + k) % 64 = 0) :
    Leads p lib ⟨1360274#64, u, heap⟩ (Wrote m r n msg) := by
  have small := call.small
  have fits := call.fits
  have code := stage.prog.methods .sha1Write
  have u2 := stage.top
  have args := call.args
  rv_run code 266
  have rest {a : Nat} (le : k ≤ a) : BitVec.ofNat 64 a - BitVec.ofNat 64 k =
      BitVec.ofNat 64 (a - k) := by
    have := count_sub (k := 0) (a := k) (b := a) (by omega)
    rwa [Nat.sub_zero, Nat.zero_add] at this
  rw [count_mask (by omega) small, rest le, rest (by omega)]
  refine continuing keep call (stage.regs (by rv_fact) (by rv_fact)) (by rv_fact) (by rv_fact)
    ?_ (by rv_fact) (by rv_fact) (by rv_fact) le whole
  intro more
  simp only [↓readPut]
  rw [ite_eq_left (by omega), BitVec.and_allOnes]

/-- The bytes that fill the buffer are in place. -/
theorem filled (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg 0 u heap)
    (u8 : u 8 = BitVec.ofNat 64 n) (u10 : u 10 = r 10) (u9 : u 9 = r 11)
    (u6 : u 6 = BitVec.ofNat 64 k) (u7 : u 7 = 64#64)
    (u11 : u 11 = r 10 + 20#64) (s11 : readLE heap (r 2 + 16#64) 8 = r 11)
    (s12 : readLE heap (r 2 - 40#64) 8 = BitVec.ofNat 64 k)
    (s13 : readLE heap (r 2 + 32#64) 8 = BitVec.ofNat 64 c) (some : 0 < msg.length % 64)
    (size : msg.length % 64 + k = 64 ∧ k ≤ n ∨ msg.length % 64 + k < 64 ∧ k = n)
    (new : slice heap (r 10 + 20#64 + BitVec.ofNat 64 (msg.length % 64)) k = slice m (r 11) k) :
    Leads p lib ⟨1360230#64, u, heap⟩ (Wrote m r n msg) := by
  have next {u heap} := advance (k := k) (u := u) (heap := heap) keep call
  obtain ⟨link, stack, args, guard, room, digest, src, count, cap, fits, big, stream, total,
    apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, size', changes, held, used, sum⟩ := stage
  have code := prog.methods .sha1Write
  have small : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [Nat.add_zero] at used
  replace held : Held .sha1 heap (r 10) msg := by
    rwa [slice_none, List.append_nil] at held
  rv_run code
  refine leads_branch (fun h => ?_) fun h => ?_
  · have whole : msg.length % 64 + k = 64 ∧ k ≤ n := by bv_omega
    have chunk : Shown p.readable 1 (r 10 + 20#64, 64 * 1) :=
      ⟨Nat.mod_one _, by dsimp only; region⟩
    have block := prog.block
    rv_run code
    rv_go_call leads_block (n := 1) (c := 64) block ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide,
      by decide, ?_, ?_, ?_, ?_⟩ with q heap' moved state
    rv_run code 226
    have full : Held .sha1 heap' (r 10) (msg ++ slice m (r 11) k) := by
      refine held.full ?_ (state.trans ?_)
      · rw [slice_length]
        omega
      · rw [chaining_changes (m := heap) (qs := [(r 2 - 160#64, 160), (r 10 + 88#64, 8)])
          (by region) (by region), slice_changes (m := heap)
          (qs := [(r 2 - 160#64, 160), (r 10 + 88#64, 8)]) (by region) (by region), ← new,
          show 64 * 1 = msg.length % 64 + k by omega, slice_add]
    refine next ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_
      (by omega) (by omega)
    all_goals try rv_fact
    · exact full.changes (qs := [(r 10 + 88#64, 8)]) (by region) (by region)
    · rw [show (msg.length + k) % 64 = 0 by omega]
  · have short : msg.length % 64 + k < 64 ∧ k = n := by bv_omega
    refine next ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_
      (by omega) (by omega)
    all_goals try rv_fact
    · have same : Changes [(r 10 + 88#64, 8)] heap (Btcd.RiscV.storeLE 8 heap (r 10 + 88#64)
          (BitVec.ofNat 64 (msg.length % 64) + BitVec.ofNat 64 k)) := by region
      refine held.short ?_ (chaining_changes same (by region)) (slice_changes same (by region)) ?_
      · rw [slice_length]
        exact short.1
      · rw [slice_length, slice_changes same (by region)]
        exact new
    · rw [← BitVec.ofNat_add, show (msg.length + k) % 64 = msg.length % 64 + k by omega]

set_option maxHeartbeats 1000000 in
-- Three paths meet, and each has many facts about ranges.
/-- The bytes that fill the buffer are copied. -/
theorem filling (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg 0 u heap)
    (u8 : u 8 = BitVec.ofNat 64 n) (u10 : u 10 = r 10) (s11 : readLE heap (r 2 + 16#64) 8 = r 11)
    (u6 : u 6 = BitVec.ofNat 64 k) (u7 : u 7 = 64#64)
    (s13 : readLE heap (r 2 + 32#64) 8 = BitVec.ofNat 64 c)
    (u11 : u 11 = r 10 + 20#64)
    (u5 : u 5 = r 10 + (20#64 + BitVec.ofNat 64 (msg.length % 64))) (some : 0 < msg.length % 64)
    (size : msg.length % 64 + k = 64 ∧ k ≤ n ∨ msg.length % 64 + k < 64 ∧ k = n) :
    Leads p lib ⟨1360196#64, u, heap⟩ (Wrote m r n msg) := by
  have next {u heap} := filled (k := k) (u := u) (heap := heap) keep call
  obtain ⟨link, stack, args, guard, room, digest, src, count, cap, fits, big, stream, total,
    apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, size', changes, held, used, sum⟩ := stage
  have code := prog.methods .sha1Write
  have small : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  rv_run code
  refine leads_branch (fun same => ?_) fun _ => ?_
  · obtain rfl : k = 0 := by
      by_contra no
      exact apart_ne (i := k) (j := k) (by region) (by omega) (by omega) same
    refine next ⟨prog, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ some
      size (slice_none.trans slice_none.symm)
    all_goals try rv_fact
    exact held.changes (qs := [(r 2 - 160#64, 160), (r 2 + 8#64, 32)]) (by region) (by region)
  · have dst : Owned p.readable p.writable 1
        (r 10 + (20#64 + BitVec.ofNat 64 (msg.length % 64)), k) :=
      ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
    have src' : Shown p.readable 1 (r 11, k) := ⟨Nat.mod_one _, by dsimp only; region⟩
    have low : k < 2 ^ 63 := by omega
    rv_run code
    rv_go_call GoMove.leads_move (n := k) (code := prog.move) (small := low)
      with q heap' moved bytes
    rv_run code 182
    refine next ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ some
      size ?_
    all_goals try rv_fact
    · rw [slice_none, List.append_nil] at held ⊢
      have same : Changes [(r 2 - 160#64, 160), (r 2 + 8#64, 32),
        (r 10 + (20#64 + BitVec.ofNat 64 (msg.length % 64)), k)] heap heap' := by region
      exact held.behind same (by region) (by region)
    · exact (slice_congr bytes).trans (slice_changes (qs := writes r) (by region) (by region))

set_option maxHeartbeats 1000000 in
-- Three paths meet, and each has many facts about ranges.
/-- The Write method adds the bytes of a slice to the digest. -/
theorem leads_write (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : WriteCall p m r n c msg) :
    Leads p lib ⟨1360048#64, r, m⟩ (Wrote m r n msg) := by
  have first {u heap} := continuing (k := 0) (u := u) (heap := heap) keep call
  have fill {k u heap} := filling (k := k) (u := u) (heap := heap) keep call
  obtain ⟨link, stack, args, guard, room, digest, src, count, cap, fits, big, stream, total,
    apart, spare⟩ := call
  have code := prog.methods .sha1Write
  have small : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  have used : readLE m (r 10 + 88#64) 8 = BitVec.ofNat 64 (msg.length % 64) := by
    exact stream.used
  have sum : readLE m (r 10 + 96#64) 8 = BitVec.ofNat 64 msg.length := stream.total
  have held : Held .sha1 m (r 10) (msg ++ slice m (r 11) 0) := by
    rw [slice_none, List.append_nil]
    exact stream.held
  have flag : Shown p.readable 1 (11188723#64, 1) := prog.flag
  have off : readLE m 11188723#64 1 = 0#64 := prog.off
  have one : Apart (r 2 - 160#64, 160) (11188723#64, 1) :=
    apart_fixed prog.flagFixed stack.write .refl .refl
  have two : Apart (r 2 + 8#64, 32) (11188723#64, 1) :=
    apart_fixed prog.flagFixed args.write .refl .refl
  rv_run code
  refine leads_branch (fun _ => ?_) fun no => absurd (room.small (by decide)) no
  rv_run code
  rv_run code 76
  have standard := prog.methods .sigStandard
  rv_run standard
  rv_run code 82
  rw [toInt_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have whole : msg.length % 64 = 0 := by omega
    rv_run code 266
    refine first ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_
      (by omega) (.inr whole)
    all_goals try rv_fact
    · exact held.changes (qs := [(r 2 - 160#64, 160), (r 2 + 8#64, 32), (r 10 + 96#64, 8)])
        (by region) (by region)
    · rw [Nat.add_zero]
    · rw [BitVec.ofNat_add]
    · exact fun _ => trivial
    · rw [Nat.sub_zero]
    · rw [Nat.sub_zero]
  · have some : 0 < msg.length % 64 := by omega
    rv_run code
    refine leads_branch (fun h => ?_) fun _ => ?_
    · rw [toNat_small (by omega)] at h
      omega
    rv_run code
    have ones : (BitVec.ofNat 64 (msg.length % 64) + 18446744073709551552#64).sshiftRight 63 =
        BitVec.allOnes 64 := by
      rw [show 18446744073709551552#64 = -BitVec.ofNat 64 64 from rfl, ← BitVec.sub_eq_add_neg,
        count_mask (by omega) (by decide), ite_eq_left small]
    have gap : 0#64 - (BitVec.ofNat 64 (msg.length % 64) + 18446744073709551552#64) =
        BitVec.ofNat 64 (64 - msg.length % 64) := by
      clear * - small
      bv_omega
    simp only [ones, gap, BitVec.and_allOnes]
    rw [toInt_small (by omega), toInt_small (by omega)]
    refine leads_branch (fun h => ?_) fun h => ?_
    · rv_run code 148
      refine fill (k := 64 - msg.length % 64) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ some (by omega)
      all_goals try rv_fact
      · exact held.changes (qs := [(r 2 - 160#64, 160), (r 2 + 8#64, 32), (r 10 + 96#64, 8)])
          (by region) (by region)
      · rw [Nat.add_zero]
      · rw [BitVec.ofNat_add]
      rw [BitVec.add_comm, BitVec.add_assoc]
    · rv_run code 148
      refine fill (k := n) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ some (by omega)
      all_goals try rv_fact
      · exact held.changes (qs := [(r 2 - 160#64, 160), (r 2 + 8#64, 32), (r 10 + 96#64, 8)])
          (by region) (by region)
      · rw [Nat.add_zero]
      · rw [BitVec.ofNat_add]
      rw [BitVec.add_comm, BitVec.add_assoc]

end BtcLean.Impl.ISA.RV64.GoSha1
