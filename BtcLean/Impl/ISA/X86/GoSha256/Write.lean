import BtcLean.Impl.ISA.X86.GoSha256.WriteChunks

/-!
  # The Write method of btcd's SHA-256 digest on x86-64

  The method first fills the buffer if it has some bytes. Then it compresses
  the full blocks of the input and keeps the rest in the buffer.

  Checked claims:
  * `leads_write`: afterwards the digest covers the old message and the new
    bytes, and the method returns their number and no error. It changes only
    the digest, 480 bytes below the stack pointer and the slots of the
    arguments.
-/

namespace BtcLean.Impl.ISA.X86.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice slice_congr slice_changes slice_length slice_add
  chaining_changes)
open BtcLean.Impl.ISA.GoDigest (Held)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps apart_ne count_mask count_sub full_blocks slice_none)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {n c k : Nat} {msg : List UInt8}

/-- The buffer has some free bytes. -/
theorem free_mask {w : Nat} (small : w < 64) :
    (BitVec.ofNat 64 w + 18446744073709551552#64).sshiftRight 63 = BitVec.allOnes 64 := by
  rw [show 18446744073709551552#64 = -BitVec.ofNat 64 64 from rfl, ← BitVec.sub_eq_add_neg,
    count_mask (by omega) (by decide), ite_eq_left small]

/-- The number of free bytes in the buffer. -/
theorem free_room {w : Nat} (some : 0 < w) (small : w < 64) :
    -(BitVec.ofNat 64 w + 18446744073709551552#64) = BitVec.ofNat 64 (64 - w) := by
  bv_omega

/-- The smaller one of two numbers. -/
theorem least {a b : Nat} : (if (a : Int) < b then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
    BitVec.ofNat 64 (min a b) := by
  split
  · rw [Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega)]

set_option maxRecDepth 65536

/-- The method after the first bytes. -/
theorem continuing (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u1 : u 1 = BitVec.ofNat 64 n) (u0 : u 0 = r 0)
    (u3 : k < n → u 3 = r 3 + BitVec.ofNat 64 k) (u2 : u 2 = BitVec.ofNat 64 (n - k))
    (u7 : u 7 = BitVec.ofNat 64 (c - k)) (le : k ≤ n)
    (whole : k = n ∨ (msg.length + k) % 64 = 0) :
    Leads p lib ⟨9497654#64, u, g, heap, fs⟩ (Wrote m r f fs n msg) := by
  have small := call.small
  have fits := call.fits
  have df := stage.df
  have code := stage.prog.methods .sha256Write
  x_run code
  rw [toInt_small (by omega)]
  refine leads_branch (fun few => ?_) fun more => ?_
  · exact keeping keep call (stage.regs (by x_fact) (by x_fact) (by x_fact)) u1 u0 u3 u2 le
      (by omega) whole
  · x_run code 408
    rw [full_blocks (by omega)]
    exact leads_chunks keep call ((n - k) / 64) k _ _ heap
      (stage.regs (by x_fact) (by x_fact) (by x_fact)) (by x_fact) (by x_fact)
      (by simpa only [↓readPut] using u3 (by omega)) (by x_fact) (by x_fact)
      (whole.resolve_left (by omega)) (by omega) (by omega) (by omega)

/-- The slice moves on after the bytes that filled the buffer. -/
theorem advance (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u1 : u 1 = BitVec.ofNat 64 n) (u0 : u 0 = r 0) (u3 : u 3 = r 3)
    (u6 : u 6 = BitVec.ofNat 64 k) (u7 : u 7 = BitVec.ofNat 64 c)
    (le : k ≤ n) (whole : k = n ∨ (msg.length + k) % 64 = 0) :
    Leads p lib ⟨9497624#64, u, g, heap, fs⟩ (Wrote m r f fs n msg) := by
  have small := call.small
  have fits := call.fits
  have df := stage.df
  have code := stage.prog.methods .sha256Write
  x_run code 246
  have rest {a : Nat} (le : k ≤ a) : BitVec.ofNat 64 a - BitVec.ofNat 64 k =
      BitVec.ofNat 64 (a - k) := by
    have := count_sub (k := 0) (a := k) (b := a) (by omega)
    rwa [Nat.sub_zero, Nat.zero_add] at this
  rw [rest le, rest (by omega), ← BitVec.zero_sub, show 0#64 = BitVec.ofNat 64 0 from rfl,
    count_mask (by decide) (by omega)]
  refine continuing keep call (stage.regs (by x_fact) (by x_fact) (by x_fact)) (by x_fact)
    (by x_fact) ?_ (by x_fact) (by x_fact) le whole
  intro more
  simp only [↓readPut]
  rw [ite_eq_left (by omega), BitVec.allOnes_and]

/-- The bytes that fill the buffer are in place. -/
theorem filled (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg 0 u heap)
    (u1 : u 1 = BitVec.ofNat 64 n) (u0 : u 0 = r 0) (u3 : u 3 = r 3)
    (u6 : u 6 = BitVec.ofNat 64 k) (u7 : u 7 = BitVec.ofNat 64 c)
    (s3 : readLE heap (r 4 + 16#64) 8 = r 3)
    (s6 : readLE heap (r 4 - 40#64) 8 = BitVec.ofNat 64 k)
    (s7 : readLE heap (r 4 + 32#64) 8 = BitVec.ofNat 64 c) (some : 0 < msg.length % 64)
    (size : msg.length % 64 + k = 64 ∧ k ≤ n ∨ msg.length % 64 + k < 64 ∧ k = n)
    (new : slice heap (r 0 + 32#64 + BitVec.ofNat 64 (msg.length % 64)) k = slice m (r 3) k) :
    Leads p lib ⟨9497556#64, u, g, heap, fs⟩ (Wrote m r f fs n msg) := by
  have next {u g heap} := advance (k := k) (u := u) (f := f) (g := g) (fs := fs) (heap := heap)
    keep call
  obtain ⟨link, -, stack, top, args, guard, room, digest, src, count, cap, fits, big, stream,
    total, apart, spare⟩ := call
  obtain ⟨prog, u4, kept, df, frame, ptr, size', changes, held, used, sum, variant⟩ := stage
  have code := prog.methods .sha256Write
  have small : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [Nat.add_zero] at used
  replace held : Held heap (r 0) msg := by
    rwa [slice_none, List.append_nil] at held
  x_run code
  refine leads_branch (fun h => ?_) fun h => ?_
  · have whole : msg.length % 64 + k = 64 ∧ k ≤ n := by bv_omega
    have chunk : Shown (reads p) 1 (r 0 + 32#64, 64 * 1) :=
      ⟨Nat.mod_one _, by dsimp only; region⟩
    have state : Owned (reads p) (writes p) 1 (r 0, 32) :=
      ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
    x_run code
    x_call leads_compress (n := 1) (c := 64) (fits := by omega) (small := by omega) ‹_›
      (keep := keep) with q heap' moved words
    x_run code 216
    have full : Held heap' (r 0) (msg ++ slice m (r 3) k) := by
      refine held.full ?_ (words.trans ?_)
      · rw [slice_length]
        omega
      · rw [chaining_changes (m := heap) (qs := [(r 4 - 480#64, 480), (r 0 + 96#64, 8)])
          (by region) (by region), slice_changes (m := heap)
          (qs := [(r 4 - 480#64, 480), (r 0 + 96#64, 8)]) (by region) (by region), ← new,
          show 64 * 1 = msg.length % 64 + k by omega, slice_add]
    refine next ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_
      (by omega) (by omega)
    all_goals try x_fact
    · exact full.changes (qs := [(r 0 + 96#64, 8)]) (by region) (by region)
    · rw [show (msg.length + k) % 64 = 0 by omega]
  · have short : msg.length % 64 + k < 64 ∧ k = n := by bv_omega
    refine next ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_
      (by omega) (by omega)
    all_goals try x_fact
    · have same : Changes [(r 0 + 96#64, 8)] heap (Btcd.RiscV.storeLE 8 heap (r 0 + 96#64)
          (BitVec.ofNat 64 (msg.length % 64) + BitVec.ofNat 64 k)) := by region
      refine held.short ?_ (chaining_changes same (by region)) (slice_changes same (by region)) ?_
      · rw [slice_length]
        exact short.1
      · rw [slice_length, slice_changes same (by region)]
        exact new
    · rw [← BitVec.ofNat_add, show (msg.length + k) % 64 = msg.length % 64 + k by omega]

/-- The bytes that fill the buffer are copied. -/
theorem filling (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg 0 u heap)
    (u1 : u 1 = BitVec.ofNat 64 n) (u0 : u 0 = r 0) (u3 : u 3 = r 3)
    (u6 : u 6 = BitVec.ofNat 64 k) (u7 : u 7 = BitVec.ofNat 64 c)
    (u2 : u 2 = r 0 + (32#64 + BitVec.ofNat 64 (msg.length % 64)))
    (s3 : readLE heap (r 4 + 16#64) 8 = r 3)
    (s7 : readLE heap (r 4 + 32#64) 8 = BitVec.ofNat 64 c) (some : 0 < msg.length % 64)
    (size : msg.length % 64 + k = 64 ∧ k ≤ n ∨ msg.length % 64 + k < 64 ∧ k = n) :
    Leads p lib ⟨9497510#64, u, g, heap, fs⟩ (Wrote m r f fs n msg) := by
  have next {u g heap} := filled (k := k) (u := u) (f := f) (g := g) (fs := fs) (heap := heap)
    keep call
  obtain ⟨link, -, stack, top, args, guard, room, digest, src, count, cap, fits, big, stream,
    total, apart, spare⟩ := call
  obtain ⟨prog, u4, kept, df, frame, ptr, size', changes, held, used, sum, variant⟩ := stage
  have code := prog.methods .sha256Write
  have small : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  x_run code
  refine leads_branch (fun same => ?_) fun _ => ?_
  · obtain rfl : k = 0 := by
      by_contra no
      exact apart_ne (i := k) (j := k) (by region) (by omega) (by omega) same
    refine next ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ some
      size (slice_none.trans slice_none.symm)
    all_goals try x_fact
    exact held.changes (qs := [(r 4 - 480#64, 480), (r 4 + 8#64, 32)]) (by region) (by region)
  · have dst : Owned (reads p) (writes p) 1
        (r 0 + (32#64 + BitVec.ofNat 64 (msg.length % 64)), k) :=
      ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
    have src' : Shown (reads p) 1 (r 3, k) := ⟨Nat.mod_one _, by dsimp only; region⟩
    have move := prog.move
    x_run code
    x_call GoMove.leads_move (n := k) (few := by omega) with q heap' moved bytes
    x_run code 148
    refine next ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ some
      size ?_
    all_goals try x_fact
    · rw [slice_none, List.append_nil] at held ⊢
      have same : Changes [(r 4 - 480#64, 480), (r 4 + 8#64, 32),
        (r 0 + (32#64 + BitVec.ofNat 64 (msg.length % 64)), k)] heap heap' := by region
      exact held.behind same (by region) (by region)
    · exact (slice_congr bytes).trans (slice_changes (qs := written r) (by region) (by region))

/-- The Write method adds the bytes of a slice to the digest. -/
theorem leads_write (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n c msg) :
    Leads p lib ⟨9497408#64, r, f, m, fs⟩ (Wrote m r f fs n msg) := by
  have first {u g heap} := continuing (k := 0) (u := u) (f := f) (g := g) (fs := fs)
    (heap := heap) keep call
  have fill {k u g heap} := filling (k := k) (u := u) (f := f) (g := g) (fs := fs)
    (heap := heap) keep call
  obtain ⟨link, df, stack, top, args, guard, room, digest, src, count, cap, fits, big, stream,
    total, apart, spare⟩ := call
  have code := prog.methods .sha256Write
  have small : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  have used : readLE m (r 0 + 96#64) 8 = BitVec.ofNat 64 (msg.length % 64) := by
    rw [← Sha256.pending_length]
    exact stream.used
  have sum : readLE m (r 0 + 104#64) 8 = BitVec.ofNat 64 msg.length := stream.total
  have variant : readLE m (r 0 + 112#64) 1 = 0 := GoDigest.byte_zero.mpr stream.variant
  have held : Held m (r 0) (msg ++ slice m (r 3) 0) := by
    rw [slice_none, List.append_nil]
    exact .of stream
  x_run code
  rw [ite_eq_right (room.small (by decide))]
  x_run code
  rw [toInt_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have whole : msg.length % 64 = 0 := by omega
    x_run code 246
    refine first ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_
      (by omega) (.inr whole)
    all_goals try x_fact
    · exact held.changes (qs := [(r 4 - 480#64, 480), (r 4 + 8#64, 32), (r 0 + 104#64, 8)])
        (by region) (by region)
    · rw [Nat.add_zero]
    · rw [BitVec.ofNat_add]
    · exact fun _ => trivial
    · rw [Nat.sub_zero]
    · rw [Nat.sub_zero]
  · have some : 0 < msg.length % 64 := by omega
    x_run code
    rw [toNat_small (by omega), ite_eq_right (by omega)]
    x_run code 102
    rw [free_mask small, free_room some small, toInt_small (by omega), toInt_small (by omega),
      least, BitVec.allOnes_and]
    refine fill (k := min n (64 - msg.length % 64))
      ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ some (by omega)
    all_goals try x_fact
    · exact held.changes (qs := [(r 4 - 480#64, 480), (r 4 + 8#64, 32), (r 0 + 104#64, 8)])
        (by region) (by region)
    · rw [Nat.add_zero]
    · rw [BitVec.ofNat_add]
    · rw [BitVec.add_comm 32#64]

end BtcLean.Impl.ISA.X86.GoSha256
