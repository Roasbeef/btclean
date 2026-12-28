import BtcLean.Impl.ISA.X86.GoRipemd160.WriteFill
import BtcLean.Impl.ISA.X86.HashBytes

/-!
  # The Write method of btcd's RIPEMD-160 digest on x86-64

  The method first fills the buffer if it has some bytes. Then it compresses
  the full blocks of the input and keeps the rest in the buffer.

  Checked claims:
  * `leads_write`: afterwards the digest covers the old message and the new
    bytes, and the method returns their number and no error. It changes only
    the digest, 224 bytes below the stack pointer and the slots of the
    arguments.
-/

namespace BtcLean.Impl.ISA.X86.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice slice_congr slice_changes slice_length slice_add)
open BtcLean.Impl.ISA.Core.ShortHash (chaining_changes)
open BtcLean.Impl.ISA.GoShortDigest (Held)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps count_mask count_sub slice_none)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {n c k : Nat} {msg : List UInt8}

set_option maxRecDepth 65536

/-- The slice moves on after the bytes that filled the buffer. -/
theorem advance (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u1 : u 1 = BitVec.ofNat 64 k) (u0 : u 0 = r 0) (u3 : u 3 = r 3)
    (u6 : u 6 = BitVec.ofNat 64 n) (u7 : u 7 = BitVec.ofNat 64 c)
    (le : k ≤ n) (whole : k = n ∨ (msg.length + k) % 64 = 0) :
    Leads p lib ⟨7817323#64, u, g, heap, fs⟩ (Wrote m r f fs n msg) := by
  have small := call.small
  have fits := call.fits
  have code := stage.prog.methods .ripemd160Write
  have ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := stage
  x_run code
  rw [toNat_small (by omega), toNat_small (by omega), ite_eq_right (by omega)]
  x_run code 70
  have rest {a : Nat} (le : k ≤ a) : BitVec.ofNat 64 a - BitVec.ofNat 64 k =
      BitVec.ofNat 64 (a - k) := by
    have := count_sub (k := 0) (a := k) (b := a) (by omega)
    rwa [Nat.sub_zero, Nat.zero_add] at this
  rw [rest le, rest (by omega), ← BitVec.zero_sub, show 0#64 = BitVec.ofNat 64 0 from rfl,
    count_mask (by decide) (by omega)]
  refine resting keep call ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ‹_›, ?_, ?_⟩ ?_ ?_ ?_ ?_ le whole
  all_goals try x_fact
  intro more
  rw [ite_eq_left (by omega), BitVec.allOnes_and]

/-- The buffer has the new bytes. -/
theorem filled (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n c msg) (now : FillStage p m r n c msg k k u heap)
    (some : 0 < msg.length % 64)
    (size : msg.length % 64 + k = 64 ∧ k ≤ n ∨ msg.length % 64 + k < 64 ∧ k = n) :
    Leads p lib ⟨7817241#64, u, g, heap, fs⟩ (Wrote m r f fs n msg) := by
  have next {u g heap} := advance (k := k) (u := u) (f := f) (g := g) (fs := fs) (heap := heap)
    keep call
  obtain ⟨link, -, stack, top, args, guard, room, digest, src, count, cap, fits, small, stream,
    total, apart, spare⟩ := call
  obtain ⟨⟨prog, u4, kept, df, frame, ptr, size', changes, held, used, sum⟩, u1, u2, u0, u3, u6,
    u7, bytes⟩ := now
  have code := prog.methods .ripemd160Write
  have low : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [Nat.add_zero] at used
  replace held : Held .ripemd160 heap (r 0) msg := by
    rwa [slice_none, List.append_nil] at held
  x_run code
  refine leads_branch (fun h => ?_) fun h => ?_
  · have whole : msg.length % 64 + k = 64 ∧ k ≤ n := by bv_omega
    have chunk : Shown (reads p) 1 (r 0 + 20#64, 64) :=
      ⟨Nat.mod_one _, by dsimp only; region⟩
    have state : Owned (reads p) (writes p) 1 (r 0, 20) :=
      ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
    have block := prog.block
    x_run code
    x_call leads_block (n := 64) (c := 64) block ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩ with q heap' moved ⟨q0, words⟩
    x_run code 331
    have full : Held .ripemd160 heap' (r 0) (msg ++ slice m (r 3) k) := by
      refine held.full ?_ (words.trans ?_)
      · rw [slice_length]
        omega
      · rw [chaining_changes (m := heap) (qs := [(r 4 - 224#64, 224), (r 4 + 8#64, 32),
          (r 0 + 88#64, 8)]) (by region) (by region), slice_changes (m := heap)
          (qs := [(r 4 - 224#64, 224), (r 4 + 8#64, 32), (r 0 + 88#64, 8)]) (by region)
          (by region), ← bytes, show 64 * (64 / 64) = msg.length % 64 + k by omega, slice_add]
    refine next ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)
    all_goals try x_fact
    · exact full.changes (qs := [(r 0 + 88#64, 8)]) (by region) (by region)
    · rw [show (msg.length + k) % 64 = 0 by omega]
  · have short : msg.length % 64 + k < 64 ∧ k = n := by bv_omega
    refine next ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)
    all_goals try x_fact
    · have same : Changes [(r 0 + 88#64, 8)] heap (Btcd.RiscV.storeLE 8 heap (r 0 + 88#64)
          (BitVec.ofNat 64 (msg.length % 64) + BitVec.ofNat 64 k)) := by region
      refine held.short ?_ (chaining_changes same (by region)) (slice_changes same (by region)) ?_
      · rw [slice_length]
        exact short.1
      · rw [slice_length, slice_changes same (by region)]
        exact bytes
    · rw [← BitVec.ofNat_add, show (msg.length + k) % 64 = msg.length % 64 + k by omega]

/-- The Write method adds the bytes of a slice to the digest. -/
theorem leads_write (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n c msg) :
    Leads p lib ⟨7816992#64, r, f, m, fs⟩ (Wrote m r f fs n msg) := by
  have first {u g heap} := resting (k := 0) (u := u) (f := f) (g := g) (fs := fs)
    (heap := heap) keep call
  have fill {k u g heap} (some : 0 < msg.length % 64) (size : msg.length % 64 + k = 64 ∧ k ≤ n ∨
      msg.length % 64 + k < 64 ∧ k = n) := leads_fill (lib := lib) (fs := fs) call (by omega)
      (by omega) (fun _ g _ now => filled (f := f) (g := g) keep call now some size) k 0 u g heap
      (Nat.zero_add _)
  obtain ⟨link, df, stack, top, args, guard, room, digest, src, count, cap, fits, big, stream,
    total, apart, spare⟩ := call
  have code := prog.methods .ripemd160Write
  have small : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  have used : readLE m (r 0 + 88#64) 8 = BitVec.ofNat 64 (msg.length % 64) := stream.used
  have sum : readLE m (r 0 + 96#64) 8 = BitVec.ofNat 64 msg.length := stream.total
  have held : Held .ripemd160 m (r 0) (msg ++ slice m (r 3) 0) := by
    rw [slice_none, List.append_nil]
    exact stream.held
  x_run code
  rw [ite_eq_right (room.small (by decide))]
  x_run code
  rw [toInt_small (by omega)]
  refine leads_branch (fun h => ?_) fun h => ?_
  · have whole : msg.length % 64 = 0 := by omega
    refine first ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ (by omega) (.inr whole)
    all_goals try x_fact
    · exact held.changes (qs := [(r 4 - 224#64, 224), (r 4 + 8#64, 32), (r 0 + 96#64, 8)])
        (by region) (by region)
    · rw [Nat.add_zero]
    · exact (BitVec.ofNat_add ..).symm
    · exact fun _ => trivial
    · rw [Nat.sub_zero]
    · rw [Nat.sub_zero]
  · have some : 0 < msg.length % 64 := by omega
    x_run code 224
    rw [free_room some small, toInt_small (by omega), toInt_small (by omega), least]
    refine fill (k := min (64 - msg.length % 64) n) some (by omega)
      ⟨⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    all_goals try x_fact
    · exact held.changes (qs := [(r 4 - 224#64, 224), (r 4 + 8#64, 32), (r 0 + 96#64, 8)])
        (by region) (by region)
    · rw [Nat.add_zero]
    · exact (BitVec.ofNat_add ..).symm

end BtcLean.Impl.ISA.X86.GoRipemd160
