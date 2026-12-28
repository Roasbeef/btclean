import BtcLean.Impl.ISA.GoDigest
import BtcLean.Impl.ISA.RV64.WideCounts
import BtcLean.Impl.ISA.X86.GoSha256.WriteCall

/-!
  # The states of the Write method of btcd's SHA-256 digest on x86-64

  Checked claims:
  * `closing`, `keeping`: the end of the method keeps the last bytes in the
    buffer of the digest and returns.
-/

namespace BtcLean.Impl.ISA.X86.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice slice_congr slice_changes slice_length slice_add
  chaining_changes)
open BtcLean.Impl.ISA.GoDigest (Held)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps apart_ne)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The state after `k` of the new bytes. -/
structure WriteStage (p : Permissions) (m : Memory) (r : Nat → Word) (n : Nat) (msg : List UInt8)
    (k : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer after the entry. -/
  top : u 4 = r 4 - 80#64
  /-- The kept registers without the frame pointer. -/
  kept : Keeps [14, 46, 47] u r
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The saved frame pointer. -/
  frame : readLE heap (r 4 - 8#64) 8 = r 5
  /-- The saved digest. -/
  ptr : readLE heap (r 4 + 8#64) 8 = r 0
  /-- The saved number of bytes. -/
  size : readLE heap (r 4 + 24#64) 8 = BitVec.ofNat 64 n
  /-- The memory that differs. -/
  changes : Changes (written r) m heap
  /-- The digest covers these bytes. -/
  held : Held heap (r 0) (msg ++ slice m (r 3) k)
  /-- The count of the bytes in the buffer. -/
  used : readLE heap (r 0 + 96#64) 8 = BitVec.ofNat 64 ((msg.length + k) % 64)
  /-- The count of all bytes is final. -/
  total : readLE heap (r 0 + 104#64) 8 = BitVec.ofNat 64 (msg.length + n)
  /-- The digest is one of SHA-256. -/
  variant : readLE heap (r 0 + 112#64) 1 = 0

/-- The state after the return. -/
abbrev Wrote (m : Memory) (r : Nat → Word) (f : Flags) (fs : Word) (n : Nat) (msg : List UInt8) :
    State → Prop :=
  Returned savedGo ⟨9547456#64, r, f, m, fs⟩ (written r) fun q heap =>
    q 0 = BitVec.ofNat 64 n ∧ q 3 = 0 ∧ q 1 = 0 ∧
      ShaStream.At heap (r 0) (msg ++ slice m (r 3) n)

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u v : Nat → Word} {f g : Flags}
  {fs : Word} {n c k : Nat} {msg : List UInt8}

/-- The state after changes of the scratch registers. -/
theorem WriteStage.regs (stage : WriteStage p m r n msg k u heap) (top : v 4 = u 4)
    (kept : Keeps [14, 46, 47] v u) (df : Forward v) : WriteStage p m r n msg k v heap :=
  { stage with
    top := top.trans stage.top
    kept := fun j mem => (kept j mem).trans (stage.kept j mem)
    df := df }

set_option maxRecDepth 65536

/-- The end of the function. -/
theorem closing (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg n u heap)
    (u1 : u 1 = BitVec.ofNat 64 n) :
    Leads p lib ⟨9547784#64, u, g, heap, fs⟩ (Wrote m r f fs n msg) := by
  obtain ⟨link, -, stack, top, args, guard, room, digest, src, count, cap, fits, small, stream,
    total, apart, spare⟩ := call
  obtain ⟨prog, u4, kept, df, frame, ptr, size, changes, held, used, sum, variant⟩ := stage
  have code := prog.methods .sha256Write
  x_run code
  x_return
  refine ⟨trivial, rfl, rfl, held.stream ?_ ?_ ?_ variant⟩ <;>
    rw [List.length_append, slice_length]
  · omega
  · exact used
  · exact sum

/-- The bytes after the last full block go to the buffer. -/
theorem keeping (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u1 : u 1 = BitVec.ofNat 64 n) (u0 : u 0 = r 0)
    (u3 : k < n → u 3 = r 3 + BitVec.ofNat 64 k) (u2 : u 2 = BitVec.ofNat 64 (n - k))
    (le : k ≤ n) (few : n - k < 64) (whole : k = n ∨ (msg.length + k) % 64 = 0) :
    Leads p lib ⟨9547720#64, u, g, heap, fs⟩ (Wrote m r f fs n msg) := by
  have fin {u g heap} := closing (lib := lib) (u := u) (f := f) (g := g) (fs := fs)
    (heap := heap) call
  obtain ⟨link, -, stack, top, args, guard, room, digest, src, count, cap, fits, small, stream,
    total, apart, spare⟩ := call
  have now := stage
  obtain ⟨prog, u4, kept, df, frame, ptr, size, changes, held, used, sum, variant⟩ := stage
  have code := prog.methods .sha256Write
  x_run code
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left] at u2 few ⊢
  refine leads_branch (fun h => ?_) fun h => ?_
  · obtain rfl : j = 0 := by bv_omega
    exact fin now u1
  · have some : 0 < j := by bv_omega
    replace u3 := u3 (by omega)
    x_run code
    rw [ite_eq_right (apart_ne (i := j) (j := j) (by region) some some), toInt_small (by omega),
      ite_eq_left (by omega)]
    have dst : Owned (reads p) (writes p) 1 (r 0 + 32#64, j) :=
      ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
    have src' : Shown (reads p) 1 (r 3 + BitVec.ofNat 64 k, j) :=
      ⟨Nat.mod_one _, by dsimp only; region⟩
    have move := prog.move
    x_run code
    x_call GoMove.leads_move (n := j) (few := by omega) with q heap' moved bytes
    have input : slice heap' (r 0 + 32#64) j = slice m (r 3 + BitVec.ofNat 64 k) j :=
      (slice_congr bytes).trans (slice_changes (qs := written r) (by region) (by region))
    x_run code 328
    have whole := whole.resolve_left (by omega)
    refine fin ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
    all_goals try x_fact
    · rw [slice_add, ← List.append_assoc]
      have len : (msg ++ slice m (r 3) k).length % 64 = 0 := by
        rw [List.length_append, slice_length]
        exact whole
      refine held.short ?_ (chaining_changes (qs := [(r 0 + 32#64, 88), (r 4 - 480#64, 480)])
        ?_ ?_) ?_ ?_
      · rw [len, slice_length]
        omega
      · region
      · region
      · rw [len]
        rfl
      · rw [len, slice_length, BitVec.add_zero]
        exact (slice_changes (qs := [(r 0 + 96#64, 8)]) (by region) (by region)).trans input
    · congr 1
      omega

end BtcLean.Impl.ISA.X86.GoSha256
