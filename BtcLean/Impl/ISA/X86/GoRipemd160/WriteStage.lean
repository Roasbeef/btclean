import BtcLean.Impl.ISA.RV64.WideCounts
import BtcLean.Impl.ISA.X86.GoRipemd160.WriteCall

/-!
  # The states of the Write method of btcd's RIPEMD-160 digest on x86-64

  Checked claims:
  * `closing`, `keeping`: the end of the method keeps the last bytes in the
    buffer of the digest and returns.
  * `resting`: before that, the block function takes the full blocks.
-/

namespace BtcLean.Impl.ISA.X86.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice slice_congr slice_changes slice_length slice_add)
open BtcLean.Impl.ISA.Core.ShortHash (chaining_changes)
open BtcLean.Impl.ISA.GoShortDigest (Held)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps apart_ne count_mask slice_none)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The state after `k` of the new bytes. -/
structure WriteStage (p : Permissions) (m : Memory) (r : Nat → Word) (n : Nat) (msg : List UInt8)
    (k : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer after the entry. -/
  top : u 4 = r 4 - 72#64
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
  held : Held .ripemd160 heap (r 0) (msg ++ slice m (r 3) k)
  /-- The count of the bytes in the buffer. -/
  used : readLE heap (r 0 + 88#64) 8 = BitVec.ofNat 64 ((msg.length + k) % 64)
  /-- The count of all bytes is final. -/
  total : readLE heap (r 0 + 96#64) 8 = BitVec.ofNat 64 (msg.length + n)

/-- The state after the return. -/
abbrev Wrote (m : Memory) (r : Nat → Word) (f : Flags) (fs : Word) (n : Nat) (msg : List UInt8) :
    State → Prop :=
  Returned savedGo ⟨7829280#64, r, f, m, fs⟩ (written r) fun q heap =>
    q 0 = BitVec.ofNat 64 n ∧ q 3 = 0 ∧ q 1 = 0 ∧
      GoShortDigest.Stream .ripemd160 heap (r 0) (msg ++ slice m (r 3) n)

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {n c k : Nat} {msg : List UInt8}

set_option maxRecDepth 65536

/-- The end of the function. -/
theorem closing (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg n u heap) :
    Leads p lib ⟨7829472#64, u, g, heap, fs⟩ (Wrote m r f fs n msg) := by
  obtain ⟨link, -, stack, top, args, guard, room, digest, src, count, cap, fits, small, stream,
    total, apart, spare⟩ := call
  obtain ⟨prog, u4, kept, df, frame, ptr, size, changes, held, used, sum⟩ := stage
  have code := prog.methods .ripemd160Write
  x_run code
  x_return
  refine ⟨trivial, rfl, rfl, held, ?_, ?_⟩ <;>
    rw [List.length_append, slice_length]
  · exact used
  · exact sum

private theorem apart_none {a : Word × Nat} {b : Word} : Apart a (b, 0) :=
  fun _ _ hit => absurd hit (Nat.not_lt_zero _)

/-- The bytes after the last full block go to the buffer. -/
theorem keeping {j : Nat}
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u3 : u 3 = r 3 + BitVec.ofNat 64 k) (u2 : u 2 = BitVec.ofNat 64 j) (some : 0 < j)
    (few : j < 64) (split : k + j = n) (whole : (msg.length + k) % 64 = 0) :
    Leads p lib ⟨7829416#64, u, g, heap, fs⟩ (Wrote m r f fs n msg) := by
  have fin {u g heap} := closing (lib := lib) (u := u) (f := f) (g := g) (fs := fs)
    (heap := heap) call
  obtain ⟨link, -, stack, top, args, guard, room, digest, src, count, cap, fits, small, stream,
    total, apart, spare⟩ := call
  obtain ⟨prog, u4, kept, df, frame, ptr, size, changes, held, used, sum⟩ := stage
  have code := prog.methods .ripemd160Write
  have dst : Owned (reads p) (writes p) 1 (r 0 + 20#64, j) :=
    ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
  have src' : Shown (reads p) 1 (r 3 + BitVec.ofNat 64 k, j) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  have move := prog.move
  x_run code
  rw [ite_eq_right (apart_ne (i := j) (j := j) (by region) some some), toInt_small (by omega),
    ite_eq_left (by omega)]
  x_run code
  x_call GoMove.leads_move (n := j) (few := by omega) with q heap' moved bytes
  have input : slice heap' (r 0 + 20#64) j = slice m (r 3 + BitVec.ofNat 64 k) j :=
    (slice_congr bytes).trans (slice_changes (qs := written r) (by region) (by region))
  x_run code 192
  refine fin ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try x_fact
  · rw [← split, slice_add, ← List.append_assoc]
    have len : (msg ++ slice m (r 3) k).length % 64 = 0 := by
      rw [List.length_append, slice_length]
      exact whole
    refine held.short ?_ (chaining_changes (qs := [(r 0 + 20#64, 76), (r 4 - 224#64, 224)])
      ?_ ?_) ?_ ?_
    · rw [len, slice_length]
      omega
    · region
    · region
    · rw [len]
      rfl
    · rw [len, slice_length, BitVec.add_zero]
      exact (slice_changes (qs := [(r 0 + 88#64, 8)]) (by region) (by region)).trans input
  · rw [show (msg.length + n) % 64 = j by omega]

/-- The function compresses the full blocks and keeps the other bytes. -/
theorem pressing (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u0 : u 0 = r 0) (u3 : u 3 = r 3 + BitVec.ofNat 64 k)
    (u1 : u 1 = BitVec.ofNat 64 (n - k)) (u7 : u 7 = BitVec.ofNat 64 (c - k)) (more : k < n)
    (whole : (msg.length + k) % 64 = 0) :
    Leads p lib ⟨7829350#64, u, g, heap, fs⟩ (Wrote m r f fs n msg) := by
  have fin {u g heap} := closing (lib := lib) (u := u) (f := f) (g := g) (fs := fs)
    (heap := heap) call
  have next {k j u g heap} := keeping (k := k) (j := j) (u := u) (f := f) (g := g) (fs := fs)
    (heap := heap) keep call
  obtain ⟨link, -, stack, top, args, guard, room, digest, src, count, cap, fits, small, stream,
    total, apart, spare⟩ := call
  obtain ⟨prog, u4, kept, df, frame, ptr, size, changes, held, used, sum⟩ := stage
  have code := prog.methods .ripemd160Write
  have block := prog.block
  have chunk : Shown (reads p) 1 (r 3 + BitVec.ofNat 64 k, n - k) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  have state : Owned (reads p) (writes p) 1 (r 0, 20) :=
    ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
  x_run code
  x_call leads_block (n := n - k) (c := c - k) block ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩ with q heap' moved ⟨q0, words⟩
  have few := Nat.mod_lt (n - k) (show 0 < 64 by decide)
  have split := Nat.div_add_mod (n - k) 64
  generalize (n - k) / 64 = b at split q0 words
  generalize (n - k) % 64 = j at split few
  have sign := count_mask (a := 64 * b) (b := c - k) (by omega) (by omega)
  have done : Held .ripemd160 heap' (r 0) (msg ++ slice m (r 3) (k + 64 * b)) := by
    rw [slice_add, ← List.append_assoc]
    have len : (msg ++ slice m (r 3) k).length % 64 = 0 := by
      rw [List.length_append, slice_length]
      exact whole
    refine held.full ?_ (words.trans ?_)
    · rw [List.length_append, slice_length, slice_length]
      omega
    · rw [len, chaining_changes (m := heap) (qs := [(r 4 - 224#64, 224)]) (by region)
        (by region), slice_changes (m := m) (qs := written r) (by region) (by region)]
      rfl
  have rest : BitVec.ofNat 64 (n - k) - BitVec.ofNat 64 (64 * b) = BitVec.ofNat 64 j := by
    rw [← split, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  x_run code
  rw [toNat_small (by omega), toNat_small (by omega), ite_eq_right (by omega)]
  x_run code
  rw [rest]
  refine leads_branch (fun same => ?_) fun other => ?_
  · obtain rfl : j = 0 := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega)] at this
      exact this
    rw [show k + 64 * b = n by omega] at done
    refine fin ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, done, ?_, ?_⟩
    all_goals try x_fact
    rw [show (msg.length + n) % 64 = (msg.length + k) % 64 by omega]
  · have some : 0 < j := by
      by_contra no
      exact other (congrArg _ (by omega))
    refine next (k := k + 64 * b) (j := j) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, done, ?_, ?_⟩ ?_ ?_
      some few (by omega) (by omega)
    all_goals try x_fact
    · rw [show (msg.length + (k + 64 * b)) % 64 = (msg.length + k) % 64 by omega]
    · rw [sign, ite_eq_left (by omega), BitVec.allOnes_and, BitVec.ofNat_add]

/-- The function goes on after the first bytes. -/
theorem resting (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u0 : u 0 = r 0) (u3 : k < n → u 3 = r 3 + BitVec.ofNat 64 k)
    (u1 : u 1 = BitVec.ofNat 64 (n - k)) (u7 : u 7 = BitVec.ofNat 64 (c - k)) (le : k ≤ n)
    (whole : k = n ∨ (msg.length + k) % 64 = 0) :
    Leads p lib ⟨7829350#64, u, g, heap, fs⟩ (Wrote m r f fs n msg) := by
  rcases Nat.lt_or_eq_of_le le with more | rfl
  · exact pressing keep call stage u0 (u3 more) u1 u7 more (whole.resolve_left (by omega))
  · have fin {u g heap} := closing (lib := lib) (u := u) (f := f) (g := g) (fs := fs)
      (heap := heap) call
    obtain ⟨link, -, stack, top, args, guard, room, digest, src, count, cap, fits, small, stream,
      total, apart, spare⟩ := call
    obtain ⟨prog, u4, kept, df, frame, ptr, size, changes, held, used, sum⟩ := stage
    have code := prog.methods .ripemd160Write
    have block := prog.block
    rw [Nat.sub_self] at u1
    have chunk : Shown (reads p) 1 (u 3, 0) :=
      ⟨Nat.mod_one _, (u 3).isLt.le, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
    have state : Owned (reads p) (writes p) 1 (r 0, 20) :=
      ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
    x_run code
    x_call leads_block (n := 0) (c := c - k) block ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by omega, by omega, ?_, ?_, ?_, apart_none, apart_none⟩ with q heap' moved ⟨q0, words⟩
    x_run code
    x_run code
    refine fin ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try x_fact
    have few := Nat.mod_lt (msg ++ slice m (r 3) k).length (show 0 < 64 by decide)
    have same := held.short (heap := heap') (input := []) few (Eq.trans words ?_) ?_ rfl
    · rwa [List.append_nil] at same
    · rw [Nat.zero_div, Nat.mul_zero, slice_none]
      exact chaining_changes (qs := [(r 4 - 224#64, 224)]) (by region) (by region)
    · exact slice_changes (qs := (r 0, 20) :: [(r 4 - 224#64, 224)]) (by region) (by region)

end BtcLean.Impl.ISA.X86.GoRipemd160
