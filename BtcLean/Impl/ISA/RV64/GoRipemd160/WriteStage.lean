import BtcLean.Impl.ISA.RV64.GoRipemd160.WriteCall
import BtcLean.Impl.ISA.RV64.WideCounts

/-!
  # The end of the Write method of btcd's RIPEMD-160 digest on RV64

  Write fills the buffer, compresses full blocks and keeps the rest in the
  buffer. The record describes the state after the first `k` of the new bytes.

  Checked claims:
  * `closing`: from the state after all bytes, the method returns their number.
  * `resting`: the function compresses the full blocks after the first bytes.
    The bytes after the last full block go to the buffer.
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice slice_length slice_add slice_changes slice_congr)
open BtcLean.Impl.ISA.Core.ShortHash (chaining_changes)
open BtcLean.Impl.ISA.GoShortDigest (Held)
open Wide

/-- The state after `k` of the new bytes. -/
structure WriteStage (p : Permissions) (m : Memory) (r : Nat → Word) (n : Nat) (msg : List UInt8)
    (k : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer after the entry. -/
  top : u 2 = r 2 - 72#64
  /-- The goroutine. -/
  routine : u 27 = r 27
  /-- The saved return address. -/
  link : readLE heap (r 2 - 72#64) 8 = r 1
  /-- The saved digest. -/
  ptr : readLE heap (r 2 + 8#64) 8 = r 10
  /-- The saved number of bytes. -/
  size : readLE heap (r 2 + 24#64) 8 = BitVec.ofNat 64 n
  /-- The memory that differs. -/
  changes : Changes (writes r) m heap
  /-- The digest covers these bytes. -/
  held : Held .ripemd160 heap (r 10) (msg ++ slice m (r 11) k)
  /-- The count of the bytes in the buffer. -/
  used : readLE heap (r 10 + 88#64) 8 = BitVec.ofNat 64 ((msg.length + k) % 64)
  /-- The count of all bytes is final. -/
  total : readLE heap (r 10 + 96#64) 8 = BitVec.ofNat 64 (msg.length + n)

/-- The state after the return. -/
abbrev Wrote (m : Memory) (r : Nat → Word) (n : Nat) (msg : List UInt8) : State → Prop :=
  GoReturned ⟨2842032#64, r, m⟩ (writes r) fun q heap =>
    q 10 = BitVec.ofNat 64 n ∧ q 11 = 0 ∧ q 12 = 0 ∧
      GoShortDigest.Stream .ripemd160 heap (r 10) (msg ++ slice m (r 11) n)

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u v : Nat → Word}
  {n c k : Nat} {msg : List UInt8}

set_option maxRecDepth 65536

/-- The end of the function. -/
theorem closing (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg n u heap) :
    Leads p lib ⟨2842200#64, u, heap⟩ (Wrote m r n msg) := by
  obtain ⟨link, stack, args, guard, room, digest, src, count, cap, fits, small, stream, total,
    apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, size, changes, held, used, sum⟩ := stage
  have code := prog.methods .ripemd160Write
  rv_run code
  rv_go_return
  refine ⟨trivial, rfl, rfl, held, ?_, ?_⟩ <;>
    rw [List.length_append, slice_length]
  · exact used
  · exact sum

private theorem apart_none {a : Word × Nat} {b : Word} : Apart a (b, 0) :=
  fun _ _ hit => absurd hit (Nat.not_lt_zero _)

private theorem pairwise_none {l : List (Word × Nat)} {b : Word} (h : l.Pairwise Apart) :
    (l ++ [(b, 0)]).Pairwise Apart :=
  List.pairwise_append.2 ⟨h, List.pairwise_singleton _ _, fun _ _ x hit => by
    rw [List.mem_singleton.1 hit]
    exact apart_none⟩

/-- The bytes after the last full block go to the buffer. -/
theorem keeping {j : Nat} (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u11 : u 11 = r 11 + BitVec.ofNat 64 k) (u7 : u 7 = BitVec.ofNat 64 j) (some : 0 < j)
    (few : j < 64) (split : k + j = n) (whole : (msg.length + k) % 64 = 0) :
    Leads p lib ⟨2842174#64, u, heap⟩ (Wrote m r n msg) := by
  have fin {u heap} := closing (lib := lib) (u := u) (heap := heap) call
  obtain ⟨link, stack, args, guard, room, digest, src, count, cap, fits, small, stream, total,
    apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, size, changes, held, used, sum⟩ := stage
  have code := prog.methods .ripemd160Write
  rv_run code
  refine leads_branch (fun same => ?_) fun _ => ?_
  · exact absurd same (apart_ne (i := j) (j := j) (by region) some some)
  · have dst : Owned p.readable p.writable 1 (r 10 + 20#64, j) :=
      ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
    have src' : Shown p.readable 1 (r 11 + BitVec.ofNat 64 k, j) :=
      ⟨Nat.mod_one _, by dsimp only; region⟩
    have low : j < 2 ^ 63 := by omega
    rv_run code
    have jump := prog.methods .ripemdMoveJump
    rv_run jump
    rv_go_call GoMove.leads_move (n := j) (code := prog.move) (small := low)
      with q heap' moved bytes
    have input : slice heap' (r 10 + 20#64) j = slice m (r 11 + BitVec.ofNat 64 k) j :=
      (slice_congr bytes).trans (slice_changes (qs := writes r) (by region) (by region))
    rv_run code 168
    refine fin ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try rv_fact
    · rw [← split, slice_add, ← List.append_assoc]
      have len : (msg ++ slice m (r 11) k).length % 64 = 0 := by
        rw [List.length_append, slice_length]
        exact whole
      refine held.short ?_ (chaining_changes (qs := [(r 10 + 20#64, 76), (r 2 - 144#64, 144)])
        ?_ ?_) ?_ ?_
      · rw [len, slice_length]
        omega
      · region
      · region
      · rw [len]
        rfl
      · rw [len, slice_length, BitVec.add_zero]
        exact (slice_changes (qs := [(r 10 + 88#64, 8)]) (by region) (by region)).trans input
    · rw [show (msg.length + n) % 64 = j by omega]

/-- The function compresses the full blocks and keeps the other bytes. -/
theorem pressing (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u10 : u 10 = r 10) (u11 : u 11 = r 11 + BitVec.ofNat 64 k)
    (u12 : u 12 = BitVec.ofNat 64 (n - k)) (u13 : u 13 = BitVec.ofNat 64 (c - k)) (more : k < n)
    (whole : (msg.length + k) % 64 = 0) :
    Leads p lib ⟨2842118#64, u, heap⟩ (Wrote m r n msg) := by
  have fin {u heap} := closing (lib := lib) (u := u) (heap := heap) call
  have next {k j u heap} := keeping (k := k) (j := j) (u := u) (heap := heap) keep call
  obtain ⟨link, stack, args, guard, room, digest, src, count, cap, fits, small, stream, total,
    apart, spare⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, size, changes, held, used, sum⟩ := stage
  have code := prog.methods .ripemd160Write
  have block := prog.block
  have chunk : Shown p.readable 1 (r 11 + BitVec.ofNat 64 k, n - k) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  rv_run code
  rv_go_call leads_block (n := n - k) (c := c - k) block ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega,
    by omega, ?_, ?_, ?_, ?_⟩ with q heap' moved ⟨q10, state⟩
  have few := Nat.mod_lt (n - k) (show 0 < 64 by decide)
  have split := Nat.div_add_mod (n - k) 64
  generalize (n - k) / 64 = b at split q10 state
  generalize (n - k) % 64 = j at split few
  have sign := count_mask (a := 64 * b) (b := c - k) (by omega) (by omega)
  have done : Held .ripemd160 heap' (r 10) (msg ++ slice m (r 11) (k + 64 * b)) := by
    rw [slice_add, ← List.append_assoc]
    have len : (msg ++ slice m (r 11) k).length % 64 = 0 := by
      rw [List.length_append, slice_length]
      exact whole
    refine held.full ?_ (state.trans ?_)
    · rw [List.length_append, slice_length, slice_length]
      omega
    · rw [len, chaining_changes (m := heap) (qs := [(r 2 - 144#64, 144)]) (by region)
        (by region), slice_changes (m := m) (qs := writes r) (by region) (by region)]
      rfl
  have low {a : Nat} (le : a ≤ c) : (BitVec.ofNat 64 a).toNat = a :=
    Nat.mod_eq_of_lt (by omega)
  rv_run code
  rw [low (by omega), low (by omega), ite_eq_right (by omega)]
  rv_run code
  refine leads_branch (fun same => ?_) fun other => ?_
  · obtain rfl : j = 0 := by
      have := congrArg BitVec.toNat same
      rw [low (by omega), low (by omega)] at this
      omega
    rw [show k + 64 * b = n by omega] at done
    refine fin ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, done, ?_, ?_⟩
    all_goals try rv_fact
    rw [show (msg.length + n) % 64 = (msg.length + k) % 64 by omega]
  · have some : 0 < j := by
      by_contra no
      exact other (congrArg _ (by omega))
    have rest : BitVec.ofNat 64 (n - k) - BitVec.ofNat 64 (64 * b) = BitVec.ofNat 64 j := by
      rw [← split, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
    rw [sign, ite_eq_left (by omega), BitVec.and_allOnes, rest]
    rv_run code
    rw [toInt_small (by omega), ite_eq_left (by omega)]
    refine next (k := k + 64 * b) (j := j) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, done, ?_, ?_⟩ ?_ ?_ some
      few (by omega) (by omega)
    all_goals try rv_fact
    · rw [show (msg.length + (k + 64 * b)) % 64 = (msg.length + k) % 64 by omega]
    · rw [BitVec.ofNat_add]
      ac_rfl

/-- The function goes on after the first bytes. -/
theorem resting (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u10 : u 10 = r 10) (u11 : k < n → u 11 = r 11 + BitVec.ofNat 64 k)
    (u12 : u 12 = BitVec.ofNat 64 (n - k)) (u13 : u 13 = BitVec.ofNat 64 (c - k)) (le : k ≤ n)
    (whole : k = n ∨ (msg.length + k) % 64 = 0) :
    Leads p lib ⟨2842118#64, u, heap⟩ (Wrote m r n msg) := by
  rcases Nat.lt_or_eq_of_le le with more | rfl
  · exact pressing keep call stage u10 (u11 more) u12 u13 more (whole.resolve_left (by omega))
  · have fin {u heap} := closing (lib := lib) (u := u) (heap := heap) call
    obtain ⟨link, stack, args, guard, room, digest, src, count, cap, fits, small, stream, total,
      apart, spare⟩ := call
    obtain ⟨prog, u2, u27, ra, ptr, size, changes, held, used, sum⟩ := stage
    have code := prog.methods .ripemd160Write
    have block := prog.block
    rw [Nat.sub_self] at u12
    have chunk : Shown p.readable 1 (u 11, 0) :=
      ⟨Nat.mod_one _, (u 11).isLt.le, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
    have others : [(r 2 - 72#64 - 72#64, 72), (r 2 - 72#64 + 8#64, 32), (r 27 + 16#64, 8),
        (r 10, 20), (u 11, 0)].Pairwise Apart :=
      pairwise_none (l := [(r 2 - 72#64 - 72#64, 72), (r 2 - 72#64 + 8#64, 32),
        (r 27 + 16#64, 8), (r 10, 20)]) (by region)
    rv_run code
    rv_go_call leads_block (n := 0) (c := c - k) block ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega,
      by omega, ?_, ?_, ?_, ?_⟩ with q heap' moved ⟨q10, state⟩
    rv_run code
    rv_run code
    refine fin ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try rv_fact
    have few := Nat.mod_lt (msg ++ slice m (r 11) k).length (show 0 < 64 by decide)
    have same := held.short (heap := heap') (input := []) few (Eq.trans state ?_) ?_ rfl
    · rwa [List.append_nil] at same
    · rw [Nat.zero_div, Nat.mul_zero, slice_none]
      exact chaining_changes (qs := [(r 2 - 144#64, 144)]) (by region) (by region)
    · exact slice_changes (qs := (r 10, 20) :: [(r 2 - 144#64, 144)]) (by region) (by region)

end BtcLean.Impl.ISA.RV64.GoRipemd160
