import BtcLean.Impl.ISA.X86.GoSha256.WriteStage

/-!
  # The full blocks in the Write method of btcd's SHA-256 digest on x86-64

  The method gives at most 64 KiB to one call of the block function.

  Checked claims:
  * `leads_chunks`: from the head of the loop over the calls, the function adds
    all bytes and returns
-/

namespace BtcLean.Impl.ISA.X86.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice slice_congr slice_changes slice_length slice_add
  chaining_changes)
open BtcLean.Impl.ISA.GoDigest (Held)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps count_lower count_mask count_sub)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {n c k b : Nat} {msg : List UInt8}

/-- The pointer moves on if there is some capacity behind the 64 KiB. -/
private theorem forward {a w : Nat} (hw : w = 65536) (some : 0 < a) (small : a < 2 ^ 63) :
    BitVec.setWidth 64 (BitVec.setWidth 32 ((-BitVec.ofNat 64 a).sshiftRight 63) &&& 65536#32) =
      BitVec.ofNat 64 w := by
  rw [← BitVec.zero_sub, show 0#64 = BitVec.ofNat 64 0 from rfl, count_mask (by decide) small,
    ite_eq_left some, hw]
  decide

set_option maxRecDepth 65536

/-- More full blocks at the end of the bytes so far. -/
private theorem more_blocks {q : Nat} {mid out : Memory} (call : WriteCall p m r n c msg)
    (stage : WriteStage p m r n msg k u heap) (whole : (msg.length + k) % 64 = 0)
    (le : k + 64 * q ≤ n)
    (words : Core.Sha.chaining out (r 0) = Core.Sha.rounds (Core.Sha.chaining mid (r 0))
      (slice mid (r 3 + BitVec.ofNat 64 k) (64 * q)))
    (near : Changes [(r 4 - 480#64, 480)] heap mid) :
    Held out (r 0) (msg ++ slice m (r 3) (k + 64 * q)) := by
  obtain ⟨link, -, stack, top, args, guard, room, digest, src, count, cap, fits, big, stream,
    total, apart, spare⟩ := call
  have changes := stage.changes
  rw [slice_add, ← List.append_assoc]
  have len : (msg ++ slice m (r 3) k).length % 64 = 0 := by
    rw [List.length_append, slice_length]
    exact whole
  refine stage.held.full ?_ (words.trans ?_)
  · rw [List.length_append, slice_length, slice_length]
    omega
  · rw [len, chaining_changes near (by region),
      slice_changes (m := m) (qs := written r) (by region) (by region)]
    rfl

/-- The last call of the block function and the rest of the bytes. -/
private theorem last_call
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u6 : u 6 = BitVec.ofNat 64 (64 * b)) (u0 : u 0 = r 0)
    (u3 : u 3 = r 3 + BitVec.ofNat 64 k) (u2 : u 2 = BitVec.ofNat 64 (n - k))
    (u7 : u 7 = BitVec.ofNat 64 (c - k)) (whole : (msg.length + k) % 64 = 0) (some : 0 < b)
    (le : k + 64 * b ≤ n) (few : n < k + 64 * b + 64) (small : 64 * b ≤ 65536) :
    Leads p lib ⟨9497816#64, u, g, heap, fs⟩ (Wrote m r f fs n msg) := by
  have fin {k u g heap} := keeping (k := k) (u := u) (f := f) (g := g) (fs := fs) (heap := heap)
    keep call
  have full {mid out} := more_blocks (q := b) (mid := mid) (out := out) call stage whole le
  obtain ⟨link, -, stack, top, args, guard, room, digest, src, count, cap, fits, big, stream,
    total, apart, spare⟩ := call
  obtain ⟨prog, u4, kept, df, frame, ptr, size, changes, held, used, sum, variant⟩ := stage
  have code := prog.methods .sha256Write
  x_run code
  rw [toInt_small (by omega), ite_eq_left (by omega)]
  x_run code
  rw [toNat_small (by omega), toNat_small (by omega), ite_eq_right (by omega)]
  have chunk : Shown (reads p) 1 (r 3 + BitVec.ofNat 64 k, 64 * b) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  have state : Owned (reads p) (writes p) 1 (r 0, 32) :=
    ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
  x_run code
  x_call leads_compress (n := b) (c := c - k) (fits := by omega) (small := by omega) ‹_›
    (keep := keep) with q heap' moved words
  replace full := full words (by region)
  x_run code
  rw [toNat_small (by omega), toNat_small (by omega), ite_eq_right (by omega)]
  x_run code 264
  simp only [count_mask (show 64 * b < 2 ^ 63 by omega) (show c - k < 2 ^ 63 by omega)]
  refine fin (k := k + 64 * b) ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, full, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ le
    ?_ ?_
  all_goals try x_fact
  · congr 1
    omega
  · intro more
    rw [ite_eq_left (by omega), BitVec.allOnes_and, BitVec.ofNat_add]
  · exact count_sub (by omega)
  · omega
  · omega

/-- A call of the block function with 64 KiB. -/
private theorem step
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n c msg) (stage : WriteStage p m r n msg k u heap)
    (u6 : u 6 = BitVec.ofNat 64 (64 * b)) (u0 : u 0 = r 0)
    (u3 : u 3 = r 3 + BitVec.ofNat 64 k) (u2 : u 2 = BitVec.ofNat 64 (n - k))
    (u7 : u 7 = BitVec.ofNat 64 (c - k)) (whole : (msg.length + k) % 64 = 0)
    (le : k + 64 * b ≤ n) {w : Nat} (hw : w = 65536) (large : 65536 < 64 * b)
    (next : ∀ v g out, WriteStage p m r n msg (k + w) v out →
      v 6 = BitVec.ofNat 64 (64 * (b - 1024)) → v 0 = r 0 →
      v 3 = r 3 + BitVec.ofNat 64 (k + w) → v 2 = BitVec.ofNat 64 (n - (k + w)) →
      v 7 = BitVec.ofNat 64 (c - (k + w)) →
      Leads p lib ⟨9497816#64, v, g, out, fs⟩ (Wrote m r f fs n msg)) :
    Leads p lib ⟨9497816#64, u, g, heap, fs⟩ (Wrote m r f fs n msg) := by
  have full {mid out} := more_blocks (q := 1024) (mid := mid) (out := out) call stage whole
    (by omega)
  obtain ⟨link, -, stack, top, args, guard, room, digest, src, count, cap, fits, big, stream,
    total, apart, spare⟩ := call
  obtain ⟨prog, u4, kept, df, frame, ptr, size, changes, held, used, sum, variant⟩ := stage
  have code := prog.methods .sha256Write
  x_run code
  rw [toInt_small (by omega), ite_eq_right (by omega)]
  x_run code
  rw [toNat_small (by omega), ite_eq_right (by omega)]
  have chunk : Shown (reads p) 1 (r 3 + BitVec.ofNat 64 k, 64 * 1024) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  have state : Owned (reads p) (writes p) 1 (r 0, 32) :=
    ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
  x_run code
  x_call leads_compress (n := 1024) (c := c - k) (fits := by omega) (small := by omega) ‹_›
    (keep := keep) with q heap' moved words
  replace full := full words (by region)
  x_run code
  rw [toNat_small (by omega), ite_eq_left (by omega)]
  x_run code 408
  have lower {a : Nat} (le : w ≤ a) :
      BitVec.ofNat 64 a + 18446744073709486080#64 = BitVec.ofNat 64 (a - w) :=
    count_lower (by rw [hw]; decide) le
  rw [lower (by omega), lower (by omega), lower (by omega), forward hw (by omega) (by omega)]
  rw [show 64 * 1024 = w by omega] at full
  refine next _ _ _ ⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, full, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_
  all_goals try x_fact
  · congr 1
    omega
  · congr 1
    omega
  · rw [BitVec.ofNat_add]
  · rw [Nat.sub_sub]
  · rw [Nat.sub_sub]

/-- The loop over the calls of the block function. It starts with `b` full blocks and less than
one more block. -/
theorem leads_chunks
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : WriteCall p m r n c msg) : ∀ b k u g heap, WriteStage p m r n msg k u heap →
      u 6 = BitVec.ofNat 64 (64 * b) → u 0 = r 0 → u 3 = r 3 + BitVec.ofNat 64 k →
      u 2 = BitVec.ofNat 64 (n - k) → u 7 = BitVec.ofNat 64 (c - k) →
      (msg.length + k) % 64 = 0 → 0 < b → k + 64 * b ≤ n → n < k + 64 * b + 64 →
      Leads p lib ⟨9497816#64, u, g, heap, fs⟩ (Wrote m r f fs n msg) := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro k u g heap stage u6 u0 u3 u2 u7 whole some le few
    by_cases small : 64 * b ≤ 65536
    · exact last_call keep call stage u6 u0 u3 u2 u7 whole some le few small
    · refine step keep call stage u6 u0 u3 u2 u7 whole le rfl
        (by omega) fun v g out next v6 v0 v3 v2 v7 => ?_
      exact ih (b - 1024) (by omega) _ v g out next v6 v0 v3 v2 v7 (by omega) (by omega)
        (by omega) (by omega)

end BtcLean.Impl.ISA.X86.GoSha256
