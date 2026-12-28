import BtcLean.Impl.ISA.X86.GoRipemd160.WriteStage

/-!
  # The loop that fills the buffer of btcd's RIPEMD-160 digest on x86-64

  Checked claims:
  * `leads_fill`: the loop copies the first bytes of the input behind the bytes
    in the buffer.
-/

namespace BtcLean.Impl.ISA.X86.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice slice_congr slice_changes slice_length slice_add)
open BtcLean.Impl.ISA.Core.ShortHash (chaining_changes)
open BtcLean.Impl.ISA.GoShortDigest (Held slice_bytes)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps slice_none)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The state after `i` of the `k` bytes that go to the buffer. -/
structure FillStage (p : Permissions) (m : Memory) (r : Nat → Word) (n c : Nat)
    (msg : List UInt8) (k i : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The digest does not cover new bytes yet. -/
  stage : WriteStage p m r n msg 0 u heap
  /-- The number of bytes to copy. -/
  goal : u 1 = BitVec.ofNat 64 k
  /-- The number of copied bytes. -/
  index : u 2 = BitVec.ofNat 64 i
  /-- The digest. -/
  digest : u 0 = r 0
  /-- The input. -/
  src : u 3 = r 3
  /-- The number of new bytes. -/
  count : u 6 = BitVec.ofNat 64 n
  /-- The capacity of the slice. -/
  cap : u 7 = BitVec.ofNat 64 c
  /-- The copied bytes. -/
  bytes : slice heap (r 0 + 20#64 + BitVec.ofNat 64 (msg.length % 64)) i = slice m (r 3) i

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {n c k i : Nat} {msg : List UInt8}

set_option maxRecDepth 65536

private theorem behind {a b : Word} {j k : Nat} (le : j ≤ k) (small : k < 64)
    (h : a = b + BitVec.ofNat 64 k) : Clear [(a, 1)] b j := by
  refine List.forall_mem_singleton.2 fun x lt => ?_
  dsimp only
  rw [h]
  clear h
  bv_omega

private theorem read_byte (m out : Memory) (a b : Word) :
    readLE (Btcd.RiscV.storeLE 1 out a (readLE m b 1)) a 1 = readLE m b 1 := by
  simp only [readLE, Btcd.RiscV.storeLE, BitVec.sub_self, BitVec.add_zero, Nat.mul_zero,
    BitVec.shiftLeft_zero]
  generalize m b = x
  simp

/-- One byte. -/
private theorem step (call : WriteCall p m r n c msg) (now : FillStage p m r n c msg k i u heap)
    (lt : i < k) (le : k ≤ n) (size : msg.length % 64 + k ≤ 64) {post : State → Prop}
    (next : ∀ q g out, FillStage p m r n c msg k (i + 1) q out →
      Leads p lib ⟨7829504#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨7829504#64, u, g, heap, fs⟩ post := by
  obtain ⟨link, -, stack, top, args, guard, room, digest, src, count, cap, fits, small, stream,
    total, apart, spare⟩ := call
  obtain ⟨⟨prog, u4, kept, df, frame, ptr, size', changes, held, used, sum⟩, u1, u2, u0, u3, u6,
    u7, bytes⟩ := now
  have code := prog.methods .ripemd160Write
  rw [Nat.add_zero] at used
  rw [slice_none, List.append_nil] at held
  have low : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize same : msg.length % 64 = w at used size bytes low
  have get : Shown (reads p) 1 (r 3 + BitVec.ofNat 64 i, 1) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  x_run code
  rw [toInt_small (by omega), toInt_small (by omega), ite_eq_right (by omega)]
  x_run code
  rw [← BitVec.ofNat_add, toNat_small (by omega), ite_eq_left (by omega)]
  have set : Owned (reads p) (writes p) 1 (r 0 + (BitVec.ofNat 64 (w + i) + 20#64), 1) :=
    ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
  x_run code 224
  have there : r 0 + (BitVec.ofNat 64 (w + i) + 20#64) =
      r 0 + (20#64 + BitVec.ofNat 64 w) + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add]
    ac_rfl
  have moved : Changes [(r 0 + (BitVec.ofNat 64 (w + i) + 20#64), 1)] heap
      (Btcd.RiscV.storeLE 1 heap (r 0 + (BitVec.ofNat 64 (w + i) + 20#64))
        (readLE m (r 3 + BitVec.ofNat 64 i) 1)) := by region
  refine next _ _ _ ⟨⟨‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try x_fact
  · rw [slice_none, List.append_nil]
    refine held.behind moved (by region) ?_
    rw [same]
    refine behind (Nat.le_add_right w i) (by omega) ?_
    rw [BitVec.add_comm (BitVec.ofNat 64 (w + i)), BitVec.add_assoc]
  · rw [Nat.add_zero, same]
  · exact (BitVec.ofNat_add ..).symm
  · rw [same, slice_add, slice_add]
    refine congrArg₂ _ ((slice_changes moved (behind le_rfl (by omega) there)).trans ?_)
      (slice_bytes fun j one => ?_)
    · rw [← BitVec.add_assoc]
      exact bytes
    · obtain rfl : j = 0 := by omega
      rw [BitVec.add_zero, BitVec.add_zero, there]
      exact read_byte ..

/-- The loop ends with all bytes in the buffer. -/
theorem leads_fill (call : WriteCall p m r n c msg) (le : k ≤ n)
    (size : msg.length % 64 + k ≤ 64) {post : State → Prop}
    (next : ∀ q g out, FillStage p m r n c msg k k q out →
      Leads p lib ⟨7829529#64, q, g, out, fs⟩ post) :
    ∀ left i u g heap, i + left = k → FillStage p m r n c msg k i u heap →
      Leads p lib ⟨7829504#64, u, g, heap, fs⟩ post := by
  intro left
  induction left with
  | zero =>
    intro i u g heap done now
    obtain rfl : i = k := done
    have ⟨stage, u1, u2, _, _, _, _, _⟩ := now
    have code := stage.prog.methods .ripemd160Write
    have small := call.small
    have fits := call.fits
    x_run code
    rw [ite_eq_left (by omega)]
    exact next _ _ _ now
  | succ left ih =>
    intro i u g heap done now
    exact step call now (by omega) le size fun q g out => ih (i + 1) q g out (by omega)

end BtcLean.Impl.ISA.X86.GoRipemd160
