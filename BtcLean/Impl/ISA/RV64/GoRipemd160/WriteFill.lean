import BtcLean.Impl.ISA.RV64.GoRipemd160.WriteStage

/-!
  # The loop that fills the buffer of btcd's RIPEMD-160 digest on RV64

  If the buffer has some bytes, Write first copies new bytes behind them, one
  at a time. The record describes the state after `i` of these `k` bytes.

  Checked claims:
  * `leads_fill`: the loop ends with all `k` bytes in the buffer.
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice slice_length slice_add slice_changes)
open BtcLean.Impl.ISA.GoShortDigest (Held slice_bytes)
open Wide

/-- The state after `i` of the `k` bytes that go to the buffer. -/
structure FillStage (p : Permissions) (m : Memory) (r : Nat → Word) (n c : Nat)
    (msg : List UInt8) (k i : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The digest does not cover new bytes yet. -/
  stage : WriteStage p m r n msg 0 u heap
  /-- The number of bytes to copy. -/
  goal : u 5 = BitVec.ofNat 64 k
  /-- The number of copied bytes. -/
  index : u 6 = BitVec.ofNat 64 i
  /-- The digest. -/
  digest : u 10 = r 10
  /-- The input. -/
  src : u 11 = r 11
  /-- The number of new bytes. -/
  count : u 12 = BitVec.ofNat 64 n
  /-- The capacity of the slice. -/
  cap : u 13 = BitVec.ofNat 64 c
  /-- The copied bytes. -/
  bytes : slice heap (r 10 + 20#64 + BitVec.ofNat 64 (msg.length % 64)) i = slice m (r 11) i

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word}
  {n c k i : Nat} {msg : List UInt8}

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
    (next : ∀ q out, FillStage p m r n c msg k (i + 1) q out →
      Leads p lib ⟨2832956#64, q, out⟩ post) :
    Leads p lib ⟨2832956#64, u, heap⟩ post := by
  obtain ⟨link, stack, args, guard, room, digest, src, count, cap, fits, small, stream, total,
    apart, spare⟩ := call
  obtain ⟨⟨prog, u2, u27, ra, ptr, size', changes, held, used, sum⟩, u5, u6, u10, u11, u12, u13,
    bytes⟩ := now
  have code := prog.methods .ripemd160Write
  rw [Nat.add_zero] at used
  rw [slice_none, List.append_nil] at held
  have low : msg.length % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize same : msg.length % 64 = w at used size bytes low
  rv_run code
  rw [toInt_small (by omega), toInt_small (by omega)]
  refine leads_branch (fun h => absurd h (by omega)) fun _ => ?_
  rv_run code
  rw [← BitVec.ofNat_add, toNat_small (by omega)]
  refine leads_branch (fun _ => ?_) fun no => absurd (show w + i < 64 by omega) no
  have at_ : BitVec.ofNat 64 (w + i) + (r 10 + 20#64) =
      r 10 + (20#64 + BitVec.ofNat 64 (w + i)) := by
    rw [BitVec.add_comm, BitVec.add_assoc]
  have get : Shown p.readable 1 (r 11 + BitVec.ofNat 64 i, 1) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  have set : Owned p.readable p.writable 1 (r 10 + (20#64 + BitVec.ofNat 64 (w + i)), 1) :=
    ⟨⟨Nat.mod_one _, by dsimp only; region⟩, by dsimp only; region⟩
  rv_run code 204
  swap
  · rw [at_]
    region
  rw [at_] at prog code ⊢
  have moved : Changes [(r 10 + (20#64 + BitVec.ofNat 64 (w + i)), 1)] heap
      (Btcd.RiscV.storeLE 1 heap (r 10 + (20#64 + BitVec.ofNat 64 (w + i)))
        (readLE m (r 11 + BitVec.ofNat 64 i) 1)) := by region
  refine next _ _ ⟨⟨prog, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rv_fact
  · rw [slice_none, List.append_nil]
    refine held.behind moved (by region) ?_
    rw [same]
    exact behind (Nat.le_add_right w i) (by omega) (BitVec.add_assoc ..).symm
  · rw [Nat.add_zero, same]
  · exact (BitVec.ofNat_add ..).symm
  · rw [same, slice_add, slice_add]
    have there : r 10 + (20#64 + BitVec.ofNat 64 (w + i)) =
        r 10 + (20#64 + BitVec.ofNat 64 w) + BitVec.ofNat 64 i := by
      rw [BitVec.ofNat_add]
      ac_rfl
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
    (next : ∀ q out, FillStage p m r n c msg k k q out → Leads p lib ⟨2832982#64, q, out⟩ post) :
    ∀ left i u heap, i + left = k → FillStage p m r n c msg k i u heap →
      Leads p lib ⟨2832956#64, u, heap⟩ post := by
  intro left
  induction left with
  | zero =>
    intro i u heap done now
    obtain rfl : i = k := done
    have ⟨stage, u5, u6, _, _, _, _, _⟩ := now
    have code := stage.prog.methods .ripemd160Write
    have small := call.small
    have fits := call.fits
    rv_run code
    refine leads_branch (fun _ => next _ _ now) fun no => absurd le_rfl no
  | succ left ih =>
    intro i u heap done now
    exact step call now (by omega) le size fun q out => ih (i + 1) q out (by omega)

end BtcLean.Impl.ISA.RV64.GoRipemd160
