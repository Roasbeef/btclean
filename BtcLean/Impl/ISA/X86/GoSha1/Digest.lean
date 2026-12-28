import BtcLean.Impl.ISA.X86.GoSha1.DigestCall
import BtcLean.Impl.ISA.X86.GoSha1.DigestStage
import BtcLean.Impl.ISA.X86.GoSha1.Write
import BtcLean.Impl.ISA.X86.HashBytes

/-!
  # The bytes of a hash from btcd's SHA-1 digest on x86-64

  Checked claims:
  * `leads_size`: the function clears its arrays and computes the size of the
    padding.
  * `leads_pad`: checkSum writes the padding of the message to its frame and
    calls Write. The digest then covers the padded message.
  * `leads_digest`: checkSum returns the hash of the message.
-/

namespace BtcLean.Impl.ISA.X86.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice slice_changes)
open BtcLean.Impl.ISA.GoDigest (padSize padSize_bounds)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps count_mask)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {msg : List UInt8}

set_option maxRecDepth 65536

/-- The state in front of the store of the length. The array for the padding
starts with the byte 0x80. -/
structure PadStage (p : Permissions) (m : Memory) (r : Nat → Word) (msg : List UInt8)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The program is in memory. -/
  prog : Program p heap
  /-- The stack pointer. -/
  top : u 4 = r 4 - 136#64
  /-- The kept registers without the frame pointer. -/
  kept : Keeps [14, 46, 47] u r
  /-- The direction flag is clear. -/
  df : Forward u
  /-- The digest. -/
  digest : u 0 = r 0
  /-- The number of bits with the most significant byte first. -/
  bits : u 1 = swap 64 (BitVec.ofNat 64 msg.length <<< 3)
  /-- The number of bytes for Write. -/
  size : u 2 = BitVec.ofNat 64 (padSize msg.length + 8)
  /-- The array for the padding. -/
  array : u 3 = r 4 - 100#64
  /-- The place of the length. -/
  place : u 8 = BitVec.ofNat 64 (padSize msg.length)
  /-- The saved frame pointer. -/
  frame : readLE heap (r 4 - 8#64) 8 = r 5
  /-- The saved digest. -/
  ptr : readLE heap (r 4 + 32#64) 8 = r 0
  /-- The memory that differs. -/
  changes : Changes [(r 4 - 408#64, 408), (r 4 + 8#64, 32)] m heap
  /-- The rest of the array is zero. -/
  zero : ∃ old, (∀ j < 72, old (r 4 - 100#64 + BitVec.ofNat 64 j) = 0) ∧
    Changes [(r 4 - 100#64, 1), (r 4 + 32#64, 8)] old heap
  /-- The first byte of the padding. -/
  mark : readLE heap (r 4 - 100#64) 1 = 128#64

/-- The function clears its arrays and computes the size of the padding. -/
theorem leads_size (prog : Program p m) (call : DigestCall p m r fs msg) :
    Leads p lib ⟨5866688#64, r, f, m, fs⟩ fun t =>
      t.pc = 5866885#64 ∧ t.fsBase = fs ∧ PadStage p m r msg t.regs t.mem := by
  obtain ⟨link, df, zeroLow, zeroHigh, stack, top, args, guard, room, slot, routine, digest, stream,
    total, apart, thread⟩ := call
  have code := prog.methods .sha1CheckSum
  have sum : readLE m (r 0 + 96#64) 8 = BitVec.ofNat 64 msg.length := stream.total
  have fips := prog.fips
  have fipsFixed := prog.fipsFixed
  have noFips := prog.noFips
  x_run code
  rw [ite_eq_right (room.large (k := 8) (by decide) (by decide))]
  x_run code
  x_run code 113
  refine leads_have (fun x => ∀ j < 72, x (r 4 - 100#64 + BitVec.ofNat 64 j) = 0) ?_ fun zero => ?_
  · refine fun j lt => cleared_byte (k := 9) (fun i lt => ?_) lt
    interval_cases i <;> simp only [Nat.reduceMul, BitVec.add_zero, readMemory]
  x_run code
  have bound := padSize_bounds msg.length
  generalize size : padSize msg.length = t at bound
  simp only [pad_count (show msg.length < 2 ^ 63 by omega), size]
  have next : BitVec.ofNat 64 t + 8#64 = BitVec.ofNat 64 (t + 8) := (BitVec.ofNat_add t 8).symm
  rw [next, toNat_small (by omega), ite_eq_right (by omega)]
  x_run code
  rw [toNat_small (by omega), toNat_small (by omega), ite_eq_right (by omega)]
  have mask : BitVec.sshiftRight (BitVec.ofNat 64 t + 18446744073709551544#64) 63 =
      BitVec.allOnes 64 := by
    rw [show 18446744073709551544#64 = -BitVec.ofNat 64 72 from rfl, ← BitVec.sub_eq_add_neg,
      count_mask (by omega) (by decide), ite_eq_left (by omega)]
  x_run code 197
  subst size
  refine .done ⟨rfl, rfl, ‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, zero, ?_⟩, ?_⟩
  all_goals dsimp only
  all_goals try x_fact
  · rw [mask, BitVec.and_allOnes]
  · rfl

/-- The end of the padding is the length. Then Write takes the padding. -/
theorem leads_pad (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : DigestCall p m r fs msg) (stage : PadStage p m r msg u heap) :
    Leads p lib ⟨5866885#64, u, g, heap, fs⟩ fun t =>
      t.pc = 5866903#64 ∧ t.fsBase = fs ∧ DigestStage p m r msg t.regs t.mem := by
  obtain ⟨link, -, zeroLow, zeroHigh, stack, top, args, guard, room, slot, routine, digest, stream,
    total, apart, thread⟩ := call
  obtain ⟨prog, u4, kept, df, u0, u1, u2, u3, u8, frame, ptr, changes, zero, mark⟩ := stage
  have code := prog.methods .sha1CheckSum
  have bound := padSize_bounds msg.length
  generalize size : padSize msg.length = t at bound u2 u8
  replace stream : GoShortDigest.Stream .sha1 heap (r 0) msg := stream.changes changes (by region)
  x_run code 202
  have place : r 4 + (18446744073709551480#64 + (BitVec.ofNat 64 t + 36#64)) =
      r 4 - 100#64 + BitVec.ofNat 64 t := by
    clear * -
    bv_omega
  simp only [place] at code prog ⊢
  have bytes : slice (Btcd.RiscV.storeLE 8 heap (r 4 - 100#64 + BitVec.ofNat 64 t)
      (swap 64 (BitVec.ofNat 64 msg.length <<< 3))) (r 4 - 100#64) (t + 8) =
        Core.ShortHash.sha1.padding msg.length := by
    obtain ⟨old, zero, one⟩ := zero
    refine GoDigest.slice_padding (s := (r 4 + 32#64, 8)) size.symm zero ?_ ?_ ?_ rfl
      fun i lt => swapped_byte ?_ lt
    · refine (one.mono fun q mem => ?_).trans (.store (.tail _ (.head _)) (off := 0) (Nat.le_refl 8)
        (BitVec.add_zero _).symm _ _)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .head _
      · exact .tail _ (.tail _ (.head _))
    · region
    · clear zero one
      simp only [readMemory]
    · clear zero one
      simp only [readMemory, BitVec.ushiftRight_zero, BitVec.setWidth_eq]
  clear zero
  generalize same : Btcd.RiscV.storeLE 8 heap (r 4 - 100#64 + BitVec.ofNat 64 t)
      (swap 64 (BitVec.ofNat 64 msg.length <<< 3)) = heap₁ at *
  have moved : Changes [(r 4 - 100#64 + BitVec.ofNat 64 t, 8)] heap heap₁ := by
    rw [← same]
    region
  clear same
  x_run code
  x_call leads_write (n := t + 8) (c := 72) (msg := msg) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨Nat.mod_one _, by simp only [↓readPut]; region⟩, ?_, ?_, by omega, ?_, by
        simp only [↓readPut]
        refine stream.changes (qs := [(r 4 - 408#64, 408)]) ?_ ?_ <;> region,
      by omega, ?_, ?_, ?_⟩ with q h after ⟨a0, a3, a1, held⟩
  simp only [written, ↓readPut, subLiteral, addLiterals, BitVec.add_assoc] at after held
  rw [show r 4 + 18446744073709551516#64 = r 4 - 100#64 from
    (BitVec.sub_eq_add_neg (r 4) 100#64).symm, slice_changes (m := heap₁)
      (qs := [(r 4 - 144#64, 8)]) (by region) (by region), bytes] at held
  refine .done ⟨rfl, rfl, ‹_›, ?_, ?_, ?_, ?_, ?_, ?_, held⟩
  all_goals dsimp only
  all_goals x_fact

/-- checkSum returns the hash of the message. The digest is not the one of the
message any more. -/
theorem leads_digest (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : DigestCall p m r fs msg) :
    Leads p lib ⟨5866688#64, r, f, m, fs⟩ (Returned savedGo ⟨5866688#64, r, f, m, fs⟩
      [(r 0, 104), (r 4 - 408#64, 408), (r 4 + 8#64, 32)] fun _ out =>
        slice out (r 4 + 8#64) 20 = Sha1.sha1 msg) := by
  refine (leads_size prog call).bind fun ⟨_, u, g, h, _⟩ ⟨at_, base, one⟩ => ?_
  dsimp only at at_ base one
  subst at_ base
  refine (leads_pad keep call one).bind fun ⟨_, u, g, h, _⟩ ⟨at_, base, two⟩ => ?_
  dsimp only at at_ base two
  subst at_ base
  obtain ⟨link, df, zeroLow, zeroHigh, stack, top, args, guard, room, slot, routine, digest, stream,
    total, apart, thread⟩ := call
  obtain ⟨prog, u4, kept, df', frame, ptr, changes, held⟩ := two
  have code := prog.methods .sha1CheckSum
  have used : readLE h (r 0 + 88#64) 8 = 0#64 := by
    refine held.used.trans ?_
    rw [List.length_append, Core.ShortHash.padding_length]
  x_run code
  x_run code 288
  refine leads_have (fun x => slice x (r 4 - 28#64) 20 = Sha1.sha1 msg) ?_ fun bytes => ?_
  · refine Eq.trans (Core.ShortHash.slice_digest (ctx := r 0) (m := h) fun i lt => ?_)
      held.held.digest
    interval_cases i <;> simp only [Tokenizer.word, Nat.reduceMul, BitVec.add_zero] <;>
      refine swapped_four ?_ <;> simp only [readMemory, BitVec.ushiftRight_zero, narrow_wide]
  x_run code
  x_return
  rw [← bytes]
  refine copied_twenty ?_ ?_ ?_ <;>
    simp only [subLiteral, addLiterals, BitVec.add_assoc, readMemory]

end BtcLean.Impl.ISA.X86.GoSha1
