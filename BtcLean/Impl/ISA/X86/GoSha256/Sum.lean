import BtcLean.Impl.ISA.X86.GoSha256.Digest
import BtcLean.Impl.ISA.X86.GoSha256.Reset
import BtcLean.Impl.ISA.X86.GoSha256.SumCall
import BtcLean.Impl.ISA.X86.GoSha256.SumStage

/-!
  # The Sum method of btcd's SHA-256 digest on x86-64

  Checked claims:
  * `leads_hash`: Sum copies the digest and computes the hash with the copy.
  * `leads_place`: if the slice of the caller has 32 more bytes of capacity,
    then the hash goes behind its last byte.
  * `leads_sum`: the whole method with such a slice.
-/

namespace BtcLean.Impl.ISA.X86.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {msg : List UInt8} {n c : Nat}

set_option maxRecDepth 65536

/-- The hash of a copy of the digest is in the frame. -/
theorem leads_hash (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : SumCall p m r msg) : Leads p lib ⟨9498080#64, r, f, m, fs⟩ fun t =>
      t.pc = 9498438#64 ∧ t.fsBase = fs ∧ t.regs 3 = r 4 - 184#64 ∧
        SumStage p m r msg t.regs t.mem := by
  obtain ⟨link, df, zeroLow, zeroHigh, stack, top, args, guard, flag, room, digest, stream, total,
    apart⟩ := call
  have code := prog.methods .sha256Sum
  x_run code
  rw [ite_eq_right (room.large (k := 96) (by decide) (by decide))]
  x_run code
  x_call leads_record ‹_› with q h after ⟨_⟩
  x_run code
  x_call leads_digest (msg := msg) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by
        refine GoDigest.stream_copy stream (copied_bytes (k := 15) fun i lt => ?_)
        interval_cases i <;> simp only [↓readPut, Nat.reduceMul, BitVec.add_zero, addLiterals,
          BitVec.add_assoc, readMemory],
      total, ?_⟩ with q h after ⟨bytes, final⟩
  have variant : readLE h (r 4 + 18446744073709551576#64) 1 = 0#64 := by
    have byte := GoDigest.byte_zero.mpr final.variant
    simpa only [BitVec.ofNat_eq_ofNat, addLiterals, BitVec.add_assoc] using byte
  clear final
  x_run code
  refine .done ⟨rfl, rfl, ?_, ‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  rotate_left 8
  · rw [← bytes]
    refine copied_words (k := 4) fun i lt => ?_
    interval_cases i <;> simp only [Nat.reduceMul, BitVec.add_zero, subLiteral, addLiterals,
      BitVec.add_assoc, readMemory]
  all_goals x_fact

/-- The hash goes behind the last byte of the slice. -/
theorem leads_place (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : SumCall p m r msg) (stage : SumStage p m r msg u heap)
    (u3 : u 3 = r 4 - 184#64) (size : r 1 = BitVec.ofNat 64 n) (cap : r 7 = BitVec.ofNat 64 c)
    (fits : n + 32 ≤ c) (small : c < 2 ^ 63)
    (dst : Owned (reads p) (writes p) 1 (r 3 + BitVec.ofNat 64 n, 32))
    (gap : List.Pairwise Apart [(r 4 - 864#64, 904), (r 14 + 16#64, 8), (r 14 + 216#64, 1),
      (r 3 + BitVec.ofNat 64 n, 32)]) :
    Leads p lib ⟨9498438#64, u, g, heap, fs⟩ (Returned savedGo ⟨9498080#64, r, f, m, fs⟩
      [(r 4 - 864#64, 864), (r 4 + 8#64, 32), (r 14 + 216#64, 1),
        (r 3 + BitVec.ofNat 64 n, 32)] fun q out =>
        q 0 = r 3 ∧ q 3 = BitVec.ofNat 64 (n + 32) ∧ q 1 = r 7 ∧
          slice out (r 3 + BitVec.ofNat 64 n) 32 = Sha256.sha256 msg) := by
  obtain ⟨link, -, zeroLow, zeroHigh, stack, top, args, guard, flag, room, digest, stream, total,
    -⟩ := call
  obtain ⟨prog, u4, kept, df, frame, ptr, len, max, hash, changes⟩ := stage
  have code := prog.methods .sha256Sum
  have next : BitVec.ofNat 64 n + 32#64 = BitVec.ofNat 64 (n + 32) := (BitVec.ofNat_add n 32).symm
  rw [size] at len
  rw [cap] at max
  x_run code
  rw [next, toNat_small (by omega), toNat_small (by omega), ite_eq_right (by omega)]
  x_run code
  x_call GoMove.leads_move prog.move (n := 32) with q h after moved
  x_run code
  x_return
  refine ⟨trivial, trivial, trivial, ?_⟩
  rw [show r 4 + 18446744073709551432#64 = r 4 - 184#64 from
    (BitVec.sub_eq_add_neg (r 4) 184#64).symm] at moved
  exact ((Core.Sha.slice_congr moved).trans
    (Core.Sha.slice_changes (qs := [(r 4 - 232#64, 8), (r 4 - 32#64, 24)]) (by region)
      (by region))).trans hash

/-- Sum puts the hash behind a slice that has enough capacity. The digest does
not change. -/
theorem leads_sum (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : SumCall p m r msg) (size : r 1 = BitVec.ofNat 64 n) (cap : r 7 = BitVec.ofNat 64 c)
    (fits : n + 32 ≤ c) (small : c < 2 ^ 63)
    (dst : Owned (reads p) (writes p) 1 (r 3 + BitVec.ofNat 64 n, 32))
    (gap : List.Pairwise Apart [(r 4 - 864#64, 904), (r 14 + 16#64, 8), (r 14 + 216#64, 1),
      (r 3 + BitVec.ofNat 64 n, 32)]) :
    Leads p lib ⟨9498080#64, r, f, m, fs⟩ (Returned savedGo ⟨9498080#64, r, f, m, fs⟩
      [(r 4 - 864#64, 864), (r 4 + 8#64, 32), (r 14 + 216#64, 1),
        (r 3 + BitVec.ofNat 64 n, 32)] fun q out =>
        q 0 = r 3 ∧ q 3 = BitVec.ofNat 64 (n + 32) ∧ q 1 = r 7 ∧
          slice out (r 3 + BitVec.ofNat 64 n) 32 = Sha256.sha256 msg) := by
  refine (leads_hash prog keep call).bind fun ⟨_, u, g, h, _⟩ ⟨at_, base, u3, stage⟩ => ?_
  dsimp only at at_ base u3 stage
  subst at_ base
  exact leads_place keep call stage u3 size cap fits small dst gap

end BtcLean.Impl.ISA.X86.GoSha256
