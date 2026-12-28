import BtcLean.Impl.ISA.X86.GoSha256.SingleCall
import BtcLean.Impl.ISA.X86.GoSha256.Sum

/-!
  # btcd's sha256.Sum256 on x86-64

  Checked claims:
  * `leads_single`: Sum256 returns the hash of the bytes at RAX in the frame of
    its caller.
-/

namespace BtcLean.Impl.ISA.X86.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {n c : Nat}

set_option maxRecDepth 65536

/-- Sum256 returns the hash of the message. -/
theorem leads_single (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : SingleCall p m r n c) :
    Leads p lib ⟨5797600#64, r, f, m, fs⟩ (Returned savedGo ⟨5797600#64, r, f, m, fs⟩
      [(r 4 - 1064#64, 1064), (r 4 + 8#64, 56), (r 14 + 216#64, 1)] fun _ out =>
        slice out (r 4 + 8#64) 32 = Sha256.sha256 (slice m (r 0) n)) := by
  obtain ⟨link, df, zeroLow, zeroHigh, stack, top, args, guard, flag, room, src, count, cap, fits,
    small, total, apart, spare⟩ := call
  have code := prog.methods .sha256Single
  x_run code
  rw [ite_eq_right (room.large (k := 64) (by decide) (by decide))]
  x_run code
  x_call leads_reset ‹_› with q h₁ after empty
  x_run code
  x_call leads_write (n := n) (c := c) (msg := []) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      GoDigest.stream_changes empty (qs := [(r 4 - 200#64, 8)]) (by region)
        (by simp only [↓readPut]; region),
      by rw [List.length_nil, Nat.zero_add]; omega, ?_, ?_⟩ with q h₂ last ⟨_, _, _, held⟩
  clear empty
  simp only [written, ↓readPut, subLiteral, addLiterals, BitVec.add_assoc, List.nil_append]
    at last held
  rw [Core.Sha.slice_changes (m := m) (qs := [(r 4 - 1064#64, 1064), (r 4 + 8#64, 56)])
    (by region) (by region)] at held
  x_run code
  x_call leads_sum (n := 0) (c := 32) (msg := slice m (r 0) n) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      GoDigest.stream_changes held (qs := [(r 4 - 200#64, 8), (r 4 - 160#64, 32)]) (by region)
        (by simp only [↓readPut]; region),
      by rw [Core.Sha.slice_length]; omega, ?_⟩ with q h₃ after ⟨_, _, _, bytes⟩
  x_run code
  x_return
  rw [← bytes]
  refine copied_words (k := 4) fun i lt => ?_
  interval_cases i <;> simp only [Nat.reduceMul, BitVec.add_zero, addLiterals, BitVec.add_assoc,
    readMemory]

end BtcLean.Impl.ISA.X86.GoSha256
