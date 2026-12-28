import BtcLean.Impl.ISA.X86.GoSha1.Digest
import BtcLean.Impl.ISA.X86.GoSha1.SingleCall
import BtcLean.Impl.ISA.X86.GoSha1.Write

/-!
  # btcd's sha1.Sum on x86-64

  Checked claims:
  * `leads_single`: Sum returns the hash of the bytes at RAX in the frame of
    its caller.
-/

namespace BtcLean.Impl.ISA.X86.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {n c : Nat}

set_option maxRecDepth 65536

/-- Sum returns the hash of the message. -/
theorem leads_single (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : SingleCall p m r fs n c) :
    Leads p lib ⟨5868192#64, r, f, m, fs⟩ (Returned savedGo ⟨5868192#64, r, f, m, fs⟩
      [(r 4 - 584#64, 584), (r 4 + 8#64, 32)] fun _ out =>
        slice out (r 4 + 8#64) 20 = Sha1.sha1 (slice m (r 0) n)) := by
  obtain ⟨link, df, zeroLow, zeroHigh, stack, top, args, guard, room, slot, routine, src, count,
    cap, fits, small, total, apart, thread, spare⟩ := call
  have code := prog.methods .sha1Single
  have fips := prog.fips
  have fipsFixed := prog.fipsFixed
  have noFips := prog.noFips
  x_run code
  rw [ite_eq_right (room.large (k := 40) (by decide) (by decide))]
  x_run code
  x_run code 227
  refine leads_have (fun x => GoShortDigest.Stream .sha1 x (r 4 + 18446744073709551504#64) []) ?_
    fun empty => ?_
  · refine ⟨.initial fun i lt => ?_, ?_, ?_⟩
    · interval_cases i <;>
        simp only [Tokenizer.word, Nat.reduceMul, BitVec.add_zero, readMemory] <;> rfl
    · simp only [readMemory]
      rfl
    · simp only [readMemory]
      rfl
  x_run code
  x_call leads_write (n := n) (c := c) (msg := []) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      empty.changes (qs := [(r 4 - 176#64, 8)]) (by region)
        (by simp only [↓readPut]; region),
      by rw [List.length_nil, Nat.zero_add]; omega, ?_, ?_, ?_⟩ with q h₂ last ⟨_, _, _, held⟩
  clear empty
  simp only [written, ↓readPut, subLiteral, addLiterals, BitVec.add_assoc, List.nil_append]
    at last held
  rw [Core.Sha.slice_changes (m := m) (qs := [(r 4 - 584#64, 584), (r 4 + 8#64, 32)])
    (by region) (by region)] at held
  x_run code
  x_call leads_digest (msg := slice m (r 0) n) ‹_› keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      held.changes (qs := [(r 4 - 176#64, 8)]) (by region)
        (by simp only [↓readPut]; region),
      by rw [Core.Sha.slice_length]; omega, ?_, ?_⟩ with q h₃ after bytes
  x_run code 268
  refine leads_have (fun x => slice x (r 4 - 132#64) 20 = Sha1.sha1 (slice m (r 0) n)) ?_
    fun moved => ?_
  · rw [← bytes]
    refine copied_twenty ?_ ?_ ?_ <;>
      simp only [subLiteral, addLiterals, BitVec.add_assoc, readMemory]
  x_run code
  x_return
  rw [← moved]
  refine copied_twenty ?_ ?_ ?_ <;>
    simp only [subLiteral, addLiterals, BitVec.add_assoc, readMemory]

end BtcLean.Impl.ISA.X86.GoSha1
