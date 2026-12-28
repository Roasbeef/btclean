import BtcLean.Crypto.Hash160
import BtcLean.Impl.ISA.X86.GoHash160.Call
import BtcLean.Impl.ISA.X86.GoRipemd160.Single
import BtcLean.Impl.ISA.X86.GoSha256.Single

/-!
  # btcd's Hash160 on x86-64

  Checked claims:
  * `leads_hash160`: Hash160 returns the RIPEMD-160 hash of the SHA-256 hash of
    the bytes at RAX in the frame of its caller.
-/

namespace BtcLean.Impl.ISA.X86.GoHash160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {n c : Nat}

set_option maxRecDepth 65536

/-- Hash160 returns the hash of the message. -/
theorem leads_hash160 (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : Call p m r n c) :
    Leads p lib ⟨7884928#64, r, f, m, fs⟩ (Returned savedGo ⟨7884928#64, r, f, m, fs⟩
      [(r 4 - 1192#64, 1192), (r 4 + 8#64, 32), (r 14 + 216#64, 1)] fun _ out =>
        slice out (r 4 + 8#64) 20 = Hash160.hash160 (slice m (r 0) n)) := by
  obtain ⟨link, df, zeroLow, zeroHigh, stack, top, args, guard, flag, room, src, count,
    cap, fits, small, total, apart, spare⟩ := call
  have code := prog.code .hash160Single
  x_run code
  rw [ite_eq_right (room.small (by decide))]
  x_run code
  x_call GoSha256.leads_single (n := n) (c := c) prog.sha keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ with q h₂ last first
  rw [Core.Sha.slice_changes (m := m) (x := r 0)
    (qs := [(r 4 - 1192#64, 1192), (r 4 + 8#64, 32)]) (by region) (by region)] at first
  x_run code
  refine leads_have (fun x => slice x (r 4 + 18446744073709551556#64) 32 =
    Sha256.sha256 (slice m (r 0) n)) ?_ fun copied => ?_
  · rw [← first]
    refine copied_words (k := 4) fun i lt => ?_
    interval_cases i <;> simp only [Nat.reduceMul, BitVec.add_zero, addLiterals,
      BitVec.add_assoc, readMemory]
  have area : Shown (reads p) 1 (r 4 + 18446744073709551556#64, 32) :=
    ⟨Nat.mod_one _, by dsimp only; region⟩
  x_call GoRipemd160.leads_single (n := 32) (c := 32) (‹Program p _›.ripemd) keep
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl, by decide, by decide, ?_, ?_⟩
    with q h₃ after second
  rw [(Core.Sha.slice_changes (x := r 4 + 18446744073709551556#64)
    (qs := [(r 4 - 128#64, 8)]) (by region) (by region)).trans copied] at second
  x_run code 113
  refine leads_have (fun x => slice x (r 4 + 18446744073709551588#64) 20 =
    Hash160.hash160 (slice m (r 0) n)) ?_ fun moved => ?_
  · rw [Hash160.hash160, ← second]
    refine copied_twenty ?_ ?_ ?_ <;> simp only [addLiterals, BitVec.add_assoc, readMemory]
  x_run code
  x_return
  rw [← moved]
  refine copied_twenty ?_ ?_ ?_ <;> simp only [addLiterals, BitVec.add_assoc, readMemory]

end BtcLean.Impl.ISA.X86.GoHash160
