import BtcLean.Impl.ISA.X86.GoSha256.DigestCall
import BtcLean.Impl.ISA.X86.HashBytes
import Mathlib.Tactic.FinCases

/-!
  # The start of btcd's SHA-256 digest on x86-64

  Checked claims:
  * `leads_reset`: after Reset the digest covers the empty message.
  * `leads_record`: the FIPS indicator changes only one byte of the goroutine.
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

/-- Reset stores the initial state. -/
theorem leads_reset (prog : Program p m) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (zeroLow : r 46 = 0#64) (zeroHigh : r 47 = 0#64) (top : Shown (reads p) 8 (r 4, 8))
    (digest : Owned (reads p) (writes p) 8 (r 0, 120)) (gap : Apart (r 4, 8) (r 0, 120))
    (variant : readLE m (r 0 + 112#64) 1 = 0#64) :
    Leads p lib ⟨9547200#64, r, f, m, fs⟩ (Returned savedGo ⟨9547200#64, r, f, m, fs⟩ [(r 0, 120)]
      fun _ heap => ShaStream.At heap (r 0) []) := by
  have code := prog.methods .sha256Reset
  x_run code
  x_run code
  x_return
  refine ⟨by decide, fun j => ?_, fun j lt => absurd lt (Nat.not_lt_zero _), ?_, ?_,
    GoDigest.byte_zero.mp ?_⟩
  · rw [Sha256.running_nil]
    fin_cases j <;>
      simp only [Tokenizer.word, Nat.reduceMul, BitVec.add_zero, readMemory] <;> rfl
  · change readLE _ (r 0 + 96#64) 8 = _
    simp only [readMemory]
    rfl
  · change readLE _ (r 0 + 104#64) 8 = _
    simp only [readMemory]
    rfl
  · rw [← variant]
    simp only [readMemory]

/-- The function notes that the hash function is an approved one. -/
theorem leads_record (prog : Program p m) (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 8 (r 4 - 24#64, 24)) (top : Shown (reads p) 8 (r 4, 8))
    (guard : Shown (reads p) 8 (r 14 + 16#64, 8)) (room : Room m r 24)
    (flag : Owned (reads p) (writes p) 1 (r 14 + 216#64, 1))
    (apart : List.Pairwise Apart [(r 4 - 24#64, 32), (r 14 + 16#64, 8), (r 14 + 216#64, 1)]) :
    Leads p lib ⟨9545024#64, r, f, m, fs⟩ (Returned savedGo ⟨9545024#64, r, f, m, fs⟩
      [(r 4 - 24#64, 24), (r 14 + 216#64, 1)] fun _ _ => True) := by
  have code := prog.methods .fipsRecord
  have get := prog.methods .fipsGet
  have set := prog.methods .fipsSet
  x_run code
  rw [ite_eq_right (room.small (by decide))]
  x_run code
  x_run get
  x_run code
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · x_run code
    x_run set
    x_run code
    x_return
  · x_run code
    x_return

end BtcLean.Impl.ISA.X86.GoSha256
