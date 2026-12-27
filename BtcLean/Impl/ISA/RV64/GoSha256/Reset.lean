import BtcLean.Impl.ISA.GoDigest
import BtcLean.Impl.ISA.RV64.GoSha256.Program
import Mathlib.Tactic.FinCases

/-!
  # The start of btcd's SHA-256 digest on RV64

  Checked claims:
  * `leads_reset`: after Reset the digest covers the empty message
  * `leads_record`: the FIPS indicator changes only one byte of the goroutine
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word}

set_option maxRecDepth 65536

/-- Reset stores the initial state. -/
theorem leads_reset (prog : Program p m) (link : (r 1).toNat % 2 = 0)
    (digest : Owned p.readable p.writable 8 (r 10, 120))
    (variant : readLE m (r 10 + 112#64) 1 = 0#64) :
    Leads p lib ⟨4139648#64, r, m⟩ (GoReturned ⟨4139648#64, r, m⟩ [(r 10, 120)] fun _ heap =>
      ShaStream.At heap (r 10) []) := by
  have code := prog.methods .sha256Reset
  rv_run code
  rv_run code
  rv_go_return
  refine ⟨by decide, fun j => ?_, fun j lt => absurd lt (Nat.not_lt_zero _), ?_, ?_,
    GoDigest.byte_zero.mp ?_⟩
  · rw [Sha256.running_nil]
    fin_cases j <;> simp only [Tokenizer.word, readMemory] <;> rfl
  · change readLE _ (r 10 + 96#64) 8 = _
    simp only [readMemory]
    rfl
  · change readLE _ (r 10 + 104#64) 8 = _
    simp only [readMemory]
    rfl
  · rw [← variant]
    simp only [readMemory]

/-- The function notes that the hash function is an approved one. -/
theorem leads_record (prog : Program p m)
    (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 8 (r 2 - 16#64, 16))
    (guard : Shown p.readable 8 (r 27 + 16#64, 8)) (room : Room m r 16)
    (flag : Owned p.readable p.writable 1 (r 27 + 216#64, 1))
    (apart : List.Pairwise Apart [(r 2 - 16#64, 16), (r 27 + 16#64, 8), (r 27 + 216#64, 1)]) :
    Leads p lib ⟨4137408#64, r, m⟩ (GoReturned ⟨4137408#64, r, m⟩
      [(r 2 - 16#64, 16), (r 27 + 216#64, 1)] fun _ _ => True) := by
  have code := prog.methods .fipsRecord
  have get := prog.methods .fipsGet
  have set := prog.methods .fipsSet
  rv_run code
  refine leads_branch (fun _ => ?_) fun no => absurd (room.small (by decide)) no
  rv_run code
  rv_run get
  rv_run code
  refine leads_branch (fun _ => ?_) fun _ => ?_
  · rv_run code
    rv_run set
    rv_run code
    rv_go_return
  · rv_run code
    rv_go_return

end BtcLean.Impl.ISA.RV64.GoSha256
