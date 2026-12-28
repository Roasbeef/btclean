import BtcLean.Impl.ISA.RV64.GoSha256.SumStage

/-!
  # The result of the Sum method of btcd's SHA-256 digest on RV64

  Sum appends the hash to a slice. If the capacity is not enough, the Go runtime
  makes a new array.

  Checked claims:
  * `leads_sum`: with enough capacity the hash is behind the slice.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {n c : Nat}
  {msg : List UInt8}

set_option maxRecDepth 65536

/-- The slice has enough capacity for the hash. -/
theorem leads_place (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SumCall p m r msg) (stage : SumStage p m r msg u heap)
    (size : r 12 = BitVec.ofNat 64 n) (cap : r 13 = BitVec.ofNat 64 c) (fits : n + 32 ≤ c)
    (small : c < 2 ^ 63) (dst : Owned p.readable p.writable 1 (r 11 + BitVec.ofNat 64 n, 32))
    (gap : List.Pairwise Apart [(r 2 - 528#64, 528), (r 2 + 8#64, 32), (r 27 + 16#64, 8),
      (r 27 + 216#64, 1), (r 11 + BitVec.ofNat 64 n, 32)]) :
    Leads p lib ⟨4179600#64, u, heap⟩ (GoReturned ⟨4179256#64, r, m⟩
      [(r 2 - 528#64, 528), (r 2 + 8#64, 32), (r 27 + 216#64, 1),
        (r 11 + BitVec.ofNat 64 n, 32)] fun q out =>
        q 10 = r 11 ∧ q 11 = BitVec.ofNat 64 (n + 32) ∧ q 12 = r 13 ∧
          slice out (r 11 + BitVec.ofNat 64 n) 32 = Sha256.sha256 msg) := by
  obtain ⟨link, stack, args, guard, flag, room, digest, stream, total, -⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, len, max, hash, changes⟩ := stage
  have code := prog.methods .sha256Sum
  rw [size] at len
  rw [cap] at max
  rv_run code
  refine leads_branch (fun h => ?_) fun _ => ?_
  · exact absurd h (by clear * - fits small; bv_omega)
  rv_run code
  rv_go_call leads_copy (n := 32) ‹_› with q h after moved
  rv_run code
  rv_go_return
  refine ⟨trivial, (BitVec.ofNat_add n 32).symm, trivial, ?_⟩
  rw [← hash]
  rw [show r 2 + 18446744073709551440#64 = r 2 - 176#64 from
    (BitVec.sub_eq_add_neg (r 2) 176#64).symm] at moved
  exact (Core.Sha.slice_congr moved).trans
    (Core.Sha.slice_changes (qs := [(r 2 - 24#64, 24)]) (by region) (by region))

/-- Sum puts the hash behind a slice that has enough capacity. The digest does
not change. -/
theorem leads_sum (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SumCall p m r msg) (size : r 12 = BitVec.ofNat 64 n) (cap : r 13 = BitVec.ofNat 64 c)
    (fits : n + 32 ≤ c) (small : c < 2 ^ 63)
    (dst : Owned p.readable p.writable 1 (r 11 + BitVec.ofNat 64 n, 32))
    (gap : List.Pairwise Apart [(r 2 - 528#64, 528), (r 2 + 8#64, 32), (r 27 + 16#64, 8),
      (r 27 + 216#64, 1), (r 11 + BitVec.ofNat 64 n, 32)]) :
    Leads p lib ⟨4179256#64, r, m⟩ (GoReturned ⟨4179256#64, r, m⟩
      [(r 2 - 528#64, 528), (r 2 + 8#64, 32), (r 27 + 216#64, 1),
        (r 11 + BitVec.ofNat 64 n, 32)] fun q out =>
        q 10 = r 11 ∧ q 11 = BitVec.ofNat 64 (n + 32) ∧ q 12 = r 13 ∧
          slice out (r 11 + BitVec.ofNat 64 n) 32 = Sha256.sha256 msg) := by
  refine (leads_copied prog keep call).bind fun ⟨_, u, h⟩ ⟨at_, one⟩ => ?_
  cases at_
  refine (leads_hash keep call one).bind fun ⟨_, u, h⟩ ⟨at_, two⟩ => ?_
  cases at_
  exact leads_place keep call two size cap fits small dst gap

end BtcLean.Impl.ISA.RV64.GoSha256
