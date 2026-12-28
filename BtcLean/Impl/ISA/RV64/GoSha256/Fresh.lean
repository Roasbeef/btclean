import BtcLean.Impl.ISA.RV64.GoSha256.Sum

/-!
  # The Sum method of btcd's SHA-256 digest with a nil prefix on RV64

  Without a prefix Sum asks the runtime for a new slice. That call is not part
  of this module.

  Checked claims:
  * `leads_ask`: the run comes to the entry of growslice with the hash in the
    frame, and asks for 32 bytes.
  * `leads_grown`: from the return of growslice the run goes to the caller, and
    the new slice has the hash.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core.Sha (slice)
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {o : Word}
  {msg : List UInt8}

set_option maxRecDepth 65536

/-- Without a prefix the method asks for 32 bytes. -/
theorem leads_ask (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SumCall p m r msg) (ptr : r 11 = 0#64) (size : r 12 = 0#64) (cap : r 13 = 0#64) :
    Leads p lib ⟨4179256#64, r, m⟩ fun t => t.pc = 517136#64 ∧ t.regs 1 = 4179638#64 ∧
      t.regs 10 = 0#64 ∧ t.regs 11 = 32#64 ∧ t.regs 12 = 0#64 ∧ t.regs 13 = 32#64 ∧
      t.regs 14 = 4923872#64 ∧ SumStage p m r msg t.regs t.mem := by
  refine (leads_copied prog keep call).bind fun ⟨_, u, h⟩ ⟨at_, one⟩ => ?_
  cases at_
  refine (leads_hash keep call one).bind fun ⟨pc, u, h⟩ ⟨at_, two⟩ => ?_
  dsimp only at at_ two
  subst at_
  obtain ⟨link, stack, args, guard, flag, room, digest, stream, total, -⟩ := call
  obtain ⟨prog, u2, u27, ra, start, len, max, hash, changes⟩ := two
  have code := prog.methods .sha256Sum
  have jump := prog.methods .fipsGrowJump
  rw [ptr] at start
  rw [size] at len
  rw [cap] at max
  rv_run code
  rv_run code
  rv_run jump
  refine .done ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ‹_›, ?_, ?_, ?_, ?_, ?_, ?_, hash, changes⟩
  all_goals dsimp only
  all_goals rv_fact

/-- The hash goes to the new slice. -/
theorem leads_grown (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (call : SumCall p m r msg) (size : r 12 = 0#64)
    (stage : SumStage p heap r msg u heap) (new : u 10 = o)
    (dst : Owned p.readable p.writable 1 (o, 32))
    (gap : List.Pairwise Apart [(r 2 - 528#64, 528), (r 2 + 8#64, 32), (o, 32)]) :
    Leads p lib ⟨4179638#64, u, heap⟩ (GoReturned ⟨4179256#64, r, heap⟩
      [(r 2 - 528#64, 528), (r 2 + 8#64, 32), (o, 32)] fun q out =>
        q 10 = o ∧ q 11 = u 11 ∧ q 12 = u 12 ∧ slice out o 32 = Sha256.sha256 msg) := by
  obtain ⟨link, stack, args, guard, flag, room, digest, stream, total, -⟩ := call
  obtain ⟨prog, u2, u27, ra, ptr, len, max, hash, -⟩ := stage
  have code := prog.methods .sha256Sum
  rw [size] at len
  rv_run code
  rv_go_call leads_copy (n := 32) ‹_› with q h after moved
  rv_run code
  rv_go_return
  refine ⟨trivial, trivial, trivial, ?_⟩
  rw [← hash]
  rw [show r 2 + 18446744073709551440#64 = r 2 - 176#64 from
    (BitVec.sub_eq_add_neg (r 2) 176#64).symm] at moved
  exact (Core.Sha.slice_congr moved).trans
    (Core.Sha.slice_changes (qs := [(r 2 - 24#64, 24)]) (by region) (by region))

end BtcLean.Impl.ISA.RV64.GoSha256
