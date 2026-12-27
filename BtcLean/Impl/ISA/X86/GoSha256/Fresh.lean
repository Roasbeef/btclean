import BtcLean.Impl.ISA.X86.GoSha256.Sum

/-!
  # The Sum method of btcd's SHA-256 digest with a nil prefix on x86-64

  Without a prefix Sum asks the runtime for a new slice. That call is not part
  of this module.

  Checked claims:
  * `leads_ask`: the run comes to the entry of growslice with the hash in the
    frame, and asks for 32 bytes.
  * `leads_grown`: from the return of growslice the run goes to the caller, and
    the new slice has the hash.
-/

namespace BtcLean.Impl.ISA.X86.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {r u : Nat → Word} {f g : Flags}
  {fs : Word} {msg : List UInt8} {o : Word}

set_option maxRecDepth 65536

/-- Without a prefix the method asks for 32 bytes. -/
theorem leads_ask (prog : Program p m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : SumCall p m r msg) (ptr : r 3 = 0#64) (size : r 1 = 0#64) (cap : r 7 = 0#64) :
    Leads p lib ⟨9498080#64, r, f, m, fs⟩ fun t => t.pc = 4763296#64 ∧ t.fsBase = fs ∧
      readLE t.mem (r 4 - 232#64) 8 = 9498501#64 ∧ t.regs 4 = r 4 - 232#64 ∧
      t.regs 0 = 0#64 ∧ t.regs 3 = 32#64 ∧ t.regs 1 = 0#64 ∧ t.regs 7 = 32#64 ∧
      t.regs 6 = 10259712#64 ∧ SumStage p m r msg (put t.regs 4 (r 4 - 224#64)) t.mem := by
  refine (leads_hash prog keep call).bind fun ⟨_, u, g, h, _⟩ ⟨at_, base, u3, stage⟩ => ?_
  dsimp only at at_ base u3 stage
  subst at_ base
  obtain ⟨link, -, zeroLow, zeroHigh, stack, top, args, guard, flag, room, digest, stream, total,
    apart⟩ := call
  obtain ⟨prog, u4, kept, df, frame, start, len, max, hash, changes⟩ := stage
  have code := prog.methods .sha256Sum
  rw [ptr] at start
  rw [size] at len
  rw [cap] at max
  x_run code
  x_run code
  refine .done ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ‹_›, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  rotate_left 14
  · exact (Core.Sha.slice_changes (qs := [(r 4 - 232#64, 8)]) (by region) (by region)).trans hash
  all_goals x_fact

/-- The hash goes to the new slice. -/
theorem leads_grown (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (call : SumCall p m r msg) (size : r 1 = 0#64)
    (stage : SumStage p heap r msg u heap) (new : u 0 = o)
    (dst : Owned (reads p) (writes p) 1 (o, 32))
    (gap : List.Pairwise Apart [(r 4 - 864#64, 904), (o, 32)])
    (back : readLE heap (r 4) 8 = readLE m (r 4) 8) :
    Leads p lib ⟨9498501#64, u, g, heap, fs⟩ (Returned savedGo ⟨9498080#64, r, f, heap, fs⟩
      [(r 4 - 864#64, 864), (r 4 + 8#64, 32), (o, 32)] fun q out =>
        q 0 = o ∧ q 3 = u 3 ∧ q 1 = u 1 ∧ slice out o 32 = Sha256.sha256 msg) := by
  obtain ⟨link, -, zeroLow, zeroHigh, stack, top, args, guard, flag, room, digest, stream, total,
    -⟩ := call
  obtain ⟨prog, u4, kept, df, frame, ptr, len, max, hash, -⟩ := stage
  have code := prog.methods .sha256Sum
  rw [size] at len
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

end BtcLean.Impl.ISA.X86.GoSha256
