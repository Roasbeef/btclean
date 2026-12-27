import BtcLean.Impl.ISA.BlockImages.GoSha256RV64
import BtcLean.Impl.ISA.RV64.GoMove.Move
import BtcLean.Impl.ISA.RV64.GoSha256.BlockEnds

/-!
  # btcd's SHA-256 functions in the RV64 program

  The methods of the digest call the block function and, through a jump,
  `runtime.memmove`.

  Checked claims:
  * The linked code stays in place after every change of writable bytes.
  * `leads_copy`: the jump leads to a copy of all bytes.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The code and the data of the hash functions in memory. -/
structure Program (p : Permissions) (m : Memory) : Prop where
  /-- The methods and the jumps are loaded. -/
  methods : Linked p GoSha256RV64.image m
  /-- The block function is loaded, and the round constants have their values. -/
  block : BlockData p m
  /-- The copy function of the runtime is loaded. -/
  move : Loaded p (GoMoveRV64.image .memmove) m

variable {p : Permissions} {lib : Library} {m heap : Memory} {r : Nat → Word} {n : Nat}

/-- The program stays in place. -/
theorem Program.frozen (h : Program p m) (keep : Frozen p m heap) : Program p heap :=
  ⟨fun k => (h.methods k).frozen keep, h.block.frozen keep, h.move.frozen keep⟩

/-- The jump to `runtime.memmove`. -/
theorem leads_copy (prog : Program p m) (link : (r 1).toNat % 2 = 0)
    (count : r 12 = BitVec.ofNat 64 n) (small : n < 2 ^ 63)
    (src : Shown p.readable 1 (r 11, n)) (dst : Owned p.readable p.writable 1 (r 10, n)) :
    Leads p lib ⟨3707824#64, r, m⟩ (GoReturned ⟨3707824#64, r, m⟩ [(r 10, n)] fun _ heap =>
      Copy m heap (r 10) (r 11) n) := by
  have code := prog.methods .fipsMoveJump
  have move := prog.move
  rv_run code
  exact (GoMove.leads_move (r := Btcd.RiscV.put r 31 533424#64) move link count small src
    dst).mono fun t done => ⟨done.pc, done.top, done.routine, done.changes, done.out⟩

end BtcLean.Impl.ISA.RV64.GoSha256
