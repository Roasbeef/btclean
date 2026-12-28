import BtcLean.Impl.ISA.RV64.Chain.Go.InputCode
import BtcLean.Impl.ISA.RV64.Chain.Go.Given
import BtcLean.Impl.ISA.X86.Chain.VoteCode

/-!
  # The code for btcd's soft fork state is an input on x86-64

  Checked claims:
  * `Linked.still`: a family of images is loaded in each memory with the same inputs.
  * `VoteInput.code`: the functions are loaded in each memory with the same inputs.
-/

namespace BtcLean.Impl.ISA.X86.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (CodeInput)
open BtcLean.Impl.ISA.Symbolic

/-- The images are loaded in each memory with the same inputs. -/
theorem Linked.still {κ : Type} {p : Permissions} {images : κ → CodeImage} {I : Word → Prop}
    {start m : Memory} (h : Linked p images start) (own : CodeInput I images)
    (still : Still I start m) : Linked p images m := fun k => by
  obtain ⟨mapped, access⟩ := h k
  refine ⟨fun i lt => (still _ (own k _ ?_)).trans (mapped i lt), access⟩
  change ((images k).base + BitVec.ofNat 64 i - (images k).base).toNat < _
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact (Nat.mod_le _ _).trans_lt lt

end BtcLean.Impl.ISA.X86.Wide

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.RV64.Wide (CodeInput)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The functions for `deploymentState` are loaded, and their addresses are inputs. -/
structure VoteInput (G : Program) (S : Given) : Prop where
  /-- The functions are loaded at the start. -/
  start : VoteCode G S.start
  /-- The functions for the state itself. -/
  votes : CodeInput S.I BtcdDeploymentAMD64.image
  /-- The functions of block nodes. -/
  header : CodeInput S.I BtcdHeaderAMD64.image
  /-- The functions of the block index. -/
  index : CodeInput S.I BtcdIndexAMD64.image
  /-- The functions for the proof of work. -/
  work : CodeInput S.I BtcdWorkAMD64.image
  /-- The functions for times. -/
  time : CodeInput S.I BtcdTimeAMD64.image

/-- The functions are loaded in each memory with the same inputs. -/
theorem VoteInput.code {G : Program} {S : Given} {m : Memory} (h : VoteInput G S)
    (still : Still S.I S.start m) : VoteCode G m where
  votes := Linked.still h.start.votes h.votes still
  header := Linked.still h.start.header h.header still
  index := Linked.still h.start.index h.index still
  work := Linked.still h.start.work h.work still
  time := Linked.still h.start.time h.time still

end BtcLean.Impl.ISA.X86.Chain
