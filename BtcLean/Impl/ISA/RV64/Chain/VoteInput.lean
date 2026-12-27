import BtcLean.Impl.ISA.RV64.Chain.Go.Given
import BtcLean.Impl.ISA.RV64.Chain.Go.InputCode
import BtcLean.Impl.ISA.RV64.Chain.VoteCode

/-!
  # The code for btcd's soft fork state is an input

  Checked claims:
  * `VoteInput.code`: the functions are loaded in each memory with the same inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The functions for `deploymentState` are loaded, and their addresses are inputs. -/
structure VoteInput (G : Program) (S : Given) : Prop where
  /-- The functions are loaded at the start. -/
  start : VoteCode G S.start
  /-- The jumps between distant functions. -/
  jumps : CodeInput S.I BtcdJumpsRV64.image
  /-- The functions for the state itself. -/
  votes : CodeInput S.I BtcdDeploymentRV64.image
  /-- The functions of block nodes. -/
  header : CodeInput S.I BtcdHeaderRV64.image
  /-- The functions of the block index. -/
  index : CodeInput S.I BtcdIndexRV64.image
  /-- The functions for the proof of work. -/
  work : CodeInput S.I BtcdWorkRV64.image
  /-- The functions for times. -/
  time : CodeInput S.I BtcdTimeRV64.image

/-- The functions are loaded in each memory with the same inputs. -/
theorem VoteInput.code {G : Program} {S : Given} {m : Memory} (h : VoteInput G S)
    (still : Still S.I S.start m) : VoteCode G m where
  jumps := h.start.jumps.still h.jumps still
  votes := h.start.votes.still h.votes still
  header := h.start.header.still h.header still
  index := h.start.index.still h.index still
  work := h.start.work.still h.work still
  time := h.start.time.still h.time still

end BtcLean.Impl.ISA.RV64.Chain
