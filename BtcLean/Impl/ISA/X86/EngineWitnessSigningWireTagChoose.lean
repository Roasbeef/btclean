import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagActive

/-!
  # The loaded x86-64 fast uint32 branch

  Checked claims:
  * The same descriptor selects the measured table cell and leaves all live arguments intact.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word} {origin : Memory}

/-- The active descriptor supplies both the hash read and the pointer
used next by the selected branch. The actual table contents set the PC. -/
theorem FastLive.choose (space : TxCopy.Buffers permissions body)
    (now : FastLive origin (hashAccess space.outputs.grant) method prior t.mem)
    (pc : t.pc = btcdAMD64BinaryFastBase + 115) (args : FastArgs t.regs) :
    ∃ u, CheckedTrace (hashAccess space.outputs.grant) t u ∧
      u.pc = btcdAMD64BinaryFastBase + 1145 ∧ u.regs 4 = t.regs 4 ∧
      u.regs 5 = t.regs 5 ∧ u.regs 14 = t.regs 14 ∧ u.fsBase = t.fsBase ∧
      u.regs 46 = t.regs 46 ∧ u.regs 47 = t.regs 47 ∧ FastArgs u.regs ∧ u.mem = t.mem := by
  have prev := wirePrior space
  have pool := now.held.data.pool
  have img := wireLoaded space pool.binaryFast
  obtain ⟨p, n, c, tab, recv, desc, arg⟩ := args
  obtain ⟨_, u, jump, addr, top, bp, thread, fs, l, h, ptr, len, cap, order,
      obj, typ, value, mem⟩ :=
    wireTagSelect (p := hashAccess space.outputs.grant) (r := t.regs) (f := t.flags)
      (fs := t.fsBase) img.1 img.2.1 (cloneRead prev (by decide)) (cloneRead prev (by decide))
      desc pool.uint32Hash pool.fastUint32Slot
  rw [← pc] at jump
  exact ⟨u, jump, addr, top, bp, thread, fs, l, h, ⟨ptr.trans p, len.trans n, cap.trans c,
    order.trans tab, obj.trans recv, typ.trans desc, value.trans arg⟩, mem⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
