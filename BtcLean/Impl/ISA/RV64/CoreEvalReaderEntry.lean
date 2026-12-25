import BtcLean.Impl.ISA.RV64.CoreEvalTokenCall
import BtcLean.Impl.ISA.RV64.GetOpVector

/-!
  # The entry of the token reader in RV64 EvalScript

  The proof of GetScriptOp asks for the places that it may write, the
  script and the stack guard.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word State put DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages

/-- The writable places of one call. -/
def tokenArea (sp : Word) : Area :=
  ⟨sp + 18446744073709551504#64, sp + 208#64, sp + 204#64⟩

/-- The registers that the reader restores at the end. It keeps the address
of the stack guard in S2. -/
def tokenRegs (u : State) : Nat → Word :=
  put u.regs 18 (GetOp.guardAddress coreRV64GetOpBase u.mem)

/-- What the proofs of the reader's parts need at its entry. -/
structure ReaderEntry (p : Permissions) (sp ptr cell : Word) (bytes : List UInt8) (u : State) :
    Prop where
  /-- The writable places. -/
  area : GetOp.area u.regs = tokenArea sp
  /-- The arguments and the script. -/
  entry : (GetOp.area u.regs).Entry 112 coreRV64GetOpBase coreRV64GetOp u.mem ptr (u.regs 11) bytes
  /-- The pointer to the guard is not in the reader's frame. -/
  got : DisjointRead (GetOp.area u.regs).sp 112 (coreRV64GetOpBase + 0x6b153e) 8
  /-- The address of the guard. -/
  cell : GetOp.guardAddress coreRV64GetOpBase u.mem = cell
  /-- The reader does not write to the guard. -/
  guard : (GetOp.area u.regs).Clear 112 (GetOp.guardAddress coreRV64GetOpBase u.mem) 8
  /-- All accesses are allowed. -/
  access : GetOp.ReaderAccess p coreRV64GetOpBase u.regs u.mem ptr bytes.length

end BtcLean.Impl.ISA.RV64.CoreEval
