import BtcLean.Impl.ISA.MultisigMode

/-!
  # The engine for every call of btcd's opcodeCheckMultiSig on x86-64

  These facts about the engine do not depend on the operands. So they also hold
  for a stack that is too short for the opcode.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Call Mode)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The engine at the entry of the opcode, with its values in the memory
`start`. -/
structure Base (p : Permissions) (I : Word → Prop) (c : Call) (start : Memory) : Prop where
  /-- The engine can be read. -/
  engine : Span p.readable c.vm 440
  /-- All words of the engine but two are inputs. -/
  fixed : Span I c.vm 296 ∧ Span I (c.vm + 304) 72 ∧ Span I (c.vm + 384) 56
  /-- Numbers need not have their minimal encoding. -/
  lax : readLE start (c.vm + 312) 1 = 0
  /-- The script is a legacy script or belongs to a version-zero witness
  program. -/
  mode : Mode c start
  /-- There is no Taproot context. -/
  tap : readLE start (c.vm + 424) 8 = 0
  /-- The array and the capacity of the main stack. -/
  header : readLE start (c.vm + 288) 8 = c.main ∧ readLE start (c.vm + 304) 8 = word c.rows

end BtcLean.Impl.ISA.X86.Multisig
