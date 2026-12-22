import RattleMemory

/-!
  # An indexed-load control in the linked btcd finality helper

  Changing the SIB scale from eight to four preserves the length and
  legality of the input-pointer load. With RAX equal to two and RCX
  zero the two loads select distinct aligned words.

  Checked claims:
  * The original and edited slices decode under both vendor settings.
  * A checker using the old operand rejects the changed scale.
  * Rebinding the instruction changes the register value.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open BtcLean.Impl.ISA.FinalityImages
open _root_.X86.Decode (Dialect)

private def rescaled := btcdAMD64.set! 114 0x81

private def scaled (d : Dialect) (code : Array Byte) (k : Nat) : Bool :=
  match decodeBytes d (code.extract 111 115).toList with
  | some i => memoryOK (.mov true (.reg 3) (.mem false (some 1) (some 0) k 0)) i
  | none => false

private def observe (code : Array Byte) : Option Word := do
  let (op, n) ← decodeAt code 111
  guard (n == 4)
  let s : State := {
    pc := btcdAMD64Entry + 111
    regs := fun g => if g = 0 then 2 else 0
    mem := fun a => if a = 16 then 1 else 0
    flags := .unknown
    fsBase := 0 }
  return (← execute op n s).regs 3

/-- Both decoders accept the legal rescaling. Rattle rejects the old
operand description, and the corresponding btclean execution gives
zero in RBX where the linked instruction gave one. -/
theorem btcd_scale_control :
    scaled intel btcdAMD64 3 = true ∧ scaled amd btcdAMD64 3 = true ∧
    scaled intel rescaled 3 = false ∧ scaled amd rescaled 3 = false ∧
    scaled intel rescaled 2 = true ∧ scaled amd rescaled 2 = true ∧
    observe btcdAMD64 = some 1 ∧ observe rescaled = some 0 := by
  decide +kernel

#assert_axioms btcd_scale_control

end BtcLean.Impl.ISA.X86.Rattle
