import BtcLean.Impl.ISA.X86.LoopImageSteady
import BtcLean.Impl.ISA.X86.WitnessStartTools

/-!
  # The code of verifyWitnessProgram in btcd's script loop on x86-64

  Step calls verifyWitnessProgram after the script that leaves a witness program. This
  lists the code and the constants of the functions that only this call uses.

  Checked claims:
  * The image is still loaded in every memory with the same inputs, and more inputs do no
    harm.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The functions of the call. -/
def programCodes : List (Word × Array (BitVec 8)) :=
  [(btcdAMD64VerifyWitnessProgramBase, btcdAMD64VerifyWitnessProgram),
    (btcdAMD64Sha256Base, btcdAMD64Sha256), (KeyHash.here, btcdAMD64PayToPubKeyHashScript),
    (btcdAMD64NewObjectBase, btcdAMD64NewObject), (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice),
    (btcdAMD64MemmoveBase, btcdAMD64Memmove), (btcdAMD64GrowSliceBufBase, btcdAMD64GrowSliceBuf),
    (btcdAMD64MoveSliceNoScanBase, btcdAMD64MoveSliceNoScan)]

/-- The code and the constants of verifyWitnessProgram are loaded. They are inputs. -/
structure ProgramImage (p : Permissions) (I : Word → Prop) (m : Memory) : Prop where
  /-- The functions. -/
  codes : ∀ t ∈ programCodes, Linked p I m t
  /-- The type of an array of three bytes. -/
  header : Constant p I m (btcdAMD64Bytes3TypeBase, btcdAMD64Bytes3Type)
  /-- The type of a byte. -/
  byte : Constant p I m (btcdAMD64ByteTypeBase, btcdAMD64ByteType)

variable {p : Permissions} {I J : Word → Prop} {m heap : Memory}

/-- The image depends only on the inputs, and more inputs do no harm. -/
theorem ProgramImage.steady (h : ProgramImage p I m) (same : ∀ x, I x → J x ∧ heap x = m x) :
    ProgramImage p J heap where
  codes t mem := (h.codes t mem).steady same
  header := h.header.steady same
  byte := h.byte.steady same

end BtcLean.Impl.ISA.X86.Loop
