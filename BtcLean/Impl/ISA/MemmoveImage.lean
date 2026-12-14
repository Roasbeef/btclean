/-!
  # The x86-64 Core memmove import

  Verification/ISA binds the jump slot to the dynamic relocation
  and extracts the stub from the executable load segment.
-/

namespace BtcLean.Impl.ISA.SpendImages

/-- Linked address of the dynamic memmove jump slot. -/
def coreAMD64MemmoveSlot : BitVec 64 := 0xfbefe8

/-- Linked address of memmove@plt. -/
def coreAMD64MemmovePLTBase : BitVec 64 := 0x5a240

/-- File-backed bytes of memmove@plt in increasing address order. -/
def coreAMD64MemmovePLT : Array (BitVec 8) := #[
    0xff, 0x25, 0xa2, 0x4d, 0xf6, 0x00, 0x68, 0x21, 0x01, 0x00, 0x00, 0xe9,
    0xd0, 0xed, 0xff, 0xff]

end BtcLean.Impl.ISA.SpendImages
