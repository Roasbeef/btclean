import BtcLean.Impl.ISA.X86.SegwitHash

/-!
  # The code and the services of the BIP143 signature hash of btcd on x86-64

  A signature opcode in a version-zero witness program calls
  calcWitnessSignatureHashRaw. This function writes to a SHA-256 digest and
  calls the wire writers. Contracts take the place of the runtime, the digest
  and the wire writers.
-/

namespace BtcLean.Impl.ISA.X86.SegwitHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The code of calcWitnessSignatureHashRaw and of the functions that it
enters, without the code of DoubleHashRaw. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(here, btcdAMD64WitnessSignatureHash),
    (Segwit.here, btcdAMD64WitnessSignatureHashFunc),
    (btcdAMD64NewObjectBase, btcdAMD64NewObject),
    (btcdAMD64ShaWriteBase, btcdAMD64ShaWrite),
    (btcdAMD64WriteVarBytesBase, btcdAMD64WriteVarBytes)] ++ SegwitOutput.texts

/-- The code and the services. A call of the library needs `e` bytes of stack
and takes at most `fee` from the heap. -/
structure Tools (p : Permissions) (lib : Library) (H : GoHeap) (e fee : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- Permitted addresses are canonical. -/
  user : Canonical p
  /-- The code. -/
  texts : ∀ t ∈ texts, Linked p I start t
  /-- The code of DoubleHashRaw. -/
  driver : ∀ t ∈ HashDriver.texts, Linked p I start t
  /-- The constants of DoubleHashRaw. -/
  tables : ∀ t ∈ HashDriver.constants, Constant p I start t
  /-- The type descriptors. -/
  types : ∀ k : GoType, Constant p I start (k.base, k.image)
  /-- The allocator serves its calls. -/
  makes : GoType.Makes p lib H e
  /-- The digest serves its calls. -/
  sha : ShaCalls p lib H e fee
  /-- Every run of a wire writer appends the bytes of its argument. -/
  wire : WireRuns p lib H e fee I start

/-- The tools at a later time and with more inputs. -/
theorem Tools.now {p : Permissions} {lib : Library} {H : GoHeap} {e fee : Nat}
    {I J : Word → Prop} {start m : Memory} (h : Tools p lib H e fee I start)
    (sub : ∀ x, I x → J x) (same : ∀ x, I x → m x = start x) : Tools p lib H e fee J m := by
  have linked {t : Word × Array (BitVec 8)} (h : Linked p I start t) : Linked p J m t :=
    ⟨h.1, h.2.1.mono sub, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩
  have constant {t : Word × Array (BitVec 8)} (h : Constant p I start t) : Constant p J m t :=
    ⟨h.1, h.2.1.mono sub, fun i hi => (same _ (h.2.1.2 i hi)).trans (h.2.2 i hi)⟩
  exact { h with
    texts := fun t mem => linked (h.texts t mem)
    driver := fun t mem => linked (h.driver t mem)
    tables := fun t mem => constant (h.tables t mem)
    types := fun k => constant (h.types k)
    wire := h.wire.widen sub same }

end BtcLean.Impl.ISA.X86.SegwitHash
