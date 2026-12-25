import BtcLean.Impl.ISA.X86.HashDriverWriter
import BtcLean.Impl.ISA.X86.WireLends
import BtcLean.Impl.ISA.X86.WireTags

/-!
  # What the double hash of a signing copy needs on x86-64

  calcSignatureHash sees the double hash as one call. Behind it are
  DoubleHashRaw, the signing closure, the transaction serializer and the
  runtime calls that they make.

  Checked claims:
  * The needs also hold for a caller with more inputs and with the current
    memory.
-/

namespace BtcLean.Impl.ISA.X86.DoubleHash

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The code, the constants and the runtime calls. A library call may use `d`
bytes of stack, and a call of the digest may take `fee` from the heap. -/
structure Needs (p : Permissions) (lib : Library) (H : GoHeap) (d fee : Nat) (I : Word → Prop)
    (start : Memory) : Prop where
  /-- The transaction serializer. -/
  lends : Wire.Lends p lib H d fee I start
  /-- The signing closure and binary.Write. -/
  tags : Wire.Tags p I start
  /-- The code of DoubleHashRaw. -/
  code : ∀ t ∈ HashDriver.texts, Linked p I start t
  /-- The constants of DoubleHashRaw. -/
  data : ∀ t ∈ HashDriver.constants, Constant p I start t
  /-- The runtime allocates the digest. -/
  makes : GoType.Makes p lib H d

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {d fee : Nat} {g : Word}
  {I J : Word → Prop} {start m : Memory} {t : Word × Array (BitVec 8)}

/-- Linked code for a caller with more inputs. -/
theorem linked (f : GoFrame p H a g I start m) (sub : ∀ x, I x → J x) (h : Linked p I start t) :
    Linked p J m t := ⟨h.1, h.2.1.mono sub, h.now f⟩

/-- A constant for a caller with more inputs. -/
theorem constant (f : GoFrame p H a g I start m) (sub : ∀ x, I x → J x)
    (h : Constant p I start t) : Constant p J m t := ⟨h.1, h.2.1.mono sub, h.now f⟩

/-- The needs for a caller with more inputs. -/
theorem Needs.now (h : Needs p lib H d fee I start) (f : GoFrame p H a g I start m)
    (sub : ∀ x, I x → J x) : Needs p lib H d fee J m where
  lends := { h.lends with
    code := fun t mem => linked f sub (h.lends.code t mem)
    outer := fun t mem => linked f sub (h.lends.outer t mem)
    byte := constant f sub h.lends.byte
    cell := h.lends.cell.mono fun x mem => ⟨mem.1, sub x mem.2⟩ }
  tags := { h.tags with
    code := fun t mem => linked f sub (h.tags.code t mem)
    data := fun t mem => constant f sub (h.tags.data t mem) }
  code := fun t mem => linked f sub (h.code t mem)
  data := fun t mem => constant f sub (h.data t mem)
  makes := h.makes

end BtcLean.Impl.ISA.X86.DoubleHash
