import BtcLean.Impl.ISA.X86.CheckSchnorrFrame
import BtcLean.Impl.ISA.X86.SchnorrHashFrame
import BtcLean.Impl.ISA.X86.SchnorrHashStage
import BtcLean.Impl.ISA.X86.XOnlyCtor
import BtcLean.Impl.ISA.X86.XOnlyVerifyBlocks

/-!
  # The code and the stack of x86-64 CheckSchnorrSignature

  The function calls the constructor of the key, the BIP341 hash function
  and the method of the key. Each callee uses a part of one stack block.

  Checked claims:
  * The code survives every write to a writable range.
  * The block provides the frame of each callee and the stack below it.
-/

namespace BtcLean.Impl.ISA.X86.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Service)

/-- The stack block with the return link and the two arguments on the
stack. The deepest callee is the method of the key when the caching checker
calls it. It has 48 KiB below its frame. -/
abbrev block : Word × Nat := (18446744073709502232#64, 49560)

/-- The part of the block that the function may write. -/
abbrev owned : Word × Nat := (block.1, 49536)

/-- The linked code outside libsecp256k1. -/
structure Texts (p : Permissions) (m : Memory) : Prop where
  /-- The function itself. -/
  check : Text p m
  /-- The constructor of the key. -/
  ctor : XOnly.CtorText p m
  /-- The BIP341 hash function. -/
  hash : Mapped SchnorrHash.routine.base SchnorrHash.routine.code m ∧
    UserSpan p.executable SchnorrHash.routine.base SchnorrHash.routine.code.size
  /-- The method of the key. -/
  verify : XOnly.VerifyText p m
  /-- The services that hash and copy. -/
  services : ∀ k : Service, Mapped k.base k.code m ∧ UserSpan p.executable k.base k.code.size

variable {p : Permissions} {sp d : Word} {m heap : Memory} {rs : List (Word × Nat)}

/-- The code survives writes to writable ranges. -/
theorem Texts.after (h : Texts p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : Texts p heap := by
  have next {b : Word} {code : Array (BitVec 8)}
      (h : Mapped b code m ∧ UserSpan p.executable b code.size) :
      Mapped b code heap ∧ UserSpan p.executable b code.size :=
    ⟨keep.mapped (fun r mem => Eval.WitnessHash.codeAway (own r mem) h.2) h.1, h.2⟩
  exact ⟨next h.check, next h.ctor, next h.hash, next h.verify, fun k => next (h.services k)⟩

/-- A frame at an offset divisible by 16 is aligned. -/
theorem even (room : Room p sp) (fit : d.toNat % 16 = 0) : (sp + d).toNat % 16 = 0 := by
  have := room.aligned
  rw [BitVec.toNat_add]
  omega

/-- The stack of a callee of libsecp256k1 whose frame starts at offset
`d`. -/
theorem callee (room : Room p sp) {size above : Nat} (fit : d.toNat % 16 = 0)
    (read : (d + XOnly.low.1 + BitVec.ofNat 64 49384).toNat + (49160 + size + above) ≤ 49560)
    (write : (d + XOnly.low.1 + BitVec.ofNat 64 49384).toNat + (49160 + size) ≤ 49536) :
    XOnly.Room p (sp + d) size above := by
  refine ⟨even room fit, ?_, ?_⟩
  · rw [XOnly.low_eq, BitVec.add_assoc]
    exact room.load _ _ read
  · rw [XOnly.low_eq, BitVec.add_assoc]
    exact room.store _ _ write

/-- The environment of the hash function. -/
theorem hashEnv (room : Room p sp) (texts : Texts p m) (fit : d.toNat % 16 = 0)
    (write : (d + Eval.WitnessHash.below.1 + BitVec.ofNat 64 49384).toNat + 4528 ≤ 49536) :
    Hasher.Env SchnorrHash.routine p (sp + d) m := by
  refine ⟨texts.hash, texts.services, even room fit, ?_, ?_⟩
  · rw [BitVec.add_assoc]
    exact room.load _ _ (write.trans (by decide))
  · rw [BitVec.add_assoc]
    exact room.store _ _ write

end BtcLean.Impl.ISA.X86.CheckSchnorr
