import BtcLean.Impl.ISA.X86.VerifyUnlockSigMarker
import BtcLean.Impl.ISA.X86.EvalSignatureLength

/-!
  # A resolved empty move from the active signature builder

  The one-byte and two-byte length paths reach different links.
  Both shifts move an empty suffix. The initial caller fixes the
  import address and the checked prefix preserves it.

  Checked claims:
  * The loader supplies the reached memmove target.
  * With the measured zero count, the existing copy responder
    preserves memory and returns to the actual saved link.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

/-- The reached zero count, valid pointers, concrete transfer and
return from one call at the active builder or insert helper. -/
structure BuilderShift (slot link src dst : Word) (stub back : State) : Prop where
  /-- The intact import points at the concrete service. -/
  resolved : Memmove.Resolved permissions 0 move stub.mem
  /-- The transfer follows the checked import stub. -/
  jump : CheckedTrace permissions stub { stub with pc := move }
  /-- The saved address is both readable and canonical. -/
  valid : UserSpan permissions.readable slot 8 ∧ link.toNat < 2 ^ 47
  /-- The stack has the required alignment at the actual entry. -/
  top : stub.regs 4 = slot ∧ slot.toNat % 16 = 8
  /-- The source and destination both point inside the script. -/
  pointers : stub.regs 6 = src ∧ stub.regs 7 = dst ∧
    UserSpan permissions.readable src 1 ∧ UserSpan permissions.writable dst 1
  /-- The shift count is zero. -/
  count : stub.regs 2 = 0
  /-- The saved return is the linked continuation. -/
  saved : readLE stub.mem slot 8 = link
  /-- The direction flag is clear at the reached call. -/
  incoming : stub.directionFlag = false
  /-- The original responder handles the reached call. -/
  reply : respond { stub with pc := move } = some back
  /-- The call satisfies the SysV copy contract at count zero. -/
  moved : Memmove.Moved (fun _ => True) 0 { stub with pc := move } back
  /-- The concrete copy preserves all bytes. -/
  mem : back.mem = stub.mem
  /-- The direction flag stays clear. -/
  direction : back.directionFlag = false

/-- The resolved import and a zero count yield the existing concrete
memmove reply with all original memory intact. -/
theorem BuilderShift.ofResolved
    (load : Memmove.Resolved permissions 0 move stub.mem) (df : stub.directionFlag = false)
    (pc : stub.pc = coreAMD64MemmovePLTBase)
    (top : stub.regs 4 = slot) (align : slot.toNat % 16 = 8)
    (access : UserSpan permissions.readable slot 8)
    (saved : readLE stub.mem slot 8 = link) (low : link.toNat < 2 ^ 47)
    (source : stub.regs 6 = src) (target : stub.regs 7 = dst)
    (read : UserSpan permissions.readable src 1)
    (write : UserSpan permissions.writable dst 1) (len : stub.regs 2 = 0) :
    ∃ back, BuilderShift slot link src dst stub back := by
  obtain ⟨image, ex, addr, value, ok⟩ := load
  have jump := Memmove.arrives (r := stub.regs) (fs := stub.fsBase) (f := stub.flags)
    image ex addr value ok
  rw [VectorFrame.zeroAdd, ← pc] at jump
  obtain ⟨reply, moved, same, clear⟩ := zeroCopy { stub with pc := move } rfl len
  exact ⟨_, ⟨image, ex, addr, value, ok⟩, jump, ⟨access, low⟩, ⟨top, align⟩,
    ⟨source, target, read, write⟩, len, saved, df,
    reply, moved, same, clear⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked route starting at the first marker preserves the resolved
slot and reaches the exact zero-count response at the given link. -/
theorem SignatureMarker.shift
    (h : SignatureMarker hash signature key array ptr address v u entry s t z out)
    (size : hash.length = 20) (path : CheckedTrace permissions out stub)
    (pc : stub.pc = coreAMD64MemmovePLTBase)
    (top : stub.regs 4 = slot) (align : slot.toNat % 16 = 8)
    (access : UserSpan permissions.readable slot 8)
    (saved : readLE stub.mem slot 8 = link) (low : link.toNat < 2 ^ 47)
    (source : stub.regs 6 = src) (target : stub.regs 7 = dst)
    (read : UserSpan permissions.readable src 1)
    (write : UserSpan permissions.writable dst 1) (len : stub.regs 2 = 0) :
    ∃ back, BuilderShift slot link src dst stub back := by
  have supply : Supply out.mem (issued out.mem) := ⟨rfl, h.source.memmove size⟩
  have load := (supply.path path).2
  exact BuilderShift.ofResolved load (path.direction.trans h.returned.direction)
    pc top align access saved low source target read write len

omit supplied in
/-- The response resumes at the original continuation with the
stack pointer restored and all required registers intact. -/
theorem BuilderShift.resumed (h : BuilderShift slot link src dst stub back) :
    back.pc = link ∧ back.regs 4 = slot + 8 ∧ back.fsBase = stub.fsBase ∧
      ∀ i, i ∈ [3, 5, 12, 13, 14, 15] → back.regs i = stub.regs i := by
  obtain ⟨pc, sp', tls, kept, _⟩ := h.moved.1
  change back.pc = readLE stub.mem (stub.regs 4) 8 at pc
  change back.regs 4 = stub.regs 4 + 8 at sp'
  rw [h.top.1, h.saved] at pc
  rw [h.top.1] at sp'
  exact ⟨pc, sp', tls, kept⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
