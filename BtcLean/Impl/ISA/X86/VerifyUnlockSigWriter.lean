import BtcLean.Impl.ISA.X86.VerifyUnlockSigDirect

/-!
  # The actual signature at the payload loop

  The original owned vector supplies the bytes and readable bounds.
  The one-past pointer is representable even for a full element.

  Checked claims:
  * The completed header path preserves the nonwrapping source range.
  * The concrete zero shift recovers the +150 register assignments.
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

/-- The actual builder registers at the common +150 continuation
identify both the end of the header and the input signature range. -/
structure PayloadWriter (signature : List UInt8) (ptr data : Word) (back : State) : Prop where
  /-- Execution resumes at the first instruction after the zero shift. -/
  pc : back.pc = coreAMD64BuildSignatureScriptBase + 150
  /-- The caller's stack pointer and thread base survive. -/
  frame : back.regs 4 = builderSP ∧ back.fsBase = 0x6000
  /-- The ABI response clears the direction flag. -/
  direction : back.directionFlag = false
  /-- The script object and destination cursor are distinct registers. -/
  target : back.regs 3 = pushObject ∧
    back.regs 5 = data + word (Spend.signatureHeader signature).length
  /-- The source is the same signature, including its final byte. -/
  source : back.regs 12 = ptr ∧ back.regs 14 = word signature.length ∧
    back.regs 15 = ptr + word signature.length

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The concrete stack allocation supplies a readable, nonwrapping
source vector containing all bytes of the selected signature. -/
theorem SignatureHeader.input
    (h : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (bound : signature.length ≤ 520) :
    UserSpan permissions.readable ptr signature.length ∧
      Core.ScriptRange y.mem ptr (ptr + word signature.length) signature ∧
      ∀ a k, Span live a k → DisjointRead a k ptr signature.length := by
  have fresh := h.stack.storage.2.1.fresh
    (show (ptr, signature) ∈ [(ptr, signature), (address, key)] by simp)
  have stop := fresh.2.2.2.1
  obtain ⟨_, _, _, _, source, _⟩ := h.payload bound
  refine ⟨fresh.1.2.1, ⟨?_, by omega, source.2⟩, fun _ _ live => (fresh.apart live).flip⟩
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : signature.length < 2 ^ 64),
    Nat.mod_eq_of_lt stop]

omit supplied in
/-- The actual zero-count response on the direct branch restores
the builder frame and the complete signature payload arguments. -/
theorem DirectShift.writer
    (shift : DirectShift signature stub back)
    (call : PayloadCall signature ptr x stub) (short : signature.length ≤ 27) :
    PayloadWriter signature ptr pushObject back := by
  have request := call.request
  dsimp only at request
  rw [ite_eq_left short] at request
  obtain ⟨pc, top, tls, keep⟩ := BuilderShift.resumed shift
  refine ⟨pc, ⟨top, tls.trans call.tls⟩, shift.direction,
    ⟨(keep 3 (by decide)).trans call.object, (keep 5 (by decide)).trans request.2.1⟩,
    (keep 12 (by decide)).trans call.source.1,
    (keep 14 (by decide)).trans call.source.2.1,
    (keep 15 (by decide)).trans call.source.2.2⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
