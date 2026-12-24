import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadShift

/-!
  # The empty suffix before an RV64 payload copy

  The cursor points at the first payload byte. The destination for
  the empty suffix is the address just past the planned payload.

  Checked claims:
  * The linked zero-byte move returns at the common size update.
  * Every inline signature reaches that update with the expected registers.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

variable {dst : Word}

/-- The checked zero-length shift leaves the source, cursor and
size intact at the common size update. -/
structure PayloadReady (r : Nat → Word) (ptr dst : Word) (n : Nat) (s t : State) : Prop where
  /-- The shift arrives at the linked memmove service, which copies zero bytes. -/
  call : ZeroMove (coreRV64BuildSignatureScriptBase + 138) builderFrame dst (dst + word n) s t
  /-- Both storage choices resume at the same size update. -/
  pc : t.pc = coreRV64BuildSignatureScriptBase + 138
  /-- The move and its immediate setup have no memory effects. -/
  mem : t.mem = s.mem
  /-- The builder still has its frame and signature interval. -/
  regs : PayloadRegs r ptr n t.regs
  /-- The cursor points just past the canonical header. -/
  cursor : t.regs 8 = dst

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A checked path through the shift setup can use the actual stub and
its resolved zero-byte response on either kind of storage. -/
theorem movePayload (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (trace : CheckedTrace permissions s v) (args : PayloadShift r s.mem ptr dst n v)
    (read : DataAccess permissions.readable dst 1)
    (write : DataAccess permissions.writable (dst + word n) 1) :
    ∃ back, PayloadReady r ptr dst n s back := by
  obtain ⟨entry, link, regs, cursor, dest, src, zero, mem⟩ := args
  obtain ⟨back, call, pc, same, keep⟩ := zeroMove ((image.trace trace).move size)
    entry link (by decide) regs.1.1 (by decide) src dest zero read write
  refine ⟨back, call.prepend trace, pc, same.trans mem, regs.after ?_,
    (keep 8 (by decide)).trans cursor⟩
  intro j hj
  exact keep j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; tauto)

/-- Every inline payload shifts an empty suffix after the single
header byte, including the case where the payload fills the object. -/
theorem AtCapacity.inline (h : AtCapacity signature ptr b u v)
    (head : AtHeader script signature array b y u)
    (size : script.length ≤ 10000) (short : signature.length ≤ 27) :
    ∃ back, PayloadReady b.regs ptr (pushObject + 1) signature.length v back := by
  have bound : signature.length ≤ 520 := by omega
  have pc := h.branch bound
  rw [ite_eq_left short] at pc
  have cursor := h.args.1
  rw [Spend.signatureHeader_length bound, ite_eq_left (by omega)] at cursor
  have image := head.image.trace h.trace
  obtain ⟨a, run, args⟩ := inlineShift
    (image.mapped size (imageIndex coreRV64BuildSignatureScriptBase) rfl (by decide +kernel))
    (executable .buildSignature (by decide +kernel)) h.regs cursor h.args.2.1
  rw [← pc] at run
  apply movePayload image size run args (access (by decide))
  refine writableAt ⟨Nat.mod_one _, Or.inl ?_⟩
  rw [BitVec.toNat_add, show (pushObject + 1).toNat = 30153 from rfl, word, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
