import BtcLean.Impl.ISA.X86.VerifyUnlockSigProgress

/-!
  # The measured OP_PUSHDATA1 byte reaches a second insert

  The first insert left RBX at the direct script and RBP at the
  signature vector. The next call passes the count by reference
  in the adjacent stack byte.

  Checked claims:
  * The checked call passes the end of a one-byte direct script.
  * The helper reaches the same empty shift with the new pointers.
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

/-- The second nested insert uses the same script and stack with a
different reference byte and continuation. -/
structure SecondSite (n : Nat) (array : Word) (out x : State) : Prop where
  /-- The builder reaches this call by checked instructions. -/
  trace : CheckedTrace permissions out x
  /-- The nested call enters the installed insert image. -/
  pc : x.pc = coreAMD64PrevectorInsertBase
  /-- The thread base still supplies the stack guard. -/
  tls : x.fsBase = 0x6000
  /-- The link lies immediately below the builder's frame. -/
  top : x.regs 4 = builderSP - 8
  /-- The builder keeps its two live pointers across the call. -/
  args : x.regs 3 = pushObject ∧ x.regs 5 = array
  /-- The insertion point is the old end. -/
  dst : x.regs 7 = pushObject
  /-- The low length byte is passed by reference. -/
  ref : x.regs 6 = pushObject + 1 ∧ x.regs 2 = builderSP + 5
  /-- The caller stored that byte and the nested return link. -/
  mem : x.mem = Eval.Signature.secondSaved out.mem builderSP n
  /-- The direct count is still one. -/
  count : readLE x.mem (pushObject + 28) 4 = 1

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The two middle bounds select and execute the call at +358 from
the measured first insertion return. -/
theorem SignatureMarker.second
    (h : SignatureMarker hash signature key array ptr address v u entry s t z out)
    (lo : 75 < signature.length) (hi : signature.length ≤ 255) :
    ∃ x, SecondSite signature.length array out x := by
  have pc : out.pc = coreAMD64BuildSignatureScriptBase + 317 := by
    rw [h.returned.pc, continuation, ite_eq_right (by omega), ite_eq_left hi]
  obtain ⟨slot, begin, last, count, fs⟩ := h.bounds
  have gap : DisjointRead (builderSP + 5) 1 (pushObject + 28) 4 :=
    separate (by decide) (by decide) (by decide)
  obtain ⟨_, x, steps, target, tls, mem, top, obj, arr, dst, pos, ref⟩ :=
    Eval.Signature.secondCall (f := out.flags) (fs := out.fsBase) (script := pushObject) h.image
      h.start.start.exec h.returned.top h.args.1 h.args.2 slot begin last count
      (readable (by decide)) (writable (by decide) (by decide))
      (writable (by decide) (by decide)) gap
  rw [← pc] at steps
  refine ⟨x, steps, target, tls.trans fs, top, ⟨obj, arr⟩, dst, ⟨pos, ref⟩, mem, ?_⟩
  rw [mem, Eval.Signature.secondSaved,
    DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
    gap.read_store, count]

/-- The second insertion reaches a zero-byte move from byte one to
byte two, preserving the marker and length argument. -/
theorem SignatureMarker.secondShift
    (h : SignatureMarker hash signature key array ptr address v u entry s t z out)
    (size : hash.length = 20) (atCall : SecondSite signature.length array out x) :
    ∃ stub, CheckedTrace permissions x stub ∧ AtShift insertSP 1 x stub := by
  have ex := h.start.arguments.2.1
  exact request (sp := insertSP) (n := 1)
    (Eval.preserve atCall.trace (h.source.insertCode size) ex)
    ex atCall.pc atCall.top (writable (by decide) (by decide)) (writable (by decide) (by decide))
    (by rw [atCall.ref.1, atCall.dst]; rfl) (by decide)
    (by rw [atCall.dst]; exact atCall.count)
    (by rw [atCall.dst]; exact readable (by decide))
    (by rw [atCall.tls]; exact readable (by decide))
    (by rw [atCall.dst]; exact separate (by decide) (by decide) (by decide))
    (by rw [atCall.tls]; exact separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
