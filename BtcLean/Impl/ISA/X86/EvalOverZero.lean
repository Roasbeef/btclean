import BtcLean.Impl.ISA.X86.EvalOverFailure
import BtcLean.Impl.ISA.X86.EvalNopStart

/-!
  # OP_0 and 202 OP_NOPs in the x86-64 interpreter

  An initial OP_0 creates one 24-byte element and no payload.
  The first 201 counted operations leave that element unchanged.
  The next charge reaches the error branch.

  Checked claims:
  * The linked interpreter returns false and retains the empty
    vector for the caller's sized delete.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r regs : Nat → Word}
  {f : Flags} {m heap out : Memory} {base low sp fs err canary ret data stop buf fresh : Word}
  {n count : Nat} {op : UInt8} {response : State → Option State}
  {holds : Memory → Prop} {s t : State}

namespace Copy

/-- With MINIMALDATA off, OP_0 followed by 202 OP_NOPs returns
false with the operation count error after one allocation. -/
theorem returns_zeroOverLimit
    (prog : Program p m base sp fs err canary ret r data stop (0 :: List.replicate 202 97))
    (off : (r 2).truncate 32 &&& 64 = 0)
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : Resources p live m (base + 1094) sp low (r 7) fs canary)
    (empty : Output.Header m (r 7) 0 0 0)
    (separate : Eval.Outside err (r 9) (r 7) 24)
    (inputs : NopInputs p live m r base low sp err data
      (0 :: List.replicate 202 97 : List UInt8).length)
    (runtime : StackCopy.Runtime p live response (base + 1094 + -0x677e6) (low + 16)
      ⟨base, r, f, m, fs⟩) :
    ∃ before after fresh,
      Via p live response (base + 1094) low fresh ⟨base, r, f, m, fs⟩ before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
      CheckedStep p before after ∧ StackMove.Allocation live p fresh ∧
      CountFailure (fun heap => Output.Header heap fresh 0 0 0)
        live r m low sp fs err ret fresh after := by
  obtain ⟨s, fresh, via, alloc, pc, tls, regs, frame, cursor, count⟩ :=
    startNops (f := f) prog (by simp) off reserved env empty separate inputs.reader runtime
  have site : ItemSite (fun heap => Output.Header heap fresh 0 0 0)
      p live r m base low sp fs err ret data stop fresh 0 s :=
    ⟨pc, tls, regs, frame.toItem, cursor, count⟩
  have intact {heap : Memory} (item : Output.Header heap fresh 0 0 0) :
      Output.Header (countError heap err) fresh 0 0 0 :=
    item.after fun i hi =>
      countError_read (fun nz => (alloc.apart (reserved.status nz).1).flip.field i 8 hi)
  obtain ⟨before, after, path, dec, step, done⟩ :=
    site.returns_overLimit prog reserved (env.loopAccess reserved alloc) inputs intact
  exact ⟨before, after, fresh, via.append path, dec, step, alloc, done⟩

end Copy

end BtcLean.Impl.ISA.X86.Eval
