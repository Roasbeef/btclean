import BtcLean.Impl.ISA.X86.EvalEqualLink

/-!
  # The x86-64 comparison request from the linked handler

  The equality handler branches twice before loading the original
  digest and commitment pointers. Only then does it push the link.

  Checked claims:
  * The checked depth and length tests reach the import stub with
    the two stack operands, byte count 20 and return address +18118.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

variable {array left right fn : Word}

/-- From the linked handler at +3342 the two represented operands
reach the actual CALL with the frame, stack and both bounds intact. -/
theorem request (image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript m)
    (ex : UserSpan p.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size)
    (top : r 4 = sp) (bp : r 5 = sp + 1840) (access : UserSpan p.readable sp 1848)
    (write : UserSpan p.writable (sp - 8) 8)
    (obj : readLE m (sp + 160#64) 8 = stack)
    (read : UserSpan p.readable stack 24)
    (head : Output.Header m stack array (array + 96) (array + 96))
    (slots : UserSpan p.readable array 96)
    (digest : Output.Header m (array + 48#64) left (left + 20) (left + 20))
    (commitment : Output.Header m (array + 72#64) right (right + 20) (right + 20)) :
    CheckedArrives p ⟨coreAMD64EvalScriptBase + 3342, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64MemcmpPLTBase ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧ t.regs dfSlot = r dfSlot ∧
      t.regs 3 = array + 96 ∧ t.regs 14 = array ∧ t.regs 7 = left ∧
      t.regs 6 = right ∧ t.regs 2 = 20 ∧
      t.mem = storeLE 8 m (sp - 8) (coreAMD64EvalScriptBase + 18118)) := by
  have a := region_mapped image 3342 64
  have ax := region_span ex (by decide +kernel : 3342 + 64 ≤ coreAMD64EvalScript.size)
  have b := region_mapped image 17729 39
  have bx := region_span ex (by decide +kernel : 17729 + 39 ≤ coreAMD64EvalScript.size)
  have c := region_mapped image 18104 14
  have cx := region_span ex (by decide +kernel : 18104 + 14 ≤ coreAMD64EvalScript.size)
  rw [← bounds_eq] at a ax
  rw [← loads_eq] at b bx
  rw [← invoke_eq] at c cx
  obtain ⟨init, ⟨pc, rs, fl, mem, seg⟩, first, addr, same, tls, rsp, fp, src, dir, endPtr,
      start, total⟩ := locate (fs := fs) (f := f) a ax bp access obj read head (by decide)
  dsimp only at addr same tls rsp fp src dir endPtr start total
  subst pc mem seg
  obtain ⟨_, ⟨pc, rs', fl', mem, seg⟩, second, addr, same, tls, rsp', fp', src', dir', endPtr',
      start', dst, data, len⟩ := operands (fs := fs) (f := fl) b bx start total slots
        digest commitment (by decide)
  dsimp only at addr same tls rsp' fp' src' dir' endPtr' start' dst data len
  subst pc mem seg
  obtain ⟨_, t, third, pc, thread, sp', bp', saved, df, last, basePtr, left', right', width,
      link⟩ := call (fs := fs) (f := fl') c cx (rsp'.trans (rsp.trans top)) len write
  rw [addZero] at first second third
  rw [addZero] at init
  exact ⟨init, t, (first.trans second).trans third, pc, thread, sp', bp'.trans (fp'.trans
    (fp.trans bp)), saved.trans (src'.trans src), df.trans (dir'.trans dir),
    last.trans (endPtr'.trans endPtr), basePtr.trans start', left'.trans dst, right'.trans data,
    width, link⟩

end BtcLean.Impl.ISA.X86.Eval.Equal
