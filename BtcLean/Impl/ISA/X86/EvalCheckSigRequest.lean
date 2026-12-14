import BtcLean.Impl.ISA.X86.EvalCheckSigArguments

/-!
  # Checking the complete x86-64 CHECKSIG call

  The pop after a successful EQUALVERIFY leaves two items in a
  four-slot allocation. Follow the complete non-underflow branch to
  EvalChecksig. The frame fields here are the observed inputs, without
  any interpretation of the checker object.

  Checked claims:
  * The linked handler passes the two vector addresses, script range,
    execution data and flags to EvalChecksig.
  * The callee's stack is the exact result of the seven checked stores.
-/

namespace BtcLean.Impl.ISA.X86.Eval.CheckSig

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

/-- The checked handler on two items calls EvalChecksig with both
input vectors, the interpreter's frame fields and the recorded stack. -/
theorem request (image : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript m)
    (ex : UserSpan p.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (access : UserSpan p.readable sp 1848)
    (write : UserSpan p.writable sp 1848) (save : UserSpan p.writable (sp - 40) 40)
    (obj : readLE m (sp + 160#64) 8 = stack)
    (read : UserSpan p.readable stack 24)
    (head : Output.Header m stack array (array + 48) (array + 96)) :
    CheckedArrives p ⟨coreAMD64EvalScriptBase + 3420, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64EvalCheckSigBase ∧ t.mem = atCall m sp array ∧ t.fsBase = fs ∧
      t.regs 4 = sp - 40 ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = r 12 ∧
      t.regs 7 = array ∧ t.regs 6 = array + 24 ∧
      t.regs 2 = readLE m (sp + 88#64) 8 ∧ t.regs 1 = readLE m (sp + 144#64) 8 ∧
      t.regs 8 = readLE m (sp + 80#64) 8 ∧
      t.regs 9 = ((readLE m (sp + 104#64) 4).truncate 32).zeroExtend 64) := by
  have a := region_mapped image 3420 68
  have ax := region_span ex (by decide +kernel : 3420 + 68 ≤ coreAMD64EvalScript.size)
  have bx := region_span ex (by decide +kernel : 13627 + 77 ≤ coreAMD64EvalScript.size)
  rw [← bounds_eq] at a ax
  rw [← call_eq] at bx
  obtain ⟨init, ⟨pc, rs, fl, mem, seg⟩, first, addr, same, tls, rsp, fp, src, start,
      size⟩ := locate (fs := fs) (f := f) a ax bp access
        (Spend.xSlot write (by decide)) obj read head (by decide)
  dsimp only at addr same tls rsp fp src start size
  subst pc mem seg
  have b := region_mapped (preserve first image ex) 13627 77
  rw [← call_eq] at b
  have last : UserSpan p.writable (sp - 8) 8 := by
    simpa only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
      using save.field 32 8 (by decide)
  obtain ⟨_, ⟨pc, rs', fl', mem, seg⟩, second, loc, heap, tls, rsp', fp', saved', sig, key,
      flags, data, stop⟩ := prepare (fs := fs) (f := fl) b bx (fp.trans bp) (rsp.trans top)
        start size access (Spend.xSlot write (by decide)) last
  dsimp only at loc heap tls rsp' fp' saved' sig key flags data stop
  subst pc mem seg
  obtain ⟨_, t, third, pc, heap, tls, rsp'', fp'', arg, sig', key', flags', data', stop',
      script⟩ := invoke (fs := fs) (f := fl') (preserve second b bx) rfl bx fp' rsp' access save
  rw [addZero] at first second init
  refine ⟨init, t, (first.trans second).trans third, pc, heap, tls, rsp'', fp'',
    arg.trans (saved'.trans src), sig'.trans sig, key'.trans key,
    script.trans (preparedRead m sp array _ _ (by decide) (by decide)),
    stop'.trans (stop.trans (savedRead m sp array _ _ (by decide) (by decide))),
    data'.trans (data.trans (savedRead m sp array _ _ (by decide) (by decide))), ?_⟩
  rw [flags', flags]
  exact congrArg (fun v : Word => (v.truncate 32).zeroExtend 64)
    (savedRead m sp array _ _ (by decide) (by decide))

end BtcLean.Impl.ISA.X86.Eval.CheckSig
