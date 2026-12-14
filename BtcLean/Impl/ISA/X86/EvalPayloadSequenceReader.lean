import BtcLean.Impl.ISA.X86.EvalPayloadSequenceRuntime

/-!
  # Calling the x86-64 reader from a sequence checkpoint

  The current payload need not fill the existing buffer. The checked
  call preserves both pointers in the vector while passing a separate
  iterator for the remaining script.

  Checked claims:
  * The checked CALL at the head of the iteration preserves both ends.
  * The reader may reuse or replace the buffer, returning to +533 with
    both saved registers and every other stack allocation preserved.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays)
open StackItems (Items Owned withItems withRegion Contents)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}

variable {suffix : List UInt8} {start loop call : State} {finish cursor : Word}

namespace Sequence

/-- The linked CALL uses the reader's actual end pointer and allocation limit. -/
theorem Point.invoke {program : List UInt8}
    (state : Point p live r m low sp fs err ret stop array count items buf cap
      (base + 490) cursor n bytes loop)
    (prog : Program p m base sp fs err canary ret r data stop program)
    (image : Mapped base coreAMD64EvalScript loop.mem)
    (endAt : EndAt loop.mem (r 6) stop) (view : ScriptRange loop.mem cursor stop (op :: tail))
    (reader : Reader p loop.mem base sp fs cursor (op :: tail).length) :
    CheckedArrives p loop
      (fun call => SecondCall base sp fs cursor stop buf cap (op :: tail) loop call
        (buf + word bytes.length)) := by
  obtain ⟨pc, rs, fl, out, thread⟩ := loop
  obtain ⟨site, tls, ⟨top, bp, obj⟩, frame, _, _, vec, iter, _⟩ := state
  dsimp only at site tls top bp obj frame iter vec image endAt view reader
  subst pc thread
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped image 0 2048
  have ex := region_span prog.ready.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  obtain ⟨valid, regs, flags, trace, child, last, it, dst, src, saved, script, area,
      entry, link, clear, hdr, writes⟩ :=
    reader.enterWith (f := fl) code prog.access top bp frame.refs
      (by rw [obj]; exact endAt) (by rw [obj]; exact prog.size) (by rw [obj]; exact prog.ptr)
      ex view iter vec.1
  exact ⟨valid, _, trace, ⟨rfl, child, it, last, dst, src, rfl, rfl, saved.trans bp.symm, script⟩,
    area, entry, link, clear, hdr, writes⟩

/-- The existing reader's success path returns to the checked link, with
a fresh buffer exactly when the previous capacity was insufficient. -/
theorem readToken
    (args : SecondCall base sp fs cursor stop buf cap (op :: tail) loop call finish)
    (path : CheckedTrace p loop call)
    (env : Inputs p live loop.mem r base sp low fs err canary cursor (op :: tail).length)
    (reader : Reader p loop.mem base sp fs cursor (op :: tail).length)
    (view : ScriptRange loop.mem cursor stop (op :: tail))
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (script : DisjointRead sp 1848 cursor (op :: tail).length)
    (safe : DisjointRead sp 1848 (fs + 40) 8)
    (target : (base + 533).toNat < 2 ^ 47)
    (fresh : DataAllocation live p buf cap)
    (runtime : cap < (Output.payload (op :: tail)).length →
      Growth p live response base sp low buf cap call)
    (regs : Live sp (r 6) loop.regs)
    (parse : Script.Token.read op tail = some (token, rest)) :
    ∃ dest t, SecondPath p live response base sp low buf cap dest token.data.length call t ∧
      t.pc = base + 533 ∧ t.fsBase = fs ∧ Live sp (r 6) t.regs ∧
      ReadKeeps live low sp loop.mem t.mem ∧ t.regs 0 = 1 ∧
      readLE t.mem (sp + 180#64) 4 = word token.opcode.toNat ∧
      readLE t.mem (sp + 184#64) 8 = cursor + word token.byteSize ∧
      DataAllocation live p dest (max cap token.data.length) ∧
      Output.Holds t.mem (sp + 288#64) dest (dest + word (max cap token.data.length))
        token.data := by
  obtain ⟨before, t, route, dec, step, addr, tls, restored, keep, read, result⟩ :=
    SecondCall.read args path env reader access write script safe target fresh runtime
  obtain ⟨_, bp, obj⟩ := regs
  obtain ⟨⟨_, child, it, _, dst, vec, _, _, rbp, scriptReg⟩, area, _, link, _, _, push⟩ := args
  rw [area, vec] at keep
  rw [it, dst, ReadResult, Scan.read, parse] at read
  have kept := readKeeps env.copy.depth push fresh keep
  have saved : Live sp (r 6) t.regs := by
    obtain ⟨top, _, frame, script, _⟩ := restored
    exact ⟨by rw [top, child, BitVec.sub_add_cancel], frame.trans (rbp.trans bp),
      script.trans (scriptReg.trans obj)⟩
  have payload : Output.payload (op :: tail) = token.data := by
    rw [Output.payload, Scan.read, parse]
  unfold GetOp.VectorPath at route
  rw [payload] at route result runtime
  by_cases fits : token.data.length ≤ cap
  · rw [ite_eq_left fits] at route
    rw [max_eq_left fits]
    rw [ite_eq_left fits, vec] at result
    exact ⟨buf, t, ⟨before, by rw [ite_eq_left fits]; exact ⟨rfl, route⟩, dec, step⟩,
      addr.trans link, tls, saved, kept, read.1, read.2.1, read.2.2, fresh, result⟩
  rw [ite_eq_right fits] at route
  rw [ite_eq_right fits, vec] at result
  obtain ⟨dest, _, vector⟩ := result
  rw [vector.1.1] at route
  have large := Nat.lt_of_not_le fits
  have bound := payloadBound view
  rw [payload] at bound
  obtain ⟨replacement, separate⟩ := (runtime large).replacement route large bound
  rw [max_eq_right large.le]
  exact ⟨dest, t, ⟨before, by rw [ite_eq_right fits]; exact ⟨fresh.1.1, separate, route⟩,
    dec, step⟩, addr.trans link, tls, saved, kept, read.1, read.2.1, read.2.2, replacement, vector⟩

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
