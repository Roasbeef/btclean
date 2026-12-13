import BtcLean.Impl.ISA.RV64.ExecutePositiveState

/-!
  # The RV64 alternate stack after a positive constant

  Step first checks the total stack depth. The tokenizer has
  finished its one-byte script, the condition stack is empty
  and there is no parse error. The alternate stack is also empty.

  Checked claims:
  * The end test calls DropN with a zero count.
  * The linked DropN invocation returns to Step after copying
    error 28.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect during : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat} {op : UInt8} {out : Memory}

/-- With a single positive number on the stack and no remaining bytes,
Step reaches DropN on the empty alternate stack. -/
theorem AfterPositive.drop
    (req : AfterPositive p live protect m s.mem old vm main ra (r 27) buf op n t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) [op])
    (regions : NumberLive live protect old vm main) (frame : NumberStack p live old vm main)
    (clear : Clear old vm 440) (item : Clear old main 24) (size : r 11 = 1) :
    CheckedArrives p t (DropCall t.mem (base old) vm (r 27)) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, nil, _, result, header, _, _, kept⟩ := req
  dsimp only at addr top thread nil result header kept
  subst pc
  have data := returnedFrame h
  have layout := ctx.access.layout
  have method := images.method.after kept
  have one : readLE out (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc] using header.2.1
  have saved := result.saved regions clear item
  obtain ⟨_, idx, alt, depth⟩ := result.counts regions h clear frame
  obtain ⟨⟨pc, a, heap⟩, run, ready, stack, g, receiver, same⟩ :=
    stackLimit method.1 method.2.1 (region layout.read env.read)
      (aligned layout.read layout.aligned) data.engine.1.2.1 data.engine.2.2.1
      top nil saved.2.2.1 one alt
  dsimp only at ready stack g receiver same
  subst pc heap
  obtain ⟨cursor, len, err⟩ := opcodeMemory_token h clear ra op
  obtain ⟨u, path, done⟩ :=
    singleDone method.1 method.2.1 (data.engine.apart method.2.2.1)
      data.engine.1.2.1 data.engine.2.1 data.engine.2.2.1 receiver idx
      ((result.engine regions h clear frame (by decide) (by decide)).trans err)
      ((result.engine regions h clear frame (by decide) (by decide)).trans cursor)
      ((result.engine regions h clear frame (by decide) (by decide)).trans (len.trans size))
      depth alt
  rw [stack, g, thread] at done
  exact ⟨u, run.trans path, done⟩

/-- Step increments the opcode index without changing any protected
reads outside the original caller frame. -/
theorem AfterPositive.kept
    (req : AfterPositive p live protect m s.mem old vm main ra (r 27) buf op n t)
    (h : Success p live old vm pair m r script 0 cap main alt s) :
    Preserved live old 296 m (storeLE 8 t.mem (vm + 160) 1) :=
  (returnedFrame h).engine.preserved req.2.2.2.2.2.2.2.2.2
    (Framed.write (by decide) (fun _ _ _ => rfl))

/-- A single error conversion suffices for the linked DropN return
after the positive opcode. Step receives error 28. -/
theorem AfterPositive.dropped
    (req : AfterPositive p live protect m s.mem old vm main ra (r 27) buf op n t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) [op])
    (regions : NumberLive live protect old vm main) (frame : NumberStack p live old vm main)
    (clear : Clear old vm 440) (item : Clear old main 24) (size : r 11 = 1)
    (free : StackClear live old)
    (drop : DropImages p live old m) (liveDrop : DropLive live during old vm main)
    (runtime : Runtime p respond during t) :
    ∃ u, ViaConversion p during respond (btcdRV64DropNBase + 82) 28 0x5b0457 46 t u ∧
      Dropped during (storeLE 8 t.mem (vm + 160) 1) (dropBase old) (r 27) u := by
  obtain ⟨v, run, call⟩ := req.drop h env images ctx regions frame clear item size
  exact call.run run (req.kept h) env drop ctx free liveDrop.original liveDrop.link runtime

end BtcLean.Impl.ISA.RV64.Execute
