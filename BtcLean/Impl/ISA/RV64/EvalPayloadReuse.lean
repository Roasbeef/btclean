import BtcLean.Impl.ISA.RV64.EvalPayloadSecond

/-!
  # Reusing an allocated GetScriptOp vector on RV64

  Checked claims:
  * A fresh allocation disjoint from the protected script, guard,
    frames and code gives the space required by the reader.
  * The reader returns without a heap call if the next payload fits.
    The same proof covers an empty output on malformed input.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m : Memory}
  {base sp guard data stop buf finish : Word} {r : Nat → Word} {call : State}
  {bytes : List UInt8} {cap : Nat}

/-- A fresh buffer outside both frames, the reader text and script
supplies the backing storage required for a further read. -/
theorem bufferSpace (reader : Reader p m base sp guard data bytes.length)
    (write : Span p.writable sp 1744) (script : DisjointRead sp 1744 data bytes.length)
    (caller : Span live sp 1744) (child : Span live (sp + -112) 112)
    (src : Span live data bytes.length)
    (fresh : Heap.Fresh live p.readable p.writable 0 0 buf cap) :
    Output.Space (slots sp) 112 (sp + 312) buf cap (base + 0xa50a) coreRV64GetOp data bytes := by
  have initial := vectorSpace (bytes := bytes) reader write script
  have low := (fresh.apart child).flip
  have high := fresh.apart caller
  have bound := fresh.2.2.2.1
  exact ⟨initial.room, initial.nonnull, by omega, initial.header, clearSlots low high.flip,
    high.field 312 24 (by decide), initial.headerCode, initial.headerScript,
    writableApart fresh.2.1 reader.exec.2, fresh.apart src⟩

/-- A reader call reuses a live allocation when the parsed payload fits.
It returns the token result, updated cursor and payload, preserving
the original capacity and every disjoint caller read. -/
theorem readAgain
    (args : ReaderCall base r m call) (top : r 2 = sp) (endReg : r 27 = stop)
    (access : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (even : base.toNat % 2 = 0)
    (reader : Reader p m base sp guard data bytes.length)
    (view : ScriptRange m data stop bytes) (cursor : readLE m (sp + 208) 8 = data)
    (script : DisjointRead sp 1744 data bytes.length)
    (safe : DisjointRead sp 1744 guard 8)
    (span : Span p.readable data bytes.length)
    (caller : Span live sp 1744) (child : Span live (sp + -112) 112)
    (src : Span live data bytes.length) (key : Span live guard 8)
    (fresh : Heap.Fresh live p.readable p.writable 0 0 buf cap)
    (head : Output.Header m (sp + 312) buf finish (buf + word cap))
    (room : (Output.payload bytes).length ≤ cap) :
    Returns p call (fun t => t.pc = base + 400 ∧ GetOp.Restored call.regs t.regs ∧
      Output.Preserved (slots sp) 112 (sp + 312) buf cap m t.mem ∧
      Output.Holds t.mem (sp + 312) buf (buf + word cap) (Output.payload bytes) ∧
      ReadResult bytes data (readLE t.mem (sp + 208) 8)
        (readLE t.mem (sp + 204) 4) (t.regs 10)) := by
  obtain ⟨pc, rs, heap⟩ := call
  obtain ⟨site, link, it, last, dst, vec, same, kept⟩ := args
  dsimp only at site link it last dst vec same kept
  subst pc heap
  rw [top] at it dst vec
  have area : GetOp.area rs = slots sp := by
    simp only [GetOp.area, slots, it, dst, kept 2 (by decide) (by decide), top]
  have enter : (GetOp.area rs).Entry 112 (base + 0xa50a) coreRV64GetOp m data (rs 11) bytes := by
    rw [area, last, endReg]
    exact ⟨(belowReader _).field 208 8 (by decide), (belowReader _).field 204 4 (by decide),
      DisjointRead.atOffsets _ (by decide), reader.safe, reader.code, reader.script, view, cursor⟩
  have cell : GetOp.guardAddress (base + 0xa50a) m = guard := by
    rw [GetOp.guardAddress, BitVec.add_assoc]
    exact reader.cell.2.1
  obtain ⟨perm, hdr⟩ :=
    vectorAccess (bytes := bytes) access write aligned reader span area it dst vec
  have target : Span p.writable buf (Output.payload bytes).length := by
    simpa using fresh.2.1.field 0 (Output.payload bytes).length (by omega)
  obtain ⟨before, t, path, ret, step, addr, restored, keep, dataOut, outcome⟩ :=
    GetOp.checked_withRoom (buf := buf) (finish := finish) enter
      (by rw [area, vec]; exact bufferSpace reader write script caller child src fresh)
      (by rw [vec]; exact head) room (by rw [area, BitVec.add_assoc]; exact reader.cell.2.2)
      (by rw [area, vec, cell]; exact ⟨reader.key.2, safe.storeField 312 24 (by decide),
        fresh.apart key⟩) perm hdr target
      (by rw [link]; exact Guard.aligned_add even (by decide))
  rw [area, vec] at keep
  rw [vec] at dataOut
  rw [it, dst] at outcome
  exact ⟨before, t, path, ret, step, addr.trans link, restored, keep, dataOut, outcome⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
