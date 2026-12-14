import BtcLean.Impl.ISA.RV64.EvalPayloadLive

/-!
  # A larger payload in the RV64 interpreter's reader

  Checked claims:
  * The second allocation uses the exact new length and receives
    fresh storage outside the live bytes and the old allocation.
  * The reader releases the previous buffer with its actual capacity.
  * At the checked return, the vector contains all newly read bytes
    and the interpreter resumes at the result test.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State} {m : Memory}
  {base sp guard data stop buf finish a : Word} {r : Nat → Word} {call : State}
  {bytes : List UInt8} {cap k : Nat}

/-- Every executable range avoids the old buffer as well as all other reader writes. -/
theorem outsideBuffer (reader : Reader p m base sp guard data k)
    (write : Span p.writable sp 1744) (old : Span p.writable buf cap)
    {n : Nat} (ex : Span p.executable a n) :
    Output.Outside (slots sp) 112 (sp + 312) buf cap a n :=
  ⟨(codeOutside reader write ex).1, (codeOutside reader write ex).2.1, writableApart old ex⟩

/-- The next read grows the backing vector before returning to the
interpreter. Both heap calls and the reader's return are checked at
their actual links, with explicit external responses at the calls. -/
theorem readLarger
    (args : ReaderCall base r m call) (top : r 2 = sp) (endReg : r 27 = stop)
    (access : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (even : base.toNat % 2 = 0)
    (reader : Reader p m base sp guard data bytes.length)
    (view : ScriptRange m data stop bytes) (cursor : readLE m (sp + 208) 8 = data)
    (script : DisjointRead sp 1744 data bytes.length)
    (safe : DisjointRead sp 1744 guard 8)
    (span : Span p.readable data bytes.length)
    (env : Inputs p live m base sp guard data bytes.length)
    (fresh : Heap.Fresh live p.readable p.writable 0 0 buf cap)
    (head : Output.Header m (sp + 312) buf finish (buf + word cap))
    (grow : cap < (Output.payload bytes).length)
    (runtime : GetOp.Allocator response live p.readable p.writable (base + 0xa50a)
      (sp + -112) buf cap call) :
    ∃ ptr before t,
      GetOp.ViaGrowth p live response (base + 0xa50a) (sp + -112) buf cap
        ptr (Output.payload bytes).length call before ∧
      (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧ CheckedStep p before t ∧
      t.pc = base + 400 ∧ GetOp.Restored call.regs t.regs ∧
      Output.Retained live (slots sp) 112 (sp + -112) 16 (sp + 312) buf cap m t.mem ∧
      Heap.Fresh live p.readable p.writable buf cap ptr (Output.payload bytes).length ∧
      Output.Holds t.mem (sp + 312) ptr (ptr + word (Output.payload bytes).length)
        (Output.payload bytes) ∧ ReadResult bytes data (readLE t.mem (sp + 208) 8)
          (readLE t.mem (sp + 204) 4) (t.regs 10) := by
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
  have key : Output.Protected live (GetOp.area rs) 112 (GetOp.area rs).sp 16
      (rs 13) buf cap (GetOp.guardAddress (base + 0xa50a) m) 8 := by
    rw [area, vec, cell]
    exact ⟨env.key, fun i hi => le_trans (by decide : 16 ≤ 112) (reader.key.2.1 i hi),
      reader.key.2, safe.storeField 312 24 (by decide), fresh.apart env.key⟩
  have buffer : GetOp.BufferAccess p (base + 0xa50a) (GetOp.area rs).sp (rs 13) := by
    rw [area]
    refine ⟨reader.exec, env.alloc.2.2, env.release.2.2, env.aligned, ?_, hdr⟩
    exact ⟨by simpa [slots] using reader.read.field 0 16 (by decide),
      by simpa [slots] using reader.write.field 0 16 (by decide)⟩
  have result := GetOp.checked_vector (perm := p) (base + 0xa50a - coreRV64GetOpBase)
    rs m data buf finish cap bytes live response
  rw [BitVec.sub_add_cancel] at result
  obtain ⟨before, t, route, ret, step, addr, restored, keep, outcome, copy⟩ :=
    result enter (by
      rw [area, vec]
      exact bufferSpace reader write script env.caller env.child env.script fresh)
      (by rw [area, vec]; exact env.protected reader)
      (by rw [vec]; exact head) (by rw [area]; exact env.links reader)
      (by rw [area, vec]; exact outsideBuffer reader write fresh.2.1 env.alloc.2.2.2)
      (by rw [area, vec]; exact outsideBuffer reader write fresh.2.1 env.release.2.2.2)
      key (by rw [area, BitVec.add_assoc]; exact reader.cell.2.2)
      (by rw [link]; exact Guard.aligned_add even (by decide)) perm buffer
      (fun h => (Nat.not_le.mpr grow h).elim) (by rw [area]; exact fun _ => runtime)
  rw [GetOp.VectorPath, ite_eq_right (Nat.not_le.mpr grow), area, vec] at route
  rw [ite_eq_right (Nat.not_le.mpr grow), vec] at copy
  obtain ⟨ptr, alloc, holds⟩ := copy
  rw [holds.1.1] at route
  rw [area, vec] at keep
  rw [it, dst] at outcome
  exact ⟨ptr, before, t, route, ret, step, addr.trans link, restored, keep, alloc, holds, outcome⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
