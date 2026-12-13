import BtcLean.Impl.ISA.RV64.EvalPayloadInputs

/-!
  # Reading nonempty data into EvalScript's first vector

  The reader receives the interpreter's own three caller references.
  With zero initial capacity, any nonempty payload grows the buffer
  exactly once and cannot require a sized delete.

  Checked claims:
  * A successful token with data reaches the interpreter's result test
    after one allocation for the exact payload length.
  * The returned pointer is the actual allocator result and every byte
    agrees with the independent token read.
  * The cursor, opcode, return register and saved state match the call.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (newPC deletePC)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m : Memory} {response : State → Option State}
  {base guard data : Word} {op : UInt8} {tail rest : List UInt8}
  {token : Script.Token} {r : Nat → Word}

/-- The call reaches operator new with the payload size, the reader's
stack pointer and the return address inside the linked reader. -/
def Allocated (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp ptr : Word) (n : Nat) (s t : State) : Prop :=
  Numeric.ViaNew p live response (newPC (base + 0xa50a)) (base + 0xa50a + 318)
    (sp + -112) (word n) ptr s t

/-- The reader returns the token, including a fresh vector whose
header and contents match the nonempty payload. -/
def Read (p : Permissions) (live : Word → Prop) (base data ptr : Word)
    (token : Script.Token) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 400 ∧ GetOp.Restored (put r 1 (base + 400)) t.regs ∧
    Output.Retained live (slots (r 2)) 112 (r 2 + -112) 16 (r 2 + 312) 0 0 m t.mem ∧
    t.regs 10 = 1 ∧ readLE t.mem (r 2 + 204) 4 = word token.opcode.toNat ∧
    readLE t.mem (r 2 + 208) 8 = data + word token.byteSize ∧
    Heap.Fresh live p.readable p.writable 0 0 ptr token.data.length ∧
    Output.Holds t.mem (r 2 + 312) ptr (ptr + word token.data.length) token.data

/-- The reached operator new must supply the requested storage. With
no previous buffer, the release condition is vacuous. -/
def Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (start : State) : Prop :=
  GetOp.Allocator response live p.readable p.writable (base + 0xa50a) (sp + -112) 0 0 start

/-- The linked nonempty read returns to the caller after a single
allocation. The cursor and data come from the represented script. -/
theorem read (mapped : Text.Mapped base body m)
    (access : Span p.readable (r 2) 1744) (write : Span p.writable (r 2) 1744)
    (aligned : (r 2).toNat % 8 = 0)
    (refs : References m (r 2)) (endAt : EndAt m (r 18) (r 27))
    (size : DataAccess p.readable (r 18 + 28) 4)
    (obj : DataAccess p.readable (r 18) 8)
    (ex : TextAccess p base body.size)
    (reader : Reader p m base (r 2) guard data (op :: tail).length)
    (view : ScriptRange m data (r 27) (op :: tail))
    (cursor : readLE m (r 2 + 208) 8 = data)
    (script : DisjointRead (r 2) 1744 data (op :: tail).length)
    (safe : DisjointRead (r 2) 1744 guard 8)
    (span : Span p.readable data (op :: tail).length)
    (parse : Script.Token.read op tail = some (token, rest)) (pos : 0 < token.data.length)
    (empty : Output.Header m (r 2 + 312) 0 0 0)
    (env : Inputs p live m base (r 2) guard data (op :: tail).length)
    (runtime : Runtime p live response base (r 2) ⟨base + 372, r, m⟩) :
    ∃ ptr t, Allocated p live response base (r 2) ptr token.data.length ⟨base + 372, r, m⟩ t ∧
      Read p live base data ptr token r m t := by
  obtain ⟨⟨pc, rs, heap⟩, path, dest, link, it, stop, dst, vec, same, kept⟩ :=
    callReader mapped access aligned refs endAt size obj ex
  dsimp only at dest link it stop dst vec same kept
  subst pc heap
  have area : GetOp.area rs = slots (r 2) := by
    simp only [GetOp.area, slots, it, dst, kept 2 (by decide) (by decide)]
  have enter : (GetOp.area rs).Entry 112 (base + 0xa50a) coreRV64GetOp m data (rs 11)
      (op :: tail) := by
    rw [area, stop]
    exact ⟨(belowReader _).field 208 8 (by decide), (belowReader _).field 204 4 (by decide),
      DisjointRead.atOffsets _ (by decide), reader.safe, reader.code, reader.script,
      view, cursor⟩
  have cell : GetOp.guardAddress (base + 0xa50a) m = guard := by
    rw [GetOp.guardAddress, BitVec.add_assoc]
    exact reader.cell.2.1
  have space : Core.Output.Space (GetOp.area rs) 112 (rs 13) 0 0 (base + 0xa50a)
      coreRV64GetOp data (op :: tail) := by
    rw [area, vec]
    exact vectorSpace reader write script
  have head : Core.Output.Header m (rs 13) 0 0 (0 + word 0) := by
    rw [vec]
    exact empty
  obtain ⟨perm, hdr⟩ := vectorAccess access write aligned reader span area it dst vec
  have key : Output.Protected live (GetOp.area rs) 112 (GetOp.area rs).sp 16
      (rs 13) 0 0 (GetOp.guardAddress (base + 0xa50a) m) 8 := by
    rw [area, vec, cell]
    exact ⟨env.key, fun i hi => le_trans (by decide : 16 ≤ 112) (reader.key.2.1 i hi),
      reader.key.2, safe.storeField 312 24 (by decide), fun _ _ => Nat.zero_le _⟩
  have buffer : GetOp.BufferAccess p (base + 0xa50a) (GetOp.area rs).sp (rs 13) := by
    rw [area]
    refine ⟨reader.exec, env.alloc.2.2, env.release.2.2, env.aligned, ?_, hdr⟩
    exact ⟨by simpa [slots] using reader.read.field 0 16 (by decide),
      by simpa [slots] using reader.write.field 0 16 (by decide)⟩
  have payload : Output.payload (op :: tail) = token.data := by
    rw [Output.payload, Scan.read, parse]
  have large : ¬ (Output.payload (op :: tail)).length ≤ 0 := by rw [payload]; omega
  have result := GetOp.checked_vector (perm := p) (base + 0xa50a - coreRV64GetOpBase)
    rs m data 0 0 0 (op :: tail) live response
  rw [BitVec.sub_add_cancel] at result
  obtain ⟨before, t, route, _, step, ret, restored, keep, outcome, copy⟩ :=
    result enter space (by rw [area, vec]; exact env.protected reader) head
      (by rw [area]; exact env.links reader)
      (by rw [area, vec]; exact codeOutside reader write env.alloc.2.2.2)
      (by rw [area, vec]; exact codeOutside reader write env.release.2.2.2)
      key (by rw [area, BitVec.add_assoc]; exact reader.cell.2.2)
      (by rw [link]; exact Guard.aligned_add ex.1 (by decide)) perm buffer
      (fun h => (large h).elim) (by
        rw [area]
        intro _ s run
        exact runtime s (path.reaches.trans run))
  rw [GetOp.VectorPath, ite_eq_right large, area, payload] at route
  rw [ite_eq_right large, vec, payload] at copy
  obtain ⟨ptr, fresh, holds⟩ := copy
  rw [vec, holds.1.1] at route
  obtain ⟨_, back, alloc, release⟩ := route
  rw [GetOp.ViaRelease, ite_eq_left rfl] at release
  rw [area, vec] at keep
  rw [ReadResult, Scan.read, parse, it, dst] at outcome
  obtain ⟨ok, opcode, next⟩ := outcome
  refine ⟨ptr, t, (alloc.append (release.tail step)).prepend path, ret.trans link, ?_, keep,
    ok, opcode, next, fresh, holds⟩
  simp (disch := decide) only [GetOp.Restored, put_apply, ↓reduceIte, link, kept] at restored ⊢
  exact restored

end BtcLean.Impl.ISA.RV64.Eval.Payload
