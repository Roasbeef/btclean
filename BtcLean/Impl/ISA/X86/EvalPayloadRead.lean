import BtcLean.Impl.ISA.X86.EvalPayloadFrame

/-!
  # Returning a nonempty push to x86-64 EvalScript

  The first data vector has no capacity. A nonempty push necessarily
  takes the growth branch and leaves the exact bytes in a fresh buffer.

  Checked claims:
  * The reader's call and return surround one reached allocation.
  * The reader returns the token, cursor and independent data vector.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

/-- The reader publishes the opcode and complete data in fresh storage.
The register and frame facts refer to the parent interpreter. -/
def Read (p : Permissions) (live : Word → Prop) (base sp low fs script data ptr : Word)
    (token : Script.Token) (m : Memory) (t : State) : Prop :=
  t.pc = base + 533 ∧ t.fsBase = fs ∧ Live sp script t.regs ∧ Kept live low sp m t.mem ∧
    t.regs 0 = 1 ∧ readLE t.mem (sp + 180#64) 4 = word token.opcode.toNat ∧
    readLE t.mem (sp + 184#64) 8 = data + word token.byteSize ∧
    Heap.Fresh live (UserPermit p.readable) (UserPermit p.writable) 0 0 ptr token.data.length ∧
    Output.Holds t.mem (sp + 288#64) ptr (ptr + word token.data.length) token.data

/-- The call from the first iteration reads the represented push and
returns to the exact caller link after one operator new request. -/
theorem read (mapped : Mapped base body m)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840)
    (refs : References m sp) (endAt : EndAt m (regs 12) stop)
    (size : UserSpan p.readable (regs 12 + 28) 4)
    (ptr : UserSpan p.readable (regs 12) 8)
    (ex : UserSpan p.executable base body.size)
    (reader : Reader p m base sp fs data (op :: tail).length)
    (view : ScriptRange m data stop (op :: tail))
    (cursor : readLE m (sp + 184#64) 8 = data)
    (script : DisjointRead sp 1848 data (op :: tail).length)
    (safe : DisjointRead sp 1848 (fs + 40) 8)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) (bound : token.data.length < 2 ^ 31)
    (empty : Output.Header m (sp + 288#64) 0 0 0)
    (env : Inputs p live m r base sp low fs err canary data (op :: tail).length)
    (runtime : Runtime p live response base sp low ⟨base + 490, regs, f, m, fs⟩) :
    ∃ buf t, Allocated p live response base sp low buf token.data.length
        ⟨base + 490, regs, f, m, fs⟩ t ∧
      Read p live base sp low fs (regs 12) data buf token m t := by
  obtain ⟨_, rs, flags, path, child, it, dst, vec, saved, obj, area, entry, link, clear, hdr,
    frame⟩ :=
    Reader.enter (f := f) mapped access top bp refs endAt size ptr ex reader view cursor empty
  let pushed := storeLE 8 m (sp - 8) (base + 533)
  have images := env.links reader
  have accessNew := env.copy.entry
  rw [newAddress] at accessNew
  have links : GetOp.Links (readerLive live low) (base + 0xd3b0) (sp - 96) pushed :=
    ⟨⟨images.reader.span, images.reader.apart, preserve path reader.code reader.exec⟩,
     ⟨images.alloc.span, images.alloc.apart, preserve path images.alloc.mapped accessNew⟩,
     ⟨images.release.span, images.release.apart,
       preserve path images.release.mapped env.release.2.2⟩,
     images.slots⟩
  have key : Output.Protected (readerLive live low) (slots sp) 88 (sp - 96 - 8) 24
      (sp + 288#64) 0 0 (fs + 40) 8 := by
    have gap := env.copy.key.2.2.2.1
    exact ⟨readerSpan env.copy.key.1 (gap.storeField 16 16 (by decide)),
      awaySlots env.copy.depth gap, ⟨Output.narrow reader.key.2.1 (by decide), reader.key.2.2⟩,
      safe.storeField 288 24 (by decide), fun _ _ => Nat.zero_le _⟩
  have perm : GetOp.ReaderAccess p (base + 0xd3b0) fs rs data (op :: tail).length := by
    refine ⟨reader.exec, reader.key.1, ?_, ?_, ?_⟩ <;> rw [area]
    · exact reader.read
    · simpa [slots] using reader.write.field 0 88 (by decide)
    exact ⟨env.readable, access.field 184 8 (by decide), write.field 184 8 (by decide),
      write.field 180 4 (by decide)⟩
  have payload : Output.payload (op :: tail) = token.data := by
    rw [Output.payload, Scan.read, parse]
  have large : ¬ (Output.payload (op :: tail)).length ≤ 0 := by rw [payload]; omega
  have result := GetOp.checked_vector (perm := p) (base + 0xd3b0 - coreAMD64GetOpBase)
    rs fs flags pushed data 0 0 0 (op :: tail) (readerLive live low) response
  rw [BitVec.sub_add_cancel] at result
  obtain ⟨before, t, route, _, step, ret, thread, restored, keep, outcome, copy⟩ :=
    result entry (by rw [area, vec]; exact vectorSpace reader write script)
      (by rw [area, vec]; exact env.protected) hdr (by rw [area]; exact links)
      (by rw [area, vec]; exact codeOutside reader write accessNew)
      (by rw [area, vec]; exact codeOutside reader write env.release.2.2)
      (by rw [area, vec]; exact key) (by rw [area, vec, child]; exact env.caller clear)
      perm (by rw [area, vec]; exact env.buffer access write reader)
      (fun h => (large h).elim) (by
        rw [show readLE pushed (rs 4) 8 = _ from link]
        exact (ex.2 533 (by decide +kernel)).1)
      (by rw [area]; exact fun _ => runtime.reader path)
  rw [GetOp.VectorPath, ite_eq_right large, area, payload] at route
  rw [ite_eq_right large, vec, payload] at copy
  obtain ⟨buf, _, holds⟩ := copy
  rw [vec, holds.1.1] at route
  obtain ⟨_, back, alloc, release⟩ := route
  rw [GetOp.ViaRelease, ite_eq_left rfl] at release
  rw [area, vec] at keep
  rw [ReadResult, Scan.read, parse, it, dst] at outcome
  obtain ⟨ok, opcode, next⟩ := outcome
  obtain ⟨rsp, _, rbp, script, _⟩ := restored
  have run : Allocated p live response base sp low buf token.data.length
      ⟨base + 490, regs, f, m, fs⟩ t := (alloc.append (release.tail step)).prepend path
  refine ⟨buf, t, run, ret.trans link, thread, ⟨?_, rbp.trans saved, script.trans obj⟩,
    kept env.copy.depth frame keep, ok, opcode, next, runtime.fresh run pos bound, holds⟩
  rw [rsp, child, BitVec.sub_add_cancel]

end BtcLean.Impl.ISA.X86.Eval.Payload
